# The independent checker of arm64 macOS executables, written from Apple's headers
# (mach-o/loader.h and the code-signing blob layout), which scripts/targets/macho-check.sh and
# scripts/targets/macos-check.sh run. `describe FILE` prints the description in the format of the Lean
# loader model, or "refused: reason"; `resign FILE` recomputes the page hashes of a file in place.
# A file that imports functions of libSystem has a GOT in a segment __DATA_CONST and bind opcodes
# in __LINKEDIT; the checker decodes the opcodes and requires them to bind each 8-byte slot of the
# GOT, in order, to a function that libSystem exports, and nothing else.
import hashlib, re, struct, sys

P = 16384                     # arm64 macOS page size
RESERVE = 1 << 19             # stack bytes the format reserves for dyld and the arguments
LC_SEGMENT_64, LC_SYMTAB, LC_DYSYMTAB, LC_LOAD_DYLIB, LC_LOAD_DYLINKER = 0x19, 0x2, 0xb, 0xc, 0xe
LC_UUID, LC_CODE_SIGNATURE, LC_BUILD_VERSION = 0x1b, 0x1d, 0x32
LC_DYLD_INFO_ONLY, LC_MAIN = 0x80000022, 0x80000028
SG_READ_ONLY, S_REGULAR = 0x10, 0
LIBSYSTEM = {'_write', '_read', '__exit', '___error'}   # the functions the target imports

class Refused(Exception):
    pass

def need(c, why):
    if not c:
        raise Refused(why)

def cstr(b):
    return b.split(b'\0', 1)[0].decode()

def commands(b):
    magic, cpu, sub, ft, ncmds, sizeof, flags, _ = struct.unpack_from('<8I', b, 0)
    need(magic == 0xfeedfacf, 'magic'); need(cpu == 0x0100000c, 'cputype')
    need(ft == 2, 'filetype'); need(flags & 0x200000, 'not PIE'); need(flags & 4, 'not DYLDLINK')
    off, cmds = 32, []
    for _ in range(ncmds):
        cmd, size = struct.unpack_from('<2I', b, off)
        need(size >= 8 and size % 8 == 0, 'cmdsize')
        cmds.append((cmd, b[off + 8:off + size]))
        off += size
    need(off == 32 + sizeof, 'sizeofcmds')
    need(32 + sizeof <= P, 'commands beyond the header page')
    return cmds

def segment(body):
    name = cstr(body[:16])
    vmaddr, vmsize, fileoff, filesize = struct.unpack_from('<4Q', body, 16)
    maxprot, initprot, nsects, flags = struct.unpack_from('<4I', body, 48)
    need(len(body) == 64 + 80 * nsects, 'segment size')
    sects = []
    for i in range(nsects):
        s = body[64 + 80 * i:144 + 80 * i]
        need(cstr(s[16:32]) == name, 'section in the wrong segment')
        addr, size = struct.unpack_from('<2Q', s, 32)
        off = struct.unpack_from('<I', s, 48)[0]
        need(vmaddr <= addr and addr + size <= vmaddr + vmsize, 'section outside its segment')
        need(fileoff <= off and off + size <= fileoff + filesize, 'section outside the file range')
        need(struct.unpack_from('<I', s, 64)[0] & 0xff == S_REGULAR, 'section type not S_REGULAR')
        need(struct.unpack_from('<I', s, 60)[0] == 0, 'relocations')
        sects.append(dict(name=cstr(s[:16]), addr=addr, size=size, align=struct.unpack_from('<I', s, 52)[0]))
    return dict(name=name, vmaddr=vmaddr, vmsize=vmsize, fileoff=fileoff, filesize=filesize,
                maxprot=maxprot, initprot=initprot, flags=flags, sects=sects)

def uleb(b, i):
    v, sh = 0, 0
    while True:
        need(i < len(b), 'bind opcodes truncated')
        v |= (b[i] & 0x7f) << sh
        sh += 7
        i += 1
        if b[i - 1] < 0x80:
            return v, i

def binds(stream):
    """The binds of a stream of bind opcodes (mach-o/loader.h), as (segment, offset, symbol,
    library ordinal, type), for the opcodes a GOT of pointers needs; any other opcode is refused."""
    i, ordinal, typ, seg, off, sym, out, done = 0, None, None, None, None, None, [], False
    while i < len(stream):
        op, imm = stream[i] & 0xf0, stream[i] & 0x0f
        i += 1
        if op == 0x00:
            done = True
            break
        elif op == 0x10:
            ordinal = imm
        elif op == 0x40:
            need(imm == 0, 'bind symbol flags')
            j = stream.index(0, i)
            sym = stream[i:j].decode()
            i = j + 1
        elif op == 0x50:
            typ = imm
        elif op == 0x70:
            seg = imm
            off, i = uleb(stream, i)
        elif op == 0x90:
            need(None not in (ordinal, typ, seg, off, sym), 'bind before its state is set')
            out.append((seg, off, sym, ordinal, typ))
            off += 8
        else:
            raise Refused('bind opcode 0x%02x' % stream[i - 1])
    need(done and all(x == 0 for x in stream[i:]), 'bind opcodes not ended')
    return out

def signature(code, exec_limit, ident=b'millipede\0'):
    """The ad-hoc CodeDirectory in a SuperBlob, as cs_blobs.h lays it out."""
    n = (len(code) + 4095) // 4096
    hashes = b''.join(hashlib.sha256(code[i * 4096:(i + 1) * 4096]).digest() for i in range(n))
    head = 24 + 88 + len(ident)
    head = (head + 15) // 16 * 16
    total = head + len(hashes)
    cd = struct.pack('>9I4B4I4Q', 0xfade0c02, total - 24, 0x20400, 0x20002, head - 24, 88, 0, n,
                     len(code), 32, 2, 0, 12, 0, 0, 0, 0, 0, 0, exec_limit, 1)
    blob = struct.pack('>5I', 0xfade0cc0, total, 1, 0, 24) + b'\0' * 4 + cd + ident
    return blob + b'\0' * (head - len(blob)) + hashes

def describe(b):
    cmds = commands(b)
    kinds = [c for c, _ in cmds]
    nseg = sum(1 for k in kinds if k == LC_SEGMENT_64)
    need(kinds[:nseg] == [LC_SEGMENT_64] * nseg, 'segments not first')
    need(kinds[nseg:] == [LC_DYLD_INFO_ONLY, LC_SYMTAB, LC_DYSYMTAB, LC_LOAD_DYLINKER, LC_UUID,
                          LC_BUILD_VERSION, LC_MAIN, LC_LOAD_DYLIB, LC_CODE_SIGNATURE],
         'load commands')
    body = dict(cmds[nseg:])
    segs = [segment(bd) for _, bd in cmds[:nseg]]
    pz, text, link = segs[0], segs[1], segs[-1]
    got = segs[-2] if segs[-2]['name'] == '__DATA_CONST' else None
    need(pz['name'] == '__PAGEZERO' and pz['vmaddr'] == 0 and pz['vmsize'] >= 1 << 32
         and pz['initprot'] == 0 and pz['filesize'] == 0, '__PAGEZERO')
    need(text['name'] == '__TEXT' and text['fileoff'] == 0 and text['initprot'] == 5, '__TEXT')
    need(link['name'] == '__LINKEDIT' and link['initprot'] == 1, '__LINKEDIT')
    need(cstr(body[LC_LOAD_DYLINKER][struct.unpack_from('<I', body[LC_LOAD_DYLINKER])[0] - 8:])
         == '/usr/lib/dyld', 'dynamic linker')
    need(cstr(body[LC_LOAD_DYLIB][struct.unpack_from('<I', body[LC_LOAD_DYLIB])[0] - 8:])
         == '/usr/lib/libSystem.B.dylib', 'libSystem')
    need(struct.unpack_from('<I', body[LC_BUILD_VERSION])[0] == 1, 'platform')
    info = struct.unpack_from('<10I', body[LC_DYLD_INFO_ONLY])
    need(info[:2] == (0, 0) and info[4:] == (0,) * 6, 'rebase, weak, lazy or export information')
    need(body[LC_DYSYMTAB] == bytes(72), 'dynamic symbol table')
    bind_off, bind_size = info[2], info[3]
    if got is None:
        need(bind_off == 0 and bind_size == 0, 'bind opcodes without a GOT')
    else:
        need(got['maxprot'] == 3 and got['initprot'] == 3, 'GOT protection')
        need(got['flags'] == SG_READ_ONLY, 'GOT not made read-only after binding')
        need(len(got['sects']) == 1 and got['sects'][0]['name'] == '__got'
             and got['sects'][0]['addr'] == got['vmaddr'] and got['sects'][0]['align'] == 3, '__got')
        need(b[got['fileoff']:got['fileoff'] + got['filesize']] == bytes(got['filesize']), 'GOT not zero')
        need(link['fileoff'] <= bind_off and bind_off + bind_size <= len(b), 'bind opcodes outside __LINKEDIT')
        bs = binds(b[bind_off:bind_off + bind_size])
        need(bind_size % 8 == 0, 'bind opcodes not padded to 8 bytes')
        need(all(s < len(segs) and segs[s]['initprot'] & 2 for s, _, _, _, _ in bs),
             'bind into a segment that is not writable')
        gi = segs.index(got)
        need([(s, o) for s, o, _, _, _ in bs] == [(gi, 8 * k) for k in range(len(bs))],
             'binds not to the GOT slots in order')
        need(all(t == 1 for _, _, _, _, t in bs), 'bind type not pointer')
        need(all(o == 1 for _, _, _, o, _ in bs), 'bind to a library other than libSystem')
        need(all(y in LIBSYSTEM for _, _, y, _, _ in bs), 'symbol that libSystem does not export')
        need(got['sects'][0]['size'] == 8 * len(bs), 'GOT size')
    need(struct.unpack_from('<4I', body[LC_SYMTAB])[1] == 0, 'symbols')
    end = 0
    for s in segs[1:]:
        need(s['vmaddr'] % P == 0 and s['fileoff'] % P == 0, 'alignment')
        need(s['maxprot'] == s['initprot'], 'maxprot')
        need(s['initprot'] & 6 != 6, 'writable and executable')
        need(s is text or s['initprot'] & 4 == 0, 'executable segment other than __TEXT')
        need(s['filesize'] <= s['vmsize'] or s is link, 'filesize > vmsize')
        need(s['vmaddr'] >= end, 'overlap or unsorted')
        end = s['vmaddr'] + s['vmsize']
    dataoff, datasize = struct.unpack_from('<2I', body[LC_CODE_SIGNATURE])
    need(dataoff + datasize == len(b), 'signature not at the end')
    need(link['fileoff'] + link['filesize'] == len(b), '__LINKEDIT not at the end')
    for s in segs[1:-1]:
        need(s['fileoff'] + s['filesize'] <= link['fileoff'], 'segment in __LINKEDIT')
    need(b[dataoff:] == signature(b[:dataoff], text['filesize']), 'code signature')
    entryoff, stack = struct.unpack_from('<2Q', body[LC_MAIN])
    need(P <= entryoff < text['vmsize'], 'entry point')
    need(stack > RESERVE and (stack - RESERVE) % P == 0, 'stack size')
    out = []
    for s in segs[1:-1]:
        if s is got:
            continue
        a, m, f = s['vmaddr'], s['vmsize'], s['filesize']
        if s is text:
            a, m, f = a + P, m - P, f - P
        out.append('segment 0x%x %d %d %d' % (a, m, f, s['initprot']))
    out.append('entry 0x%x' % (text['vmaddr'] + entryoff))
    out.append('stack %d' % (stack - RESERVE))
    if got is not None:
        out.append('got 0x%x %d' % (got['vmaddr'], got['vmsize']))
        out += ['import %s' % y for _, _, y, _, _ in bs]
    return '\n'.join(out) + '\n'

def resign(path):
    b = bytearray(open(path, 'rb').read())
    cmds = commands(bytes(b))
    dataoff, _ = struct.unpack_from('<2I', dict(cmds)[LC_CODE_SIGNATURE])
    cd = dataoff + 24
    hoff = cd + struct.unpack_from('>I', b, cd + 16)[0]
    n = struct.unpack_from('>I', b, cd + 28)[0]
    for i in range(n):
        b[hoff + 32 * i:hoff + 32 * (i + 1)] = hashlib.sha256(b[i * 4096:min((i + 1) * 4096, dataoff)]).digest()
    open(path, 'wb').write(b)

def patch(path, out, off, fmt, value):
    b = bytearray(open(path, 'rb').read())
    struct.pack_into(fmt, b, off, value)
    open(out, 'wb').write(b)

def from_tools(ro, ot, bind=''):
    """The description from the output of `llvm-readobj --all --macho-segment`, `llvm-otool -l`
    and `llvm-objdump --macho --bind`."""
    prot = lambda s: (('r' in s) * 1) | (('w' in s) * 2) | (('x' in s) * 4)
    segs = []
    for blk in re.findall(r'Segment \{(.*?)\}', ro, re.S):
        g = lambda k: re.search(r'\b' + k + r': (\S+)', blk).group(1)
        segs.append((g('Name'), int(g('vmaddr'), 16), int(g('vmsize'), 16), int(g('filesize')), prot(g('initprot'))))
    entryoff = int(re.search(r'entryoff (\d+)', ot).group(1))
    stack = int(re.search(r'stacksize (\d+)', ot).group(1))
    out = []
    for name, a, m, f, p in segs:
        if name in ('__PAGEZERO', '__LINKEDIT', '__DATA_CONST'):
            continue
        if name == '__TEXT':
            a, m, f = a + P, m - P, f - P
        out.append('segment 0x%x %d %d %d' % (a, m, f, p))
    text = [s for s in segs if s[0] == '__TEXT'][0]
    out.append('entry 0x%x' % (text[1] + entryoff))
    out.append('stack %d' % (stack - RESERVE))
    got = [s for s in segs if s[0] == '__DATA_CONST']
    if got:
        out.append('got 0x%x %d' % (got[0][1], got[0][2]))
        # the rows of the bind table: segment section address type addend dylib symbol
        rows = [l.split() for l in bind.splitlines() if l.startswith('__DATA_CONST')]
        for k, r in enumerate(rows):
            if (len(r) == 7 and r[1] == '__got' and int(r[2], 16) == got[0][1] + 8 * k
                    and r[3:6] == ['pointer', '0', 'libSystem']):
                out.append('import %s' % r[-1])
            else:
                out.append('bad bind row: %s' % ' '.join(r))
    return '\n'.join(out)

if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'describe':
        try:
            sys.stdout.write(describe(open(sys.argv[2], 'rb').read()))
        except (Refused, struct.error, KeyError, IndexError, UnicodeDecodeError) as e:
            print('refused: %s' % e)
    elif cmd == 'tools':
        print(from_tools(*sys.argv[2:5]))
    elif cmd == 'resign':
        resign(sys.argv[2])
    elif cmd == 'patch':
        patch(sys.argv[2], sys.argv[3], int(sys.argv[4], 0), sys.argv[5], int(sys.argv[6], 0))
    elif cmd == 'sign-ident':   # re-sign with another identifier, to test the comparison
        b = open(sys.argv[2], 'rb').read()
        dataoff = struct.unpack_from('<2I', dict(commands(b))[LC_CODE_SIGNATURE])[0]
        open(sys.argv[3], 'wb').write(b[:dataoff] + signature(b[:dataoff], 32768, b'millipedf\0'))
