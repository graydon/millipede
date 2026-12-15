"""The reference behaviour of the examples of Millipede/Examples and the arenas of Millipede/Lib,
which scripts/test-examples.sh compares the compiled code with. `reference.py NAME` reads the
calls of the function or arena NAME from standard input, one call per line as decimal numbers in
the format scripts/examples/harness.c reads, and prints the result of each, one per line.
`reference.py upper`, `reference.py http`, `reference.py lineServer`, `reference.py kv`,
`reference.py crcRecords` and `reference.py sums` instead read the input of the reactor, write what
the reactor writes, and exit with its exit status."""
import ctypes
import ctypes.util
import hashlib
import hmac
import math
import struct
import sys
import zlib

WORD = 2**64


def kind_of(c):
    return [40, 91, 123].index(c) if c in (40, 91, 123) else 3


def capped(n):
    count = min(n, 5)
    return (count * 100 + n + count) % WORD


def checksum(words):
    s1 = s2 = 0
    for w in (words + [0] * 16)[:16]:
        s1 = (s1 + w) % WORD % 65521
        s2 = (s2 + s1) % 65521
    return (s2 << 16) | s1


def count_above(t, *rest):
    data = [b % 256 for b in (list(rest) + [0] * 64)[:64]]
    return sum(1 for b in data if b > t % 256)


def bump(ops):
    cells, used, out = [0] * 8, 0, []
    for op, arg in zip(ops[0::2], ops[1::2]):
        if op == 1 and used < 8:
            cells[used], used = arg, used + 1
            out.append(used - 1)
        elif op == 2 and arg < used:
            out.append(cells[arg])
        elif op == 3:
            used = 0
            out.append("R")
        else:
            out.append("E")
    return " ".join(map(str, out))


def pool(ops):
    cells, full, out = [0] * 8, [False] * 8, []
    for op, arg in zip(ops[0::2], ops[1::2]):
        if op == 1:
            key = full.index(False) if False in full else None
            if key is not None:
                cells[key], full[key] = arg, True
            out.append("E" if key is None else key)
        else:
            if op == 3:
                full[arg] = False
            out.append(cells[arg])
    return " ".join(map(str, out))


def cursor(n, *rest):
    data = [b % 256 for b in (list(rest) + [0] * 16)[:16]]

    def skip(pos, end):
        for _ in range(16):
            if pos == end or data[pos] != 32:
                break
            pos += 1
        return pos

    def digit(pos, end):
        if pos == end or not 48 <= data[pos] <= 57:
            return 10, pos
        return data[pos] - 48, pos + 1

    def number(pos, end):
        value = 0
        for _ in range(4):
            d, pos = digit(pos, end)
            if d == 10:
                break
            value = (value * 10 + d) % WORD
        return value, pos

    def record(pos, end):
        if pos == end:
            return 0, pos
        length, pos = data[pos], pos + 1
        if end - pos < length:
            return 0, pos
        return sum(data[pos:pos + length]) % WORD, pos + length

    x, pos = number(skip(0, 16), 16)
    y, _ = number(skip(pos, 16), 16)
    a, pos = record(0, 16)
    b, _ = record(pos, 16)
    hi, pos = digit(0, 16)
    lo, _ = digit(pos, 16)
    n = min(n, 16)
    r, pos = number(0, n)
    return f"{(x + y) % WORD} {(a + b) % WORD} {hi * 10 + lo} {r} {pos} {n}"


def upper(data):
    out = bytes(b - 32 if 97 <= b <= 122 else b for b in data)
    return out, data.count(b"\n") % 256


def http(data):
    bad = b"HTTP/1.0 400 Bad Request\r\n\r\n"
    # the method ends at the first space, the path at the next, and the request line at the
    # first newline after that, whatever bytes come before
    space = data.find(b" ")
    second = data.find(b" ", space + 1) if space >= 0 else -1
    if second < 0 or data.find(b"\n", second + 1) < 0:
        return bad, 1
    method, path = data[:space], data[space + 1:second]
    if method == b"GET" and len(path) <= 64 and path.startswith(b"/"):
        return b"HTTP/1.0 200 OK\r\n\r\n" + path + b"\n", 0
    return bad, 0


def wire(out_len, *rest):
    rest = list(rest) + [0] * 72
    header, body = rest[:6], rest[7:7 + min(rest[6], 64)]
    out_len = min(out_len, 64)
    encoded = [b for f in header for b in (f // 256, f % 256)]
    response = encoded + [len(body) // 256, len(body) % 256] + [b % 256 for b in body]
    results = []
    for written in (response, encoded):
        if len(written) <= out_len and len(body) < 65536:
            results.append(" ".join(map(str, [len(written)] + written)))
        else:
            results.append("E")
    return " ".join(results)


def openssl_seal(key, nonce, aad, pt):
    # ChaCha20-Poly1305 of OpenSSL's libcrypto, through its EVP interface
    lib = ctypes.CDLL(ctypes.util.find_library("crypto"))
    ptr, size = ctypes.c_void_p, ctypes.c_int
    lib.EVP_CIPHER_CTX_new.restype = ptr
    lib.EVP_chacha20_poly1305.restype = ptr
    lib.EVP_CIPHER_CTX_free.argtypes = [ptr]
    lib.EVP_EncryptInit_ex.argtypes = [ptr] * 5
    lib.EVP_EncryptUpdate.argtypes = [ptr, ptr, ctypes.POINTER(size), ptr, size]
    lib.EVP_EncryptFinal_ex.argtypes = [ptr, ptr, ctypes.POINTER(size)]
    lib.EVP_CIPHER_CTX_ctrl.argtypes = [ptr, size, size, ptr]
    ctx = lib.EVP_CIPHER_CTX_new()
    lib.EVP_EncryptInit_ex(ctx, lib.EVP_chacha20_poly1305(), None, key, nonce)
    n = size(0)
    out = ctypes.create_string_buffer(len(pt) + 16)
    if aad:
        lib.EVP_EncryptUpdate(ctx, None, ctypes.byref(n), aad, len(aad))
    if pt:
        lib.EVP_EncryptUpdate(ctx, out, ctypes.byref(n), pt, len(pt))
    lib.EVP_EncryptFinal_ex(ctx, out, ctypes.byref(n))
    tag = ctypes.create_string_buffer(16)
    lib.EVP_CIPHER_CTX_ctrl(ctx, 0x10, 16, tag)  # EVP_CTRL_AEAD_GET_TAG
    lib.EVP_CIPHER_CTX_free(ctx)
    return out.raw[:len(pt)] + tag.raw


RFC_PLAINTEXT = (b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip "
                 b"for the future, sunscreen would be it.")


def aead(seed, aad_len=0, pt_len=0, short=0, tamper=0, *_):
    # the inputs harness.c generates for `seed`, or those of section 2.8.2 of RFC 8439 for seed 0
    def gen(stream, n):
        return bytes((seed * 167 + stream * 59 + j * 13 + (j >> 8) * 7 + (j * j >> 5)) % 256
                     for j in range(n))
    aad_len, pt_len = min(aad_len, 16385), min(pt_len, 16385)
    key, nonce, aad, pt = gen(0, 32), gen(1, 12), gen(2, aad_len), gen(3, pt_len)
    if seed == 0:
        key = bytes(range(0x80, 0xa0))
        nonce = bytes([7, 0, 0, 0, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47])
        aad = bytes([0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7])
        pt = RFC_PLAINTEXT
    if len(aad) > 16384 or len(pt) > 16384 or short:
        return "E"
    sealed = openssl_seal(key, nonce, aad, pt)
    opened = "E kept" if 0 < tamper <= len(sealed) else " ".join(map(str, [len(pt)] + list(pt)))
    return " ".join(map(str, [len(sealed)] + list(sealed))) + " " + opened


def record(seed, len1=0, len2=0, tamper=0, *_):
    # two records of the plaintexts harness.c generates for `seed`, opened in turn into a buffer of
    # 4096 bytes: a forged record, or one that does not fit, gives `err` and adds nothing
    def gen(stream, n):
        return [(seed * 167 + stream * 59 + j * 13 + (j >> 8) * 7 + (j * j >> 5)) % 256
                for j in range(n)]
    results, held = [], []
    for k, n in enumerate([min(len1, 4000), min(len2, 4000)]):
        if tamper == k + 1 or len(held) + n > 4096:
            results.append("E")
        else:
            results.append(str(n))
            held += gen(3 + k, n)
    return " ".join(results + [str(len(held))] + list(map(str, held)) + ["kept"])


def line_server(data):
    # a greeting, the length of each line modulo 1000 in three decimal places, and a closing
    # message
    lines = data.split(b"\n")[:-1]
    replies = b"".join(b"%03d\n" % (len(line) % 1000) for line in lines)
    return b"hi\n" + replies + b"bye\n", 0


def crc_records(data):
    # the CRC-32 of each whole record of 64 bytes, four bytes with the low byte first
    whole = len(data) - len(data) % 64
    out = b"".join(zlib.crc32(data[i:i + 64]).to_bytes(4, "little") for i in range(0, whole, 64))
    return out, 0


def kv_response(status, ident, value):
    # a response frame: its length, the status, the identifier, the value's length and the value
    body = bytes([status]) + ident.to_bytes(4, "big") + len(value).to_bytes(2, "big") + value
    return len(body).to_bytes(2, "big") + body


def fnv(key):
    h = 14695981039346656037
    for b in key:
        h = ((h ^ b) * 1099511628211) % WORD
    return h


def kv(data):
    # the key-value server of KvServer.lean: a store of 16 slots by the hash of the key, evicting
    # the least recently used, where a delete marks a slot's value length 255
    out = bytearray(kv_response(0, 0, b"kv1"))
    index, order, hashes, lengths = {}, [], [0] * 16, [0] * 16
    keys, values = [b""] * 16, [b""] * 16
    served = 0
    pos = 0
    while True:
        if pos + 2 > len(data):
            return bytes(out), 0
        size = int.from_bytes(data[pos:pos + 2], "big")
        if pos + 2 + size > len(data):
            return bytes(out), 0
        body = data[pos + 2:pos + 2 + size]
        pos += 2 + size
        if served < 1000000000:
            served += 1
        if size > 64:
            out += kv_response(3, 0, b"")
            continue
        if size < 9:
            out += kv_response(2, 0, b"")
            continue
        op, ident = body[0], int.from_bytes(body[1:5], "big")
        klen, vlen = int.from_bytes(body[5:7], "big"), int.from_bytes(body[7:9], "big")
        if klen > 16 or vlen > 32 or size - 9 != klen + vlen:
            out += kv_response(2, ident, b"")
            continue
        key, value = body[9:9 + klen], body[9 + klen:]
        if op in (4, 5):
            if klen or vlen:
                out += kv_response(2, ident, b"")
                continue
            stats = served.to_bytes(8, "big") + len(order).to_bytes(8, "big")
            out += kv_response(0, ident, stats if op == 4 else b"")
            if op == 5:
                return bytes(out), 0
            continue
        if op == 0 or op > 3 or klen == 0 or (op != 2 and vlen):
            out += kv_response(2, ident, b"")
            continue
        h = fnv(key)
        slot = index.get(h)
        if op == 2:
            if slot is None:
                if len(order) < 16:
                    slot = len(order)
                else:
                    slot = order.pop(0)
                    del index[hashes[slot]]
                index[h], hashes[slot] = slot, h
            else:
                order.remove(slot)
            order.append(slot)
            lengths[slot], keys[slot], values[slot] = vlen, key, value
            out += kv_response(0, ident, b"")
            continue
        found = slot is not None and lengths[slot] <= 32 and keys[slot] == key
        if op == 1 and found:
            order.remove(slot)
            order.append(slot)
            out += kv_response(0, ident, values[slot])
        elif op == 3 and found:
            lengths[slot] = 255
            out += kv_response(0, ident, b"")
        else:
            out += kv_response(1, ident, b"")


def sums(data):
    """The line of `sums`: the CRC-32, the Adler-32, the 64-bit FNV-1a hash and the length of the
    input, in hexadecimal."""
    h = 0xCBF29CE484222325
    for b in data:
        h = ((h ^ b) * 0x100000001B3) % WORD
    line = f"{zlib.crc32(data):08x} {zlib.adler32(data):08x} {h:016x} {len(data):016x}\n"
    return line.encode(), 0


def gen(seed, stream, n):
    # the bytes of the input `stream` that harness.c generates for `seed`
    return bytes((seed * 167 + stream * 59 + j * 13 + (j >> 8) * 7 + (j * j >> 5)) % 256
                 for j in range(n))


def spaced(data):
    return "".join(f" {b}" for b in data)


def blake2s(seed, key_len=0, data_len=0, out_len=0, *_):
    # BLAKE2s of Python's hashlib, which is the reference implementation of BLAKE2
    key_len, data_len, out_len = min(key_len, 64), min(data_len, 65537), min(out_len, 64)
    if key_len > 32 or not 1 <= out_len <= 32 or data_len > 65536:
        return "E"
    return spaced(hashlib.blake2s(gen(seed, 3, data_len), key=gen(seed, 0, key_len),
                                  digest_size=out_len).digest())


def hkdf(seed, data_len=0, in_len=0, *_):
    # the hash, MAC, HMAC, transcript step and key derivation of WireGuard over hashlib's BLAKE2s
    key, data = gen(seed, 0, 32), gen(seed, 3, min(data_len, 65536))
    inp = gen(seed, 1, min(in_len, 32))

    def mac(k, m):
        return hmac.new(k, m, hashlib.blake2s).digest()

    def kdf(n):
        t0, prev, out = mac(key, inp), b"", b""
        for i in range(1, n + 1):
            prev = mac(t0, prev + bytes([i]))
            out += prev
        return out
    return spaced(hashlib.blake2s(data).digest() + hashlib.blake2s(data, key=key, digest_size=16)
                  .digest() + mac(key, data) + hashlib.blake2s(key + data).digest() + kdf(1)
                  + kdf(2) + kdf(3))


def openssl_x25519(k, u):
    # X25519 of OpenSSL's libcrypto, through its EVP interface, or None when the shared secret is
    # zero, which OpenSSL refuses
    lib = ctypes.CDLL(ctypes.util.find_library("crypto"))
    ptr = ctypes.c_void_p
    for f in (lib.EVP_PKEY_new_raw_private_key, lib.EVP_PKEY_new_raw_public_key):
        f.restype, f.argtypes = ptr, [ctypes.c_int, ptr, ptr, ctypes.c_size_t]
    lib.EVP_PKEY_CTX_new.restype, lib.EVP_PKEY_CTX_new.argtypes = ptr, [ptr, ptr]
    lib.EVP_PKEY_derive_init.argtypes = [ptr]
    lib.EVP_PKEY_derive_set_peer.argtypes = [ptr, ptr]
    lib.EVP_PKEY_derive.argtypes = [ptr, ptr, ctypes.POINTER(ctypes.c_size_t)]
    lib.EVP_PKEY_CTX_free.argtypes = [ptr]
    lib.EVP_PKEY_free.argtypes = [ptr]
    priv = lib.EVP_PKEY_new_raw_private_key(1034, None, bytes(k), 32)  # EVP_PKEY_X25519
    peer = lib.EVP_PKEY_new_raw_public_key(1034, None, bytes(u), 32)
    ctx = lib.EVP_PKEY_CTX_new(priv, None)
    out, n = ctypes.create_string_buffer(32), ctypes.c_size_t(32)
    ok = (lib.EVP_PKEY_derive_init(ctx) == 1 and lib.EVP_PKEY_derive_set_peer(ctx, peer) == 1
          and lib.EVP_PKEY_derive(ctx, out, ctypes.byref(n)) == 1)
    lib.EVP_PKEY_CTX_free(ctx)
    lib.EVP_PKEY_free(priv)
    lib.EVP_PKEY_free(peer)
    return out.raw if ok else None


def x25519(*xs):
    # the shared secret of a scalar and a point, or the iteration of section 5.2 of RFC 7748
    if len(xs) == 1:
        k = u = bytes([9] + [0] * 31)
        for _ in range(xs[0]):
            k, u = openssl_x25519(k, u), k
        return spaced(k)
    r = openssl_x25519(xs[:32], xs[32:64])
    return "Z" if r is None else spaced(r)


def rotl32(x, n):
    return ((x << n) | (x >> (32 - n))) & 0xffffffff


def hchacha20(key, nonce):
    # HChaCha20 of section 2.2 of draft-irtf-cfrg-xchacha-03: the ChaCha20 state of the key and the
    # first 16 bytes of the nonce after its twenty rounds, its first and last four words
    s = [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] + list(struct.unpack("<8I", key)) \
        + list(struct.unpack("<4I", nonce[:16]))

    def qr(a, b, c, d):
        s[a] = (s[a] + s[b]) & 0xffffffff
        s[d] = rotl32(s[d] ^ s[a], 16)
        s[c] = (s[c] + s[d]) & 0xffffffff
        s[b] = rotl32(s[b] ^ s[c], 12)
        s[a] = (s[a] + s[b]) & 0xffffffff
        s[d] = rotl32(s[d] ^ s[a], 8)
        s[c] = (s[c] + s[d]) & 0xffffffff
        s[b] = rotl32(s[b] ^ s[c], 7)
    for _ in range(10):
        qr(0, 4, 8, 12), qr(1, 5, 9, 13), qr(2, 6, 10, 14), qr(3, 7, 11, 15)
        qr(0, 5, 10, 15), qr(1, 6, 11, 12), qr(2, 7, 8, 13), qr(3, 4, 9, 14)
    return struct.pack("<8I", *(s[0:4] + s[12:16]))


def xseal(key, nonce, aad, pt):
    # XChaCha20-Poly1305: OpenSSL's ChaCha20-Poly1305 under the subkey of HChaCha20
    return openssl_seal(hchacha20(key, nonce), bytes(4) + nonce[16:], aad, pt)


def b2mac(key, data):
    return hashlib.blake2s(data, key=key, digest_size=16).digest()


# the outputs that draft-irtf-cfrg-xchacha-03 publishes for its vectors of HChaCha20 and of
# XChaCha20-Poly1305, the tag after the ciphertext's first 32 bytes
HCHACHA_VECTOR = bytes.fromhex("82413b4227b27bfed30e42508a877d73a0f9e4d58a74a853c12ec41326d3ecdc")
XCHACHA_VECTOR = (bytes.fromhex("bd6d179d3e83d43b9576579493c0e939572a1700252bfaccbed2902c21396cbb"),
                  bytes.fromhex("c0875924c1c7987947deafd8780acf49"))


def cookie(seed, pt_len=0, tamper=0, *_):
    # what harness.c prints for the cookie case `seed`, or for the vectors of the draft for seed 0
    def gen(stream, n):
        return bytes((seed * 167 + stream * 59 + j * 13 + (j >> 8) * 7 + (j * j >> 5)) % 256
                     for j in range(n))
    pt_len = min(pt_len, 256)
    key, nonce, aad, pt = gen(0, 32), gen(1, 24), gen(2, 16), gen(3, pt_len)
    hkey, hnonce = key, nonce
    if seed == 0:
        key, hkey = bytes(range(0x80, 0xa0)), bytes(range(32))
        nonce = bytes(range(0x40, 0x58))
        hnonce = bytes.fromhex("000000090000004a0000000031415927")
        aad = bytes([0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7])
        pt = RFC_PLAINTEXT
    # the cookie reply is sealed with the 16 bytes the harness holds as associated data, the
    # draft's 12 followed by what it wrote before them
    first = aad + gen(2, 16)[len(aad):]
    out = list(hchacha20(hkey, hnonce))
    sealed = xseal(key, nonce, aad, pt)
    if seed == 0:
        assert bytes(out) == HCHACHA_VECTOR, "HChaCha20 differs from the draft's vector"
        assert (sealed[:32], sealed[-16:]) == XCHACHA_VECTOR, "XChaCha20 differs from the draft's"
    out += [1] + list(sealed)
    out += [0, "kept"] if 0 < tamper <= len(sealed) else [1] + list(pt)
    ckey = hashlib.blake2s(b"cookie--" + key).digest()
    made = b2mac(key, nonce[4:8] + nonce[2:4])
    out += list(ckey) + list(made) + list(b2mac(made, pt))
    out += [1] + list(xseal(ckey, nonce, first, made))
    # a flipped byte of the reply's nonce, sealed cookie or tag breaks the tag; the type and the
    # index before them are not read
    out += [0] + [0xaa] * 16 if 8 < tamper <= 64 else [1] + list(made)
    msg = gen(4, 148)
    mac1 = b2mac(hashlib.blake2s(b"mac1----" + key).digest(), msg[:116])
    mac2 = b2mac(made, msg[:116] + mac1)
    # the first MAC covers the message before it and itself, the second everything
    out += list(mac1 + mac2) + [1, 1, int(seed % 148 >= 132), 0]
    return "".join(f" {x}" for x in out)


def x25519_pub(k):
    return openssl_x25519(k, bytes([9] + [0] * 31))


def noise(seed, tamper=0, *_):
    # the handshake of WireGuard, Noise IKpsk2, as section 5.4 of its paper writes it, with an
    # initiation whose byte `tamper - 1` is flipped before the responder takes it
    def gen(stream, n):
        return bytes((seed * 167 + stream * 59 + j * 13 + (j >> 8) * 7 + (j * j >> 5)) % 256
                     for j in range(n))

    def h(*parts):
        return hashlib.blake2s(b"".join(parts)).digest()

    def mac(k, m):
        return hmac.new(k, m, hashlib.blake2s).digest()

    def kdf(key, data, n):
        t0, out, prev = mac(key, data), [], b""
        for i in range(1, n + 1):
            prev = mac(t0, prev + bytes([i]))
            out.append(prev)
        return out

    def aead(k, pt, aad):
        return openssl_seal(k, bytes(12), aad, pt)
    spriv_i, spriv_r, psk, epriv_i, epriv_r = (gen(s, 32) for s in range(5))
    ts = gen(5, 12)
    sender, index = (seed * 7919 + 1) & 0xffffffff, (seed * 104729 + 3) & 0xffffffff
    spub_i, spub_r, epub_i, epub_r = map(x25519_pub, (spriv_i, spriv_r, epriv_i, epriv_r))
    c = h(b"Noise_IKpsk2_25519_ChaChaPoly_BLAKE2s")
    hh = h(h(c, b"WireGuard v1 zx2c4 Jason@zx2c4.com"), spub_r)
    hh = h(hh, epub_i)
    c = kdf(c, epub_i, 1)[0]
    c, k = kdf(c, openssl_x25519(epriv_i, spub_r), 2)
    enc_static = aead(k, spub_i, hh)
    hh = h(hh, enc_static)
    c, k = kdf(c, openssl_x25519(spriv_i, spub_r), 2)
    enc_ts = aead(k, ts, hh)
    hh = h(hh, enc_ts)
    msg = bytes([1, 0, 0, 0]) + sender.to_bytes(4, "little") + epub_i + enc_static + enc_ts
    msg += b2mac(h(b"mac1----", spub_r), msg) + bytes(16)
    out = [1] + list(msg)
    pos = tamper - 1
    if 8 <= pos < 116:
        # the ephemeral key, the sealed static key and the sealed timestamp are authenticated
        return finish_noise(out + [0], ts, seed)
    if 4 <= pos < 8:
        # the index is not, and the response carries the flipped one back
        sender ^= 1 << ((pos - 4) * 8)
    out += [1] + list(spub_i) + list(ts) + [sender]
    hr = h(hh, epub_r)
    cr = kdf(c, epub_r, 1)[0]
    cr = kdf(cr, openssl_x25519(epriv_r, epub_i), 1)[0]
    cr = kdf(cr, openssl_x25519(epriv_r, spub_i), 1)[0]
    cr, tau, k = kdf(cr, psk, 3)
    hr = h(hr, tau)
    resp = bytes([2, 0, 0, 0]) + index.to_bytes(4, "little") + sender.to_bytes(4, "little") \
        + epub_r + aead(k, b"", hr)
    resp += b2mac(h(b"mac1----", spub_i), resp) + bytes(16)
    t1, t2 = kdf(cr, b"", 2)
    # the responder sends with the second key and receives with the first, the initiator the reverse
    out += [1] + list(resp) + list(t2) + list(t1) + [1] + list(t1) + list(t2)
    return finish_noise(out, ts, seed)


def finish_noise(out, ts, seed):
    # three comparisons of timestamps: one with itself, and with one whose byte is flipped
    ts2 = bytearray(ts)
    ts2[11 - seed % 12] ^= 1
    out += [0, int(bytes(ts2) > ts), int(ts > bytes(ts2))]
    return " ".join(map(str, out))


CALLS = {
    "kindOf": lambda xs: kind_of(xs[0]),
    "capped": lambda xs: capped(xs[0]),
    "checksum": checksum,
    "isqrt": lambda xs: math.isqrt(xs[0]),
    "countAbove": lambda xs: count_above(*xs),
    "cursor": lambda xs: cursor(*xs),
    "bump": bump,
    "pool": pool,
    "wire": lambda xs: wire(*xs),
    "aead": lambda xs: aead(*xs),
    "record": lambda xs: record(*xs),
    "blake2s": lambda xs: blake2s(*xs),
    "hkdf": lambda xs: hkdf(*xs),
    "x25519": lambda xs: x25519(*xs),
    "cookie": lambda xs: cookie(*xs),
    "noise": lambda xs: noise(*xs),
}

name = sys.argv[1]
REACTORS = {"upper": upper, "http": http, "lineServer": line_server, "kv": kv,
            "crcRecords": crc_records, "sums": sums}
if name in REACTORS:
    out, status = REACTORS[name](sys.stdin.buffer.read())
    sys.stdout.buffer.write(out)
    sys.exit(status)
for line in sys.stdin:
    if line.split():
        print(CALLS[name]([int(x) for x in line.split()]))
