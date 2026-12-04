/* The C function that the program pDec of Tests/ModBuildRun.lean calls. It makes an output buffer
   with OutBuf.new, whose result comes back through a result pointer, appends the digits of 4321
   with putDec, reverses the first three bytes of "xyz" in place with Slice.reverse and appends the
   first two of them with put, so the buffer holds "4321zy". It returns 40 plus the buffer's length,
   46, when the bytes are right, and a status below 40 that names the first wrong check otherwise. */
typedef unsigned long u64;
struct outbuf { unsigned char bytes[512]; u64 len, pos; };

struct outbuf mpc_Httpd_OutBuf_new_512(void);
void mpc_Httpd_OutBuf_putDec_512(struct outbuf *o, u64 v);
void mpc_Millipede_Lib_Slice_reverse_UInt8_Millipede_instDataUInt8_instInhabitedUInt8_20(
  unsigned char *s, u64 len);
void mpc_Httpd_OutBuf_put_512_20(struct outbuf *o, const unsigned char *src, u64 len);

u64 c_dec(u64 x) {
  (void)x;
  struct outbuf o = mpc_Httpd_OutBuf_new_512();
  if (o.len != 0 || o.pos != 0) return 1;
  mpc_Httpd_OutBuf_putDec_512(&o, 4321);
  unsigned char s[3] = { 'x', 'y', 'z' };
  mpc_Millipede_Lib_Slice_reverse_UInt8_Millipede_instDataUInt8_instInhabitedUInt8_20(s, 3);
  if (s[0] != 'z' || s[1] != 'y' || s[2] != 'x') return 2;
  mpc_Httpd_OutBuf_put_512_20(&o, s, 2);
  const char *want = "4321zy";
  if (o.len != 6) return 3;
  for (int i = 0; i < 6; i++)
    if (o.bytes[i] != (unsigned char)want[i]) return 4;
  return 40 + o.len;
}
