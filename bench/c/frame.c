/* frame: a framed-protocol parser. A frame on descriptor 0 is len:u8, payload[len], sum:u8 where
   sum is the byte sum of the payload mod 256. A good frame's payload is written to descriptor 1
   and a bad checksum writes "!". Exit 0 at end of input between frames, 3 inside a frame. */
#include "rt.h"

static u8 inb[64], pay[256];
static int ph; /* 0 header, 1 body, 2 checksum */
static u64 len, pos;
static u8 acc;

static void feed(u8 c) {
  if (ph == 0) {
    len = c;
    pos = 0;
    acc = 0;
    ph = c == 0 ? 2 : 1;
  } else if (ph == 1) {
    if (pos < len) {
      pay[pos] = c;
      acc = acc + c;
      pos = pos + 1;
    }
    if (pos >= len) ph = 2;
  } else {
    ph = 0;
    if (c == acc) sys_write(1, pay, len);
    else sys_write(1, "!", 1);
  }
}

int cmain(void) {
  for (;;) {
    u64 r = sys_read(0, inb, 64);
    if (r == 0 || r > 64) return ph == 0 ? 0 : 3;
    for (u64 i = 0; i < r; i++) feed(inb[i]);
  }
}
