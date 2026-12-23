/* Unsigned wrap-around, narrow types, shifts, a hash mix loop. */
#include "rt.h"
typedef unsigned int u32; typedef unsigned long long u64; typedef unsigned char u8;
static u32 mix(u32 x) { x ^= x >> 16; x *= 0x7feb352dU; x ^= x >> 15; x *= 0x846ca68bU; x ^= x >> 16; return x; }
int main(void) {
  u32 a = 0xFFFFFFFFu; a += 2;
  u8 b = 250; b += 10;
  u64 c = 0; c -= 1;
  u32 h = 0; for (u32 i = 0; i < 100; ++i) h = mix(h + i);
  printf("%u %u %llu %u\n", a, (u32)b, c, h);
  printf("%x %llx\n", a << 31, c >> 3);
  return (int)(h & 0x7f);
}
