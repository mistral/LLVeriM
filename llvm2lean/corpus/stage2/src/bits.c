/* Bit intrinsics: ctpop, ctlz, cttz, bswap, rotates, overflow builtins. */
#include "rt.h"
int main(void) {
  unsigned x = 0xF0F01234u; unsigned long long y = 0x8000000000000001ULL;
  int pc = __builtin_popcount(x), clz = __builtin_clz(x), ctz = __builtin_ctz(x);
  int pcl = __builtin_popcountll(y), clzl = __builtin_clzll(y >> 1);
  unsigned rot = (x << 7) | (x >> 25);
  unsigned bs = __builtin_bswap32(x);
  unsigned bs16 = __builtin_bswap16((unsigned short)0x1234);
  printf("%d %d %d %d %d %x %x %x\n", pc, clz, ctz, pcl, clzl, rot, bs, bs16);
  unsigned r; int ovf = __builtin_add_overflow(0xFFFFFFF0u, 0x20u, &r);
  int sr; int sovf = __builtin_mul_overflow(1 << 20, 1 << 12, &sr);
  printf("%d %u %d\n", ovf, r, sovf);
  return (pc + clz + ctz) & 0x7f;
}
