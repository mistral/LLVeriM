/* 128-bit integer arithmetic (i128 mul/udiv/urem/ashr in IR). */
#include "rt.h"
typedef unsigned __int128 u128; typedef __int128 i128;
static void print_u128(u128 x) { printf("%llx%016llx\n", (unsigned long long)(x >> 64), (unsigned long long)x); }
int main(void) {
  u128 a = ((u128)0xFFFFFFFFFFFFFFFFULL << 64) | 0x123; u128 b = 0x1000000000000ULL;
  print_u128(a * b); print_u128(a / 7); print_u128(a % 1000003);
  i128 n = -((i128)1 << 100);
  printf("%d %d\n", n < 0, (int)(n >> 98));
  return (int)(a % 127);
}
