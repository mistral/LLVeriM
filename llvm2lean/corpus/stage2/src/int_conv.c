/* Truncation, sign/zero extension, usual arithmetic conversions. */
#include "rt.h"
int main(void) {
  long long big = 0x123456789abcdefLL;
  int t = (int)big;
  signed char sc = (signed char)200;
  unsigned char uc = (unsigned char)-1;
  short s = -2; unsigned short us = (unsigned short)s;
  long long sx = sc; unsigned long long zx = uc;
  int neg = -1; unsigned u = 1;
  printf("%d %d %d %u %lld %llu\n", t, sc, uc, us, sx, zx);
  printf("%d %d\n", neg < (int)u, (unsigned)neg < u);
  return (t ^ sc ^ us) & 0x7f;
}
