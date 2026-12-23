/* Signed and unsigned bit-fields, truncation on store, a 40-bit field. */
#include "rt.h"
struct B { unsigned a : 3; signed b : 5; unsigned c : 12; unsigned d : 1; unsigned long long e : 40; };
int main(void) {
  struct B x = {0};
  x.a = 9; x.b = -3; x.c = 4095; x.d = 1; x.e = 0x123456789aULL;
  unsigned acc = 0;
  for (int i = 0; i < 10; ++i) { x.a += 3; x.c -= 17; acc += x.a + x.c + (unsigned)x.b; x.b++; }
  printf("%u %d %u %u %llu %u\n", x.a, x.b, x.c, x.d, (unsigned long long)x.e, (unsigned)sizeof x);
  return (int)(acc & 0x7f);
}
