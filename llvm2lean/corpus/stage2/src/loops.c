/* for / while / do-while, nested loops with break and continue. */
#include "rt.h"
int main(void) {
  unsigned s1 = 0, s2 = 0, s3 = 0, nest = 0;
  for (unsigned i = 0; i < 1000; ++i) s1 += i * i;
  unsigned j = 0; while (j < 77) { s2 += j ^ (j >> 1); j += 3; }
  unsigned k = 10; do { s3 = s3 * 3 + k; } while (--k);
  for (int a = 0; a < 20; ++a)
    for (int b = a; b < 20; ++b) { if ((a + b) % 7 == 0) continue; if (b > 17) break; nest += a * b; }
  printf("%u %u %u %u\n", s1, s2, s3, nest);
  return (int)((s1 + s2 + s3 + nest) & 0x7f);
}
