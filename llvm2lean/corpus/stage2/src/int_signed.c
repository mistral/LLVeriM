/* Signed division and remainder with negative operands, INT_MAX/INT_MIN, arithmetic shift. */
#include "rt.h"
int main(void) {
  int v[] = {7, -7, 13, -13, 1, -1, 2147483647, -2147483647 - 1};
  int d[] = {2, 3, -2, -3, 5, -5, 7, 9};
  unsigned acc = 0;
  for (int i = 0; i < 8; ++i) {
    int q = v[i] / d[i], r = v[i] % d[i];
    printf("%d/%d=%d r%d\n", v[i], d[i], q, r);
    acc = acc * 31u + (unsigned)q + (unsigned)r;
  }
  printf("%d %d\n", -17 >> 2, -17 / 4);
  return (int)(acc & 0x7f);
}
