/* Conditional expressions that become select / min / max / abs. */
#include "rt.h"
static int clamp(int x, int lo, int hi) { return x < lo ? lo : x > hi ? hi : x; }
static int iabs(int x) { return x < 0 ? -x : x; }
int main(void) {
  int xs[] = { -50, -3, 0, 7, 99, 1000, -2147483647 };
  int acc = 0, mn = xs[0], mx = xs[0];
  for (int i = 0; i < 7; ++i) { acc += clamp(xs[i], -10, 100) + iabs(xs[i]) % 97; mn = xs[i] < mn ? xs[i] : mn; mx = xs[i] > mx ? xs[i] : mx; }
  printf("%d %d %d\n", acc, mn, mx);
  return acc & 0x7f;
}
