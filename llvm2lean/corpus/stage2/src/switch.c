/* Dense switch (lookup table at -O2), sparse switch, fall-through. */
#include "rt.h"
static int dense(int x) { switch (x) { case 0: return 11; case 1: return 22; case 2: return 33; case 3: return 44; case 4: return 55; case 5: return 66; default: return -1; } }
static int sparse(int x) { switch (x) { case -100: return 1; case 7: return 2; case 1000: return 3; case 65536: return 4; case 99999: return 5; default: return 0; } }
static int fallthrough(int x) { int r = 0; switch (x & 3) { case 0: r += 1; /* fall through */ case 1: r += 10; break; case 2: r += 100; /* fall through */ default: r += 1000; } return r; }
int main(void) {
  int acc = 0; int keys[] = { -100, 7, 1000, 65536, 99999, 3 };
  for (int i = -1; i < 7; ++i) acc += dense(i);
  for (int i = 0; i < 6; ++i) acc += sparse(keys[i]) * (i + 1);
  for (int i = 0; i < 8; ++i) acc += fallthrough(i);
  printf("%d\n", acc);
  return acc & 0x7f;
}
