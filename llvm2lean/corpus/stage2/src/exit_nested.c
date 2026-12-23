/* exit(42) from a nested call after output. */
#include "rt.h"
static void check(int v) { if (v > 10) { printf("exiting at %d\n", v); exit(v - 12 + 42); } }
int main(void) { for (int i = 0; i < 100; i += 3) check(i); return 0; }
