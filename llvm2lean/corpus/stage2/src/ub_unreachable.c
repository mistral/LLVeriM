/* UB: __builtin_unreachable() reached. */
#include "rt.h"
static volatile int sel = 3;
static int f(int x) { switch (x) { case 0: return 10; case 1: return 20; default: __builtin_unreachable(); } }
int main(void) { int r = f(sel); printf("%d\n", r); return r; }
