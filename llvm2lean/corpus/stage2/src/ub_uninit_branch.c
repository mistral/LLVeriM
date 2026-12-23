/* Indeterminate value in C; in IR, a load of uninitialised stack memory (an array, so mem2reg
   cannot fold it). llubi reads a concrete value: 0 under --deterministic, random under --seed. Our
   semantics reads poison, so the branch is UB. This is allowlist entry #1. */
#include "rt.h"
static volatile int idx = 2;
__attribute__((noinline)) static int pick(void) { int a[4]; a[0] = 7; int x = a[idx]; return x > 3 ? 1 : 2; }
int main(void) { int r = pick(); printf("%d\n", r); return r; }
