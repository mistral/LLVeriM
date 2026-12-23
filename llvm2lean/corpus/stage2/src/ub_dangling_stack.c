/* UB: use of a pointer to a local whose lifetime has ended. */
#include "rt.h"
__attribute__((noinline)) static int *leak(int v) { int local = v; int *volatile p = &local; return p; }
int main(void) { int *p = leak(42); int v = *p; printf("%d\n", v); return v; }
