/* Uninitialised malloc memory summed and printed (the same allowlist #1 situation, on the heap). */
#include "rt.h"
int main(void) { int *p = malloc(8 * sizeof(int)); if (!p) return 1; p[0] = 1; int s = 0; for (int i = 0; i < 8; ++i) s += p[i]; printf("%d\n", s); free(p); return s & 0x7f; }
