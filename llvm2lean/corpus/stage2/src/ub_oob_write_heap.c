/* UB: write past the end of a malloc'd buffer. */
#include "rt.h"
int main(void) { int *p = malloc(4 * sizeof(int)); if (!p) return 1; for (int i = 0; i <= 4; ++i) p[i] = i; int s = p[0] + p[3]; free(p); printf("%d\n", s); return s; }
