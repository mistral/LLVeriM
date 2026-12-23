/* UB in C: signed overflow. In IR, `add nsw` gives poison. It becomes immediate UB only when
   the poison reaches a branch or a library-call argument, which happens here because the
   result decides the loop exit and is printed. */
#include "rt.h"
static volatile int big = 2147483600;
int main(void) { int x = big; int n = 0; for (int i = 0; i < 100; ++i) { x += 1; if (x < 0) ++n; } printf("%d %d\n", x, n); return n; }
