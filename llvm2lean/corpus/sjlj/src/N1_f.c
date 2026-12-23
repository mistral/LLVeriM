/* P11 with work static in the same unit, so inlined: C17 value 1. */
#include <setjmp.h>
#include <stdlib.h>
extern jmp_buf b;
static void work(int *p) { *p = 1; longjmp(b, 1); }
__attribute__((noinline)) int f(void) {
  int *p = malloc(4);
  *p = 0;
  if (setjmp(b)) return *p;
  work(p);
  return 0;
}
