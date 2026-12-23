/* A malloc'd block written after the setjmp, then a jump from another unit (g): C17 value 1. */
#include <setjmp.h>
#include <stdlib.h>
extern jmp_buf b;
void g(void);
__attribute__((noinline)) int f(void) {
  int *p = malloc(4);
  *p = 0;
  if (setjmp(b)) return *p;
  *p = 1;
  g();
  return 0;
}
