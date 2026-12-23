/* A malloc'd block written after the setjmp, read by use(p) after the jumping call: C17 value 1. */
#include <setjmp.h>
#include <stdlib.h>
extern jmp_buf b;
void g(void);
void use(int *p);
__attribute__((noinline)) int f(void) {
  int *p = malloc(4);
  *p = 0;
  if (setjmp(b)) return *p;
  *p = 1;
  g();
  use(p);
  return 0;
}
