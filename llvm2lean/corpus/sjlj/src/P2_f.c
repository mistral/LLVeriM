/* P1 with a block from a function marked __attribute__((malloc)): C17 value 1. */
#include <setjmp.h>
extern jmp_buf b;
void g(void);
__attribute__((malloc)) int *mk(void);
__attribute__((noinline)) int f(void) {
  int *p = mk();
  *p = 0;
  if (setjmp(b)) return *p;
  *p = 1;
  g();
  return 0;
}
