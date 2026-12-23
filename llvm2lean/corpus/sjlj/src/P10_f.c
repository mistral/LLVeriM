/* A restrict parameter: *q = 1; g(); *q = 2;, the jump in g: C17 value 1 in the caller's object. */
#include <setjmp.h>
extern jmp_buf b;
void g(void);
__attribute__((noinline)) void f(int *restrict q) {
  *q = 0;
  if (setjmp(b)) return;
  *q = 1;
  g();
  *q = 2;
}
