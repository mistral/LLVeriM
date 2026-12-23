/* A restrict parameter written after the setjmp, then a jump: C17 value 1 in the caller's object. */
#include <setjmp.h>
extern jmp_buf b;
void g(void);
__attribute__((noinline)) int f(int *restrict q) {
  *q = 0;
  if (setjmp(b)) return *q;
  *q = 1;
  g();
  return 0;
}
