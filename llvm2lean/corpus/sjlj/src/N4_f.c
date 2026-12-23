/* An alloca registered with reg before the setjmp, then written and a jump: indeterminate in C17. */
#include <setjmp.h>
extern jmp_buf b;
void g(void);
void reg(int *p);
__attribute__((noinline)) int f(void) {
  int x = 0;
  reg(&x);
  if (setjmp(b)) return x;
  x = 1;
  g();
  return 0;
}
