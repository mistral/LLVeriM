/* An alloca array element passed to w as in N7, then a jump: indeterminate in C17. */
#include <setjmp.h>
extern jmp_buf b;
void g(void);
volatile int sink;
__attribute__((noinline)) void peek(int *p) { sink = *p; }
static void w(int *p) { *p = 2; peek(p); *p = 1; }
__attribute__((noinline)) int f(int i, int k) {
  int a[4] = {0};
  a[i] = 1;
  if (setjmp(b)) return a[k];
  w(&a[i]);
  g();
  return 0;
}
