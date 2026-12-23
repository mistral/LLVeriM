/* An alloca array element set to 2, read by peek, set back to 1, then a jump: indeterminate in C17. */
#include <setjmp.h>
extern jmp_buf b;
void g(void);
volatile int sink;
__attribute__((noinline)) void peek(const int *p) { sink = *p; }
__attribute__((noinline)) int f(int i, int k) {
  int a[4] = {0, 0, 0, 0};
  a[i] = 1;
  if (setjmp(b)) return a[k];
  a[i] = 2; peek(&a[i]); a[i] = 1;
  g();
  return 0;
}
