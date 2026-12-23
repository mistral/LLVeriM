/* An alloca array element stored with the value it already holds, then a jump: C17 value 1. */
#include <setjmp.h>
extern jmp_buf b;
void g(void);
__attribute__((noinline)) int f(int i, int k) {
  int a[4] = {0};
  a[i] = 1;
  if (setjmp(b)) return a[k];
  a[i] = 1;
  g();
  return 0;
}
