/* Does -O2 keep a non-volatile local modified between setjmp and longjmp in memory? */
#include <setjmp.h>
#include <stdio.h>
static jmp_buf b;
__attribute__((noinline)) static void jump(int v) { longjmp(b, v); }
int run(int n) {
  int i = 0;            /* modified after setjmp: indeterminate after the jump (C17 7.13.2.1p3) */
  volatile int k = 0;   /* volatile: keeps its value */
  if (setjmp(b)) { return i * 100 + k; }
  for (; i < n; i++) k++;
  jump(1);
  return -1;
}
int main(void) { printf("run=%d\n", run(3)); return 0; }
