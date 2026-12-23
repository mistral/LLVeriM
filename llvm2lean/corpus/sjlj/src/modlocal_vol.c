/* Positive twin of modlocal.c: the changed local is volatile, so it keeps its value. */
#include <setjmp.h>
#include <stdio.h>
static jmp_buf b;
__attribute__((noinline)) static void jump(void) { longjmp(b, 1); }
int main(void) {
  volatile int i = 0;
  if (setjmp(b)) { printf("i=%d\n", i); return 0; }
  i = 7;
  jump();
  return 1;
}
