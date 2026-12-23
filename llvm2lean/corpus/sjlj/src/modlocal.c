/* Negative: reads a non-volatile local changed between setjmp and longjmp (C17 7.13.2.1p3). */
#include <setjmp.h>
#include <stdio.h>
static jmp_buf b;
__attribute__((noinline)) static void jump(void) { longjmp(b, 1); }
int main(void) {
  int i = 0;
  if (setjmp(b)) { printf("i=%d\n", i); return 0; }
  i = 7;
  jump();
  return 1;
}
