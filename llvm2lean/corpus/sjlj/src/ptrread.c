/* Negative: a non-volatile local changed between setjmp and longjmp, read after the landing through a
   pointer in a callee (C17 7.13.2.1p3: indeterminate). */
#include <setjmp.h>
#include <stdio.h>
static jmp_buf b;
__attribute__((noinline)) static void jump(void) { longjmp(b, 1); }
__attribute__((noinline)) static void show(const int *p) { printf("i=%d\n", *p); }
int main(void) {
  int i = 0;
  if (setjmp(b)) { show(&i); return 0; }
  i = 7;
  jump();
  return 1;
}
