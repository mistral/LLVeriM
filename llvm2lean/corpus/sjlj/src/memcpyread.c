/* Negative: a non-volatile local changed between setjmp and longjmp, copied by memcpy after the
   landing (C17 7.13.2.1p3: indeterminate). */
#include <setjmp.h>
#include <stdio.h>
#include <string.h>
static jmp_buf b;
__attribute__((noinline)) static void jump(void) { longjmp(b, 1); }
int main(void) {
  int a = 0, c;
  if (setjmp(b)) { memcpy(&c, &a, sizeof a); printf("a=%d\n", c); return 0; }
  a = 7;
  jump();
  return 1;
}
