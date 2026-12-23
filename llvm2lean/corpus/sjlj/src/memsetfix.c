/* Positive: a non-volatile local changed between setjmp and longjmp, written by memset after the
   landing and before any read: defined, i=0. */
#include <setjmp.h>
#include <stdio.h>
#include <string.h>
static jmp_buf b;
__attribute__((noinline)) static void jump(void) { longjmp(b, 1); }
int main(void) {
  int i = 0;
  if (setjmp(b)) { memset(&i, 0, sizeof i); printf("i=%d\n", i); return 0; }
  i = 7;
  jump();
  return 1;
}
