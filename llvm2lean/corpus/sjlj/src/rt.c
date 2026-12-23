/* Round trip: setjmp, then longjmp from a callee with 5, then with 0 (which arrives as 1). */
#include <setjmp.h>
#include <stdio.h>
static jmp_buf b;
__attribute__((noinline)) static void thrower(int v) { longjmp(b, v); }
int main(void) {
  int r = 0;
  switch (setjmp(b)) {
  case 0: printf("first\n"); thrower(5); break;
  case 5: printf("second v=5\n"); thrower(0); break;
  case 1: printf("third v=1\n"); r = 0; break;
  default: printf("unexpected\n"); r = 1;
  }
  return r;
}
