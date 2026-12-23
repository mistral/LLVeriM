/* Negative: setjmp called through a pointer, which suppresses glibc's setjmp macro (C17 7.13p3:
   undefined). At -O0 the call is indirect; -O1 and -O2 make it a direct call. */
#include <setjmp.h>
#include <stdio.h>
static jmp_buf b;
__attribute__((noinline)) static void jump(void) { longjmp(b, 1); }
int main(void) {
  int (*sj)(jmp_buf) = setjmp;
  if (sj(b)) { printf("landed\n"); return 0; }
  printf("first\n");
  jump();
  return 1;
}
