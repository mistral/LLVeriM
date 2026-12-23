/* The buffer overwritten and restored before the longjmp, by volatile stores that every level keeps:
   it holds the setjmp's bytes again at the jump, and the native jump lands. */
#include <setjmp.h>
#include <stdio.h>
static jmp_buf b;
__attribute__((noinline)) static void jump(void) { longjmp(b, 1); }
int main(void) {
  if (setjmp(b)) { printf("landed\n"); return 0; }
  volatile unsigned char *p = (volatile unsigned char *)b;
  unsigned char old = p[0];
  p[0] = (unsigned char)(old ^ 1);
  p[0] = old;
  printf("first\n");
  jump();
  return 1;
}
