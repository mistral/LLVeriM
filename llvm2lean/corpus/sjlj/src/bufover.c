/* Negative: the buffer overwritten between setjmp and longjmp, one bit of its first byte flipped
   (glibc keeps the saved %rbx there). The landing leaves by exit, so the changed register is not
   returned to main's caller. */
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
static jmp_buf b;
__attribute__((noinline)) static void jump(void) { longjmp(b, 1); }
int main(void) {
  if (setjmp(b)) { printf("landed\n"); exit(0); }
  volatile unsigned char *p = (volatile unsigned char *)b;
  p[0] = (unsigned char)(p[0] ^ 1);
  printf("first\n");
  jump();
  return 1;
}
