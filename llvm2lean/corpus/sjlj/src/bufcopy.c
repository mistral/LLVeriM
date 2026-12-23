/* Negative: a longjmp through a copy of the buffer, which received no setjmp (C17 7.13.2.1p2). glibc's
   buffer holds no address of its own, so the native jump lands. */
#include <setjmp.h>
#include <stdio.h>
#include <string.h>
static jmp_buf b, c;
__attribute__((noinline)) static void jump(void) { longjmp(c, 1); }
int main(void) {
  if (setjmp(b)) { printf("landed\n"); return 0; }
  memcpy(c, b, sizeof b);
  printf("first\n");
  jump();
  return 1;
}
