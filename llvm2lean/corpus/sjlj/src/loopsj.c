/* Positive twin of loopredef.c (G2): a setjmp in a loop, each jump back to the newest record,
   nothing it reads changed in between. */
#include <setjmp.h>
#include <stdio.h>
static jmp_buf b;
static int count;
__attribute__((noinline)) static void jump(void) { longjmp(b, 1); }
int main(int argc, char **argv) {
  (void)argv;
  int n = argc + 2;
  for (int i = 0; i < n; i++) {
    if (setjmp(b) == 0) { count++; jump(); }
  }
  printf("count=%d\n", count);
  return 0;
}
