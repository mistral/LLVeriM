/* Positive: 200,000 jumps back to one setjmp, each from inside a fresh 4 KiB variable-length array
   allocated after it. Each landing restores the stack, so the run needs one array's stack, not 800 MB. */
#include <setjmp.h>
#include <stdio.h>
static jmp_buf b;
static int rounds;
__attribute__((noinline)) static void jump(const char *p) { if (p[0] == 1) longjmp(b, 1); }
int main(int argc, char **argv) {
  (void)argv;
  int n = 4095 + argc;
  setjmp(b);
  if (rounds < 200000) {
    char vla[n];
    vla[0] = 1;
    rounds++;
    jump(vla);
  }
  printf("rounds=%d\n", rounds);
  return 0;
}
