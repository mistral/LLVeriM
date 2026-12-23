/* Negative (G1, G2): setjmp in the first iteration of a loop, longjmp after the loop. The loop
   variable changed since the setjmp: indeterminate in C (a load of it at -O0), a redefined phi
   at -O2 (poison at the second return). */
#include <setjmp.h>
#include <stdio.h>
static jmp_buf b;
int main(int argc, char **argv) {
  (void)argv;
  int n = argc + 2;
  for (int i = 0; i < n; i++) {
    if (i == 0) { if (setjmp(b)) { printf("i=%d\n", i); return 0; } }
  }
  longjmp(b, 1);
}
