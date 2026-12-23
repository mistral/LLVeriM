/* Negative: the setjmp runs in the scope of a variable-length array, execution leaves that scope, then
   the longjmp (C17 7.13.2.1p2: undefined). */
#include <setjmp.h>
#include <stdio.h>
static jmp_buf b;
__attribute__((noinline)) static void jump(void) { longjmp(b, 1); }
int main(int argc, char **argv) {
  (void)argv;
  int n = argc + 3;
  {
    int vla[n];
    vla[0] = 1;
    if (setjmp(b)) { printf("back\n"); return 0; }
    printf("in scope %d\n", vla[0]);
  }
  jump();
  return 1;
}
