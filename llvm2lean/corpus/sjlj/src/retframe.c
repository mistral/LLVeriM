/* Negative: longjmp to the buffer of a setjmp whose function has returned (C17 7.13.2.1p2). */
#include <setjmp.h>
#include <stdio.h>
static jmp_buf b;
__attribute__((noinline)) static int setter(void) { if (setjmp(b)) return 1; return 0; }
int main(void) {
  printf("set=%d\n", setter());
  longjmp(b, 1);
}
