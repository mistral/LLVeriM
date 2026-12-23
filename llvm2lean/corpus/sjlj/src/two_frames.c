/* A jump across two frames, each with stack data, back to main. */
#include <setjmp.h>
#include <stdio.h>
static jmp_buf b;
__attribute__((noinline)) static void h(int d) { char buf[16]; buf[0] = (char)d; if (buf[0] > 1) longjmp(b, d); }
__attribute__((noinline)) static int g(int d) { int x[4] = {d, d, d, d}; h(x[2] + 1); return x[0]; }
__attribute__((noinline)) static int f(int d) { int y = g(d) * 2; return y; }
int main(void) {
  if (setjmp(b)) { printf("back in main\n"); return 0; }
  printf("before\n");
  f(4);
  printf("not reached\n");
  return 1;
}
