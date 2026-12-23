/* A malloc'd block: w(p) writes 2, peeks, writes 1 back; then a jump: C17 value 1. */
#include <setjmp.h>
#include <stdlib.h>
extern jmp_buf b;
void g(void);
volatile int sink;
__attribute__((noinline)) void peek(int *p) { sink = *p; }
static void w(int *p) { *p = 2; peek(p); *p = 1; }
__attribute__((noinline)) int f(void) {
  int *p = malloc(4);
  *p = 1;
  if (setjmp(b)) return *p;
  w(p);
  g();
  return 0;
}
