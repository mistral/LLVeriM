/* A malloc'd block incremented in a loop whose call jumps at i == 3: C17 value 4. */
#include <setjmp.h>
#include <stdlib.h>
extern jmp_buf b;
void g5(int i);
__attribute__((noinline)) int f(int n) {
  int *p = malloc(4);
  *p = 0;
  if (setjmp(b)) return *p;
  for (int i = 0; i < n; i++) { *p += 1; g5(i); }
  return -1;
}
