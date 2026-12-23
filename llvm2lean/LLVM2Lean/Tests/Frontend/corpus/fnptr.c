/* Function pointers: tables, callbacks (qsort), returning function pointers. */
#include <stdio.h>
#include <stdlib.h>
typedef int (*binop)(int, int);
static int add(int a, int b) { return a + b; }
static int sub(int a, int b) { return a - b; }
static int mul(int a, int b) { return a * b; }
static binop table[3] = { add, sub, mul };
binop pick(int i) { return table[i % 3]; }
int apply(binop f, int a, int b) { return f(a, b); }
static int cmp(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
int main(void) {
  int v[6] = { 5, 3, 9, 1, 7, 2 };
  qsort(v, 6, sizeof v[0], cmp);
  int s = 0; for (int i = 0; i < 9; i++) s += apply(pick(i), i, 2);
  printf("%d %d %d\n", s, v[0], v[5]);
  return 0;
}
