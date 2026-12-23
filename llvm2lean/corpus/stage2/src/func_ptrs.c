/* Function-pointer tables and a comparison callback. */
#include "rt.h"
typedef int (*binop)(int, int);
static int add(int a, int b) { return a + b; }
static int sub(int a, int b) { return a - b; }
static int mul(int a, int b) { return a * b; }
static int fold(const int *xs, int n, int init, binop f) { for (int i = 0; i < n; ++i) init = f(init, xs[i]); return init; }
static void sort_with(int *a, int n, int (*cmp)(const void *, const void *)) { for (int i = 0; i < n; ++i) for (int j = i + 1; j < n; ++j) if (cmp(&a[i], &a[j]) > 0) { int t = a[i]; a[i] = a[j]; a[j] = t; } }
static int desc(const void *x, const void *y) { return *(const int *)y - *(const int *)x; }
int main(void) {
  binop ops[3] = { add, sub, mul }; int xs[5] = { 3, 1, 4, 1, 5 };
  int r[3]; for (int i = 0; i < 3; ++i) r[i] = fold(xs, 5, i + 1, ops[i]);
  sort_with(xs, 5, desc);
  printf("%d %d %d | %d %d %d %d %d\n", r[0], r[1], r[2], xs[0], xs[1], xs[2], xs[3], xs[4]);
  return (r[0] + r[1] + r[2]) & 0x7f;
}
