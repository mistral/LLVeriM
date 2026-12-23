/* Sum of an int array; kept out of line (Clang -O1 inlines it into twice otherwise). */
__attribute__((noinline)) int sum(const int *a, int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += a[i];
  return s;
}
/* The sum, twice, through two calls. */
int twice(const int *a, int n) { return sum(a, n) + sum(a, n); }
