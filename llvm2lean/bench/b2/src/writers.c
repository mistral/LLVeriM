/* B2's two writers and sum, kept out of line (Clang -O1 inlines them into the callers otherwise),
   and two callers. */
__attribute__((noinline)) void add_all(int *a, int n, int k) {
  for (int i = 0; i < n; i++) a[i] += k;
}
__attribute__((noinline)) int sum(const int *a, int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += a[i];
  return s;
}
__attribute__((noinline)) void copy(int *restrict dst, const int *restrict src, int n) {
  for (int i = 0; i < n; i++) dst[i] = src[i];
}
/* add_all on a, then the sum of b. */
int add_then_sum(int *a, int n, int k, const int *b, int m) {
  add_all(a, n, k);
  return sum(b, m);
}
/* copy, then whether the two arrays have the same sum. */
int copy_then_sums(int *dst, const int *src, int n) {
  copy(dst, src, n);
  return sum(dst, n) == sum(src, n);
}
