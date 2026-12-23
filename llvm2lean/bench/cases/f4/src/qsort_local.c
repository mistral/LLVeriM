/* F4 qsort_local: as qsort_cb, with qsort defined in the module: the body is
   corpus/libc/libc.c:241-250 verbatim (insertion sort, byte-wise swaps), the form in which the
   repository links libc into a module as IR. noinline keeps the callback indirect at -O2. */
typedef __SIZE_TYPE__ size_t;
typedef unsigned char uchar;

__attribute__((noinline)) void qsort(void *base, size_t n, size_t sz, int (*cmp)(const void *, const void *)) {
  uchar *b = base;
  for (size_t i = 1; i < n; i++)
    for (size_t j = i; j > 0 && cmp(b + (j - 1) * sz, b + j * sz) > 0; j--)
      for (size_t k = 0; k < sz; k++) {
        uchar t = b[(j - 1) * sz + k];
        b[(j - 1) * sz + k] = b[j * sz + k];
        b[j * sz + k] = t;
      }
}

__attribute__((noinline)) int cmp_int(const void *a, const void *b) {
  int x = *(const int *)a, y = *(const int *)b;
  return (x > y) - (x < y);
}

int main(void) {
  int a[6] = {5, -3, 9, 0, 9, -7};
  qsort(a, 6, sizeof a[0], cmp_int); /* -7 -3 0 5 9 9 */
  int ok = 1;
  for (int i = 1; i < 6; ++i)
    ok &= a[i - 1] <= a[i];
  return ok * 40 + (a[0] + 7) + a[5]; /* 40 + 0 + 9 = 49 */
}
