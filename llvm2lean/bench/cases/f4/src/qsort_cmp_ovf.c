/* F4 mutant of qsort_local: the comparator returns x - y, and the array holds INT_MIN beside
   positive values. Every comparison sort compares INT_MIN with some element >= 1, and both
   INT_MIN - y and x - INT_MIN overflow for x, y >= 1: signed overflow on the first such call. */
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
  return x - y;
}

int main(void) {
  int a[4] = {3, 1, -2147483647 - 1, 2};
  qsort(a, 4, sizeof a[0], cmp_int);
  return a[3]; /* 3 if the sort were defined */
}
