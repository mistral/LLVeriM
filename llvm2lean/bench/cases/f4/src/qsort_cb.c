/* F4 qsort_cb: the C library's qsort calls back into the module's comparator. qsort is only
   declared here; the card links corpus/libc/libc.c into the IR (link_libc), so the IR and its
   native run take libc.c's qsort, the sanitizers' build of this source glibc's. */
typedef __SIZE_TYPE__ size_t;
void qsort(void *, size_t, size_t, int (*)(const void *, const void *));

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
