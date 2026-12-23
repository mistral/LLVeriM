/* One pass of insertion sort: insert a[n] into the sorted prefix a[0..n). */
void insert(int *a, int n) {
  int x = a[n];
  int j = n;
  while (j > 0 && a[j - 1] > x) { a[j] = a[j - 1]; j--; }
  a[j] = x;
}
