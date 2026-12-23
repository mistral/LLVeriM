/* F2 partition: Lomuto-style partition of an int array around a pivot value, in place.
   main checks the partition property, the split index and one element. */
__attribute__((noinline)) unsigned partition(int *a, unsigned n, int pivot) {
  unsigned k = 0;
  for (unsigned i = 0; i < n; i++) {
    if (a[i] < pivot) {
      int t = a[i];
      a[i] = a[k];
      a[k] = t;
      k++;
    }
  }
  return k;
}

int main(void) {
  int a[7] = {9, 2, 7, 4, 1, 8, 3};
  unsigned k = partition(a, 7, 5); /* a = {2, 4, 1, 3, 7, 8, 9}, k = 4 */
  int ok = 1;
  for (unsigned i = 0; i < 7; i++) ok &= (i < k) == (a[i] < 5);
  return ok * 100 + (int)k * 10 + a[3]; /* 100 + 40 + 3 = 143 */
}
