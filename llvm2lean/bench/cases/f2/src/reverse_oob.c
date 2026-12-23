/* MUTANT of reverse_inplace.c (oob). F2 reverse_inplace: in-place reversal of an int array through a pointer argument.
   `reverse` is noinline and external, so main cannot fold it; main checks the result by a
   position-weighted checksum. No header: the program declares what it uses. */
__attribute__((noinline)) void reverse(int *a, unsigned n) {
  if (n == 0)
    return;
  unsigned i = 0, j = n; /* MUTANT oob: j starts one past the end */
  while (i < j) {
    int t = a[i];
    a[i] = a[j];
    a[j] = t;
    i++;
    j--;
  }
}

int main(void) {
  int a[5] = {1, 2, 3, 4, 5};
  int b[4] = {10, 20, 30, 40};
  reverse(a, 5);
  reverse(b, 4);
  reverse(a, 0);
  int s = 0;
  for (int i = 0; i < 5; i++) s += (i + 1) * a[i]; /* 5,4,3,2,1 -> 35 */
  for (int i = 0; i < 4; i++) s += (i + 1) * b[i]; /* 40,30,20,10 -> 200 */
  return s;                                        /* 235 */
}
