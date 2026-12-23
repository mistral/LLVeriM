/* Sum of an int array; kept out of line (Clang -O1 inlines it into main otherwise). */
__attribute__((noinline)) int sum(const int *a, int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += a[i];
  return s;
}
/* A whole program: the sum of a constant array. */
int main(void) {
  int a[4] = {1, 2, 3, 4};
  return sum(a, 4);
}
