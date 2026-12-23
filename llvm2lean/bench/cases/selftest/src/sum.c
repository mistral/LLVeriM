/* bench/b2/src/sum.c's function, with a main that calls it on a five-element array. */
int printf(const char *, ...);

/* Sum of an int array. */
int sum(const int *a, int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += a[i];
  return s;
}

int main(void) {
  int a[5] = {1, 2, 3, 4, 5};
  int s = sum(a, 5);
  printf("sum = %d\n", s);
  return s;
}
