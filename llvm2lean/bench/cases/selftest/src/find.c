/* bench/b2/src/find.c's function, with a main that searches a present and an absent key. */
int printf(const char *, ...);

/* Linear search: the first index holding key, or -1. */
int find(const int *a, int n, int key) {
  for (int i = 0; i < n; i++)
    if (a[i] == key) return i;
  return -1;
}

int main(void) {
  int a[5] = {3, 1, 4, 1, 5};
  int i = find(a, 5, 1);
  int j = find(a, 5, 9);
  printf("find 1 -> %d, find 9 -> %d\n", i, j);
  return i;
}
