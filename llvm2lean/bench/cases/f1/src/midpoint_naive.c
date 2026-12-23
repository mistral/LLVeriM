/* F1 midpoint_naive (mutant of midpoint, and the naive form a proof shows buggy):
   (a + b) / 2 overflows at (INT_MAX, INT_MAX - 2). mid is external and noinline. */
int printf(const char *, ...);

__attribute__((noinline)) int mid(int a, int b) { return (a + b) / 2; }

int main(void) {
  int x = mid(2147483647, 2147483645);   /* a + b overflows: C UB, IR poison returned noundef */
  int y = mid(-7, 2);
  int z = mid(-2147483647 - 1, -2147483647 - 1);
  printf("%d %d %d\n", x, y, z);
  return mid(10, 20);
}
