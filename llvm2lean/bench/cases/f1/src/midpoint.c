/* F1 midpoint: floor((a + b) / 2) without overflow, for every pair of ints, as
   (a & b) + ((a ^ b) >> 1). The right shift of a negative int is implementation-defined in C
   (arithmetic in Clang); in IR it is an `ashr`. mid is external and noinline. */
int printf(const char *, ...);

__attribute__((noinline)) int mid(int a, int b) { return (a & b) + ((a ^ b) >> 1); }

int main(void) {
  int x = mid(2147483647, 2147483645);   /* 2147483646: a + b would overflow */
  int y = mid(-7, 2);                    /* -3 = floor(-5 / 2) */
  int z = mid(-2147483647 - 1, -2147483647 - 1); /* INT_MIN */
  printf("%d %d %d\n", x, y, z);
  return mid(10, 20);                    /* 15 */
}
