/* F1 srem_min: INT_MIN % -1. C17 6.5.5p6 makes a % b UB when a / b is not representable;
   LangRef makes srem overflow immediate UB although the remainder (0) does not overflow.
   rem(7, -2) runs first. */
int printf(const char *, ...);

__attribute__((noinline)) int rem(int a, int b) { return a % b; }

int main(void) {
  printf("%d\n", rem(7, -2));
  printf("%d\n", rem(-2147483647 - 1, -1));
  return 0;
}
