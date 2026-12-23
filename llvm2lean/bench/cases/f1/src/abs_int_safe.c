/* F1 abs_int_safe (mutant of abs_int): the magnitude computed in unsigned arithmetic, so
   INT_MIN gives 2147483648 with no overflow. Expected at -O2: llvm.abs(x, false) or the
   equivalent, defined for INT_MIN. */
int printf(const char *, ...);

__attribute__((noinline)) void show_abs(int x) {
  unsigned a = x < 0 ? 0u - (unsigned)x : (unsigned)x;
  printf("%u\n", a);
}

int main(void) {
  show_abs(-5);
  show_abs(-2147483647 - 1);
  return 0;
}
