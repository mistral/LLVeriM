/* F1 sdiv_min_guarded (mutant of sdiv_min): b == -1 is handled by an unsigned negation, so
   INT_MIN / -1 never reaches sdiv. The conversion of 2147483648u back to int is
   implementation-defined in C (C17 6.3.1.3p3), a plain trunc-free i32 in IR: INT_MIN. */
int printf(const char *, ...);

__attribute__((noinline)) int quot(int a, int b) {
  if (b == -1) return (int)(0u - (unsigned)a);
  return a / b;
}

int main(void) {
  printf("%d\n", quot(7, -2));
  printf("%d\n", quot(-2147483647 - 1, -1));
  return 0;
}
