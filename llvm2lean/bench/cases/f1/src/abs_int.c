/* F1 abs_int: the negation of INT_MIN in an absolute value, printed with printf.
   Self-contained (no header). show_abs is external and noinline, so -O2 keeps its argument
   unknown; it becomes llvm.abs(x, true) at -O2. Called with -5, then INT_MIN. */
int printf(const char *, ...);

__attribute__((noinline)) void show_abs(int x) {
  int a = x < 0 ? -x : x; /* -INT_MIN overflows: C UB; IR `sub nsw` poison */
  printf("%d\n", a);      /* poison reaches printf's noundef argument */
}

int main(void) {
  show_abs(-5);
  show_abs(-2147483647 - 1);
  return 0;
}
