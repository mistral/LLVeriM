/* F6 `fastmath_nofpclass`: a NaN passed to a function compiled under -ffinite-math-only, whose
   parameter is then `noundef nofpclass(nan inf)`. The NaN's bits come from argc through memcpy, so neither the
   front end nor the optimiser sees a NaN: loads and memcpy carry no fast-math flag. */
int printf(const char *, ...);

__attribute__((noinline)) double scale(double x) { return x * 2.0; }

int main(int argc, char **argv) {
  unsigned long long bits = 0x7ff8000000000000ULL + (unsigned long long)(argc - 1); /* quiet NaN */
  double x;
  __builtin_memcpy(&x, &bits, sizeof x);
  double y = scale(x);
  printf("%d\n", y > 0.0);
  return 0;
}
