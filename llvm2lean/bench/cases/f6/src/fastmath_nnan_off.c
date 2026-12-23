/* VARIANT fastmath_nnan_off of fastmath_nnan.c: the same program under other flags (card fastmath_nnan_off). Run.py writes one IR per source and level, so each flag set needs its own source file. */
/* F6 `fastmath_nnan`: a NaN meets `nnan` arithmetic and comparison inside one function compiled
   under -ffinite-math-only (card fastmath_nnan) or without it (card fastmath_nnan_off). No function
   takes or returns a double, so no call carries fast-math flags or nofpclass (fastmath_nofpclass
   has the call). The NaN's bits come from argc through memcpy, so neither the front end nor the
   optimiser sees a NaN: loads and memcpy carry no fast-math flag. */
int printf(const char *, ...);

int main(int argc, char **argv) {
  unsigned long long bits = 0x7ff8000000000000ULL + (unsigned long long)(argc - 1); /* quiet NaN */
  double x;
  __builtin_memcpy(&x, &bits, sizeof x);
  double y = x * 2.0;
  printf("%d\n", y > 0.0);
  return 0;
}
