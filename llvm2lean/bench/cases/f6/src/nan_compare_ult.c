/* MUTANT of nan_compare.c (ult): F6 `nan_compare`: the ordered and unordered predicates on a NaN, and an insertion sort by `<`
   over an array holding NaNs. The NaN is computed as 0/0 at run time; its sign and payload are
   nondeterministic (LangRef "Behavior of Floating-Point NaN values"), so it is never printed:
   NaN prints as the word NaN, chosen by x != x. */
int printf(const char *, ...);

__attribute__((noinline)) double make_nan(double z) { return z / z; }

__attribute__((noinline)) int preds(double a, double b) {
  int m = 0;
  m |= (a < b) << 0;    /* olt */
  m |= (a <= b) << 1;   /* ole */
  m |= (a == b) << 2;   /* oeq */
  m |= (a != b) << 3;   /* une */
  m |= (a > b) << 4;    /* ogt */
  m |= (a >= b) << 5;   /* oge */
  m |= !(a < b) << 6;   /* uge once negated */
  m |= (a != a) << 7;   /* une a, a: is a NaN */
  return m;
}

__attribute__((noinline)) void isort(double *v, int n) {
  for (int i = 1; i < n; ++i) {
    double x = v[i];
    int j = i - 1;
    while (j >= 0 && !(x >= v[j])) { /* MUTANT ult: true when either is NaN */
      v[j + 1] = v[j];
      --j;
    }
    v[j + 1] = x;
  }
}

int main(void) {
  double nan = make_nan(0.0);
  int p1 = preds(nan, 1.0), p2 = preds(1.0, nan), p3 = preds(nan, nan), p4 = preds(1.0, 2.0);
  printf("%d %d %d %d\n", p1, p2, p3, p4);
  double v[6] = {3.0, 1.0, nan, 2.0, 0.5, nan};
  isort(v, 6);
  for (int i = 0; i < 6; ++i) {
    if (v[i] != v[i]) printf("NaN ");
    else printf("%g ", v[i]);
  }
  printf("end\n"); /* not "\n": -O1 makes that putchar, which llubi lacks; "end\n" becomes puts */
  return (p1 + p2 + p3 + p4) & 0xff; /* 200 + 72 + 200 + 11 = 483 -> 227 */
}
