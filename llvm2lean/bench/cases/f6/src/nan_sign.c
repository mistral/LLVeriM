/* F6 `nan_sign`: the sign and payload of a NaN result are nondeterministic (LangRef "Behavior of
   Floating-Point NaN values"), and main's exit code reveals both. 0/0 has no NaN input: quiet,
   preferred payload, either sign. p + 1.0 with p a quiet NaN of payload 0x1234: either sign, and
   payload 0 (preferred) or 0x1234 (propagated); x86 adds no extra payload. fneg flips only the
   sign bit. Inputs from argc and noinline functions, so nothing folds. */
int printf(const char *, ...);

__attribute__((noinline)) double make_nan(double z) { return z / z; }
__attribute__((noinline)) double add_one(double x) { return x + 1.0; }
__attribute__((noinline)) unsigned long long bits_of(double x) {
  unsigned long long b;
  __builtin_memcpy(&b, &x, sizeof b);
  return b;
}

int main(int argc, char **argv) {
  double n = make_nan((double)(argc - 1));
  int s = (int)(bits_of(n) >> 63);
  int t = (int)(bits_of(-n) >> 63);
  unsigned long long pb = 0x7ff8000000001234ULL + (unsigned long long)(argc - 1);
  double p;
  __builtin_memcpy(&p, &pb, sizeof p);
  unsigned long long q = bits_of(add_one(p)) & 0x000fffffffffffffULL; /* quiet bit and payload */
  int kept = q == 0x0008000000001234ULL;
  int preferred = q == 0x0008000000000000ULL;
  printf("%d %d\n", s ^ t, kept + preferred); /* always 1 1 */
  return s * 2 + kept;                        /* 0, 1, 2 or 3 */
}
