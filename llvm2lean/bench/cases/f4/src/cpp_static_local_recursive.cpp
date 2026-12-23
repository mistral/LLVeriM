// F4 mutant of cpp_static_local_throw: the initialiser re-enters the declaration while the static
// is being initialised (C++ makes this UB).
extern "C" int printf(const char *, ...);
static int attempts = 0;
__attribute__((noinline)) int get(int x);
__attribute__((noinline)) int compute(int x) {
  attempts = attempts + 1;
  if (attempts == 1) return get(x + 1) + 1;
  return x * 7;
}
__attribute__((noinline)) int get(int x) {
  static int v = compute(x);
  return v;
}
int main() {
  int s = get(2);
  printf("%d %d\n", s, attempts);
  return s;
}
