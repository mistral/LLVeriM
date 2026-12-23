// F4 cpp_static_local_throw: a function-local static whose first initialisation throws; the
// guard is released by __cxa_guard_abort and the next call initialises it again.
extern "C" int printf(const char *, ...);
struct Err { int code; };
static int attempts = 0;
__attribute__((noinline)) int compute(int x) {
  attempts = attempts + 1;
  if (attempts == 1) throw Err{x};
  return x * 7;
}
__attribute__((noinline)) int get(int x) {
  static int v = compute(x);
  return v;
}
int main() {
  int r = 0;
  try { r = get(1); } catch (const Err &e) { r = 100 + e.code; } // throws: r = 101
  int s = get(2);                                              // retried: 14
  int t = get(3);                                              // initialised: 14
  printf("%d %d %d %d\n", r, s, t, attempts);
  return s + t + attempts; // 30
}
