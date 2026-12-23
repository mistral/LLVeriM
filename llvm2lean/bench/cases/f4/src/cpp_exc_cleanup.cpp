// F4 cpp_exc_cleanup: cleanup landing pads (destructors run while unwinding through two noinline
// frames), a catch by reference and a catch-all.
extern "C" int printf(const char *, ...);
static int log_ = 0;
struct Guard { int id; explicit Guard(int i) : id(i) {} ~Guard() { log_ = log_ * 10 + id; } };
struct Err { int code; };
__attribute__((noinline)) int inner(int x) { Guard g(1); if (x > 2) throw Err{x}; return x; }
__attribute__((noinline)) int middle(int x) { Guard g(2); return inner(x) + 1; }
int main() {
  int r = 0;
  try { r += middle(1); } catch (const Err &e) { r += 100; }       // r = 2, log_ = 12
  try { r += middle(5); } catch (const Err &e) { r += e.code * 10; } // r = 52, log_ = 1212
  try { throw Err{3}; } catch (...) { r += 1; }                       // r = 53
  printf("%d %d\n", r, log_);
  return r;
}
