// F4 cpp_exc_rethrow: a handler modifies the caught exception and rethrows it with `throw;`;
// the outer handler sees the modified object.
extern "C" int printf(const char *, ...);
struct Err { int code; };
__attribute__((noinline)) void thrower(int x) { throw Err{x}; }
__attribute__((noinline)) int relay(int x) {
  try { thrower(x); } catch (Err &e) { e.code += 1; throw; }
  return 0;
}
int main() {
  try { relay(4); } catch (const Err &e) { printf("%d\n", e.code); return e.code * 2; }
  return 1;
}
