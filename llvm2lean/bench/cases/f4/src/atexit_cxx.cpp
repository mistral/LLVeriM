// F4 atexit_cxx: function-local statics with non-trivial constructors and destructors. Each is
// initialised once under its guard (__cxa_guard_acquire/release), registers its destructor with
// __cxa_atexit, and the destructors run in reverse order of construction after main returns.
extern "C" int printf(const char *, ...);
struct Noisy {
  int id;
  explicit Noisy(int i) : id(i) { printf("ctor %d\n", id); }
  ~Noisy() { printf("dtor %d\n", id); }
};
__attribute__((noinline)) int first() { static Noisy a(1); return a.id; }
__attribute__((noinline)) int second() { static Noisy b(2); return b.id; }

int main() {
  int s = second();
  s += first();
  s += second();
  printf("main %d\n", s);
  return s; // 2 + 1 + 2 = 5
}
