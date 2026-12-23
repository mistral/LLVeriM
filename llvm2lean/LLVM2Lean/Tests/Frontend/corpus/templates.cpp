// Templates and inline functions with linkonce_odr/comdat linkage, static locals with guards,
// constexpr tables, and std::unique_ptr.
#include <cstdio>
#include <memory>
template <typename T, int N> struct Ring { T buf[N]; int head = 0; void push(T v) { buf[head++ % N] = v; } T sum() const { T s{}; for (int i = 0; i < N; i++) s += buf[i]; return s; } };
inline int &instance_count() { static int c = 0; return ++c, c; }
struct Lazy { int v; Lazy() : v(instance_count()) {} };
Lazy &singleton() { static Lazy l; return l; }
constexpr int table[] = { 1, 1, 2, 3, 5, 8, 13 };
int main() {
  Ring<long, 4> r{}; for (int i = 0; i < 10; i++) r.push(i);
  auto p = std::make_unique<Ring<double, 2>>(); p->push(1.5); p->push(2.5);
  std::printf("%ld %f %d %d\n", r.sum(), p->sum(), singleton().v, table[6]);
  return 0;
}
