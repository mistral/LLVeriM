// Lambdas: captures by value/reference, generic lambdas, std::function-free higher-order
// templates, recursion through a fixed-point helper.
#include <cstdio>
template <class F> int apply_n(F f, int n, int x) { for (int i = 0; i < n; i++) x = f(x); return x; }
template <class F> auto compose(F f) { return [f](int x) { return f(f(x)); }; }
int main() {
  int base = 3, hits = 0;
  auto add = [base](int x) { return x + base; };
  auto count = [&hits](int x) { hits++; return x * 2; };
  auto gen = [](auto a, auto b) { return a < b ? b : a; };
  auto twice = compose(add);
  auto fact = [](auto self, int n) -> int { return n <= 1 ? 1 : n * self(self, n - 1); };
  std::printf("%d %d %d %d %f %d\n", apply_n(add, 4, 1), apply_n(count, 5, 1), hits, twice(10), gen(2.5, 1.0), fact(fact, 6));
  return 0;
}
