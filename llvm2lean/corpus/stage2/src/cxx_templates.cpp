// Templates, operator overloading, lambdas, a small fixed-capacity vector.
#include "rt.h"
template <typename T, int N> struct Vec {
  T data[N]; int size = 0;
  void push(T v) { if (size < N) data[size++] = v; }
  template <typename F> T fold(T init, F f) const { for (int i = 0; i < size; ++i) init = f(init, data[i]); return init; }
};
struct P { int x, y; P operator+(const P &o) const { return { x + o.x, y + o.y }; } };
template <typename T> T maxv(T a, T b) { return a < b ? b : a; }
int main() {
  Vec<int, 8> v; for (int i = 1; i <= 10; ++i) v.push(i * 7 % 11);
  int sum = v.fold(0, [](int a, int b) { return a + b; });
  int mx = v.fold(0, [](int a, int b) { return maxv(a, b); });
  Vec<P, 4> ps; ps.push({1, 2}); ps.push({3, 4}); ps.push({5, 6});
  P t = ps.fold(P{0, 0}, [](P a, P b) { return a + b; });
  int k = 3; auto addk = [&k](int x) { return x + k; }; k = 10;
  printf("%d %d %d %d %d\n", sum, mx, t.x, t.y, addk(5));
  return sum;
}
