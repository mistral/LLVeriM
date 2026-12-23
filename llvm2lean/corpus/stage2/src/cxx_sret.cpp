// Return of non-trivially-copyable objects (sret), copy and move constructors, NRVO.
#include "rt.h"
struct Buf {
  int n; int *p;
  explicit Buf(int n) : n(n), p(new int[n]) { for (int i = 0; i < n; ++i) p[i] = i * i; }
  Buf(const Buf &o) : n(o.n), p(new int[o.n]) { for (int i = 0; i < n; ++i) p[i] = o.p[i]; }
  Buf(Buf &&o) noexcept : n(o.n), p(o.p) { o.p = nullptr; o.n = 0; }
  ~Buf() { delete[] p; }
  int sum() const { int s = 0; for (int i = 0; i < n; ++i) s += p[i]; return s; }
};
static Buf make(int n) { Buf b(n); b.p[0] = 100; return b; }
static Buf twice(Buf b) { for (int i = 0; i < b.n; ++i) b.p[i] *= 2; return b; }
int main() {
  Buf a = make(6); Buf c = twice(a); Buf m = static_cast<Buf &&>(c);
  printf("%d %d %d %d\n", a.sum(), m.sum(), c.n, m.n);
  return a.sum() & 0x7f;
}
