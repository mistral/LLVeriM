// F4 cpp_byvalue: ported from corpus/stage2/src/cxx_sret.cpp (sret, copy and move constructors,
// NRVO), extended with a copy counter in the copy constructor and a trivially copyable 24-byte
// struct passed (byval) and returned (sret) by value through a noinline function.
extern "C" int printf(const char *, ...);
static int copies = 0;
struct Buf {
  int n; int *p;
  explicit Buf(int n) : n(n), p(new int[n]) { for (int i = 0; i < n; ++i) p[i] = i * i; }
  Buf(const Buf &o) : n(o.n), p(new int[o.n]) { ++copies; for (int i = 0; i < n; ++i) p[i] = o.p[i]; }
  Buf(Buf &&o) noexcept : n(o.n), p(o.p) { o.p = nullptr; o.n = 0; }
  ~Buf() { delete[] p; }
  int sum() const { int s = 0; for (int i = 0; i < n; ++i) s += p[i]; return s; }
};
struct Pod { long a, b, c; };
__attribute__((noinline)) Pod rotate(Pod p) { Pod q = {p.b, p.c, p.a}; return q; }
static Buf make(int n) { Buf b(n); b.p[0] = 100; return b; }
static Buf twice(Buf b) { for (int i = 0; i < b.n; ++i) b.p[i] *= 2; return b; }
int main() {
  Buf a = make(6); Buf c = twice(a); Buf m = static_cast<Buf &&>(c);
  Pod p = rotate(Pod{1, 2, 3});
  printf("%d %d %d %d %d %ld\n", a.sum(), m.sum(), c.n, m.n, copies, p.a * 100 + p.b * 10 + p.c);
  return (a.sum() & 0x7f) + copies;
}
