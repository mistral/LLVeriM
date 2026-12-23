/* x86-64 struct ABI: small structs in registers, a mixed SSE/INTEGER struct, a large struct
   returned via sret and passed byval (kept as calls at -O2 by noinline). */
#include "rt.h"
struct Small { int a, b; };
struct Mixed { double d; int i; };
struct Big { long long v[5]; };
static struct Small mk_small(int x) { struct Small s = { x, -x }; return s; }
static struct Mixed mk_mixed(int x) { struct Mixed m = { x * 0.5, x * 3 }; return m; }
__attribute__((noinline)) static struct Big mk_big(int x) { struct Big b; for (int i = 0; i < 5; ++i) b.v[i] = (long long)x << (8 * i); return b; }
__attribute__((noinline)) static long long sum_big(struct Big b) { long long s = 0; for (int i = 0; i < 5; ++i) s += b.v[i]; return s; }
__attribute__((noinline)) static int sum_small(struct Small s) { return s.a * 10 + s.b; }
int main(void) {
  struct Small s = mk_small(7); struct Mixed m = mk_mixed(9); struct Big b = mk_big(3);
  b.v[4] = 1;
  printf("%d %d %d %lld %lld\n", sum_small(s), (int)m.d, m.i, b.v[1], sum_big(b));
  return (int)(sum_big(b) & 0x7f);
}
