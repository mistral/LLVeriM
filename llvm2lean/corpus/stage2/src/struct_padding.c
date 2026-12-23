/* Struct layout with padding, a packed struct, struct copy through memcpy, array of structs. */
#include "rt.h"
struct S { char c; int i; char d; double x; short s; };
struct P { char a; long long b; } __attribute__((packed));
int main(void) {
  struct S s = { 'a', 42, 'b', 1.5, -3 };
  struct S t;
  __builtin_memcpy(&t, &s, sizeof s);
  struct P p = { 1, 0x0102030405060708LL };
  printf("%u %u %u %u %u\n", (unsigned)sizeof(struct S), (unsigned)__builtin_offsetof(struct S, i),
         (unsigned)__builtin_offsetof(struct S, x), (unsigned)__builtin_offsetof(struct S, s), (unsigned)sizeof(struct P));
  printf("%d %d %lld\n", t.i + t.c + t.d, t.s, p.b);
  struct S arr[3] = { s, t, s }; arr[1].i = 7;
  int sum = 0; for (int k = 0; k < 3; ++k) sum += arr[k].i + (int)arr[k].x;
  return sum & 0x7f;
}
