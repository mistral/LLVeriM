/* Structs with padding, nested structs, arrays of structs, pass and return by value. */
#include <stdio.h>
#include <string.h>
struct P { char c; int i; short s; long l; };
struct Q { struct P p; double d[3]; char tag[5]; };
struct Small { int a, b; };
struct Big { long a[6]; };
struct Small mk_small(int a, int b) { struct Small s = { a, b }; return s; }
struct Big mk_big(long x) { struct Big b; for (int i = 0; i < 6; i++) b.a[i] = x + i; return b; }
long sum_big(struct Big b) { long s = 0; for (int i = 0; i < 6; i++) s += b.a[i]; return s; }
int pad(struct P *p) { return (int)sizeof(*p) + p->c + p->s; }
double qsum(const struct Q *q) { return q->d[0] + q->d[1] + q->d[2] + q->p.l; }
int main(void) {
  struct Q q; memset(&q, 0, sizeof q); q.p.c = 'x'; q.p.l = 7; q.d[1] = 2.5; strcpy(q.tag, "abcd");
  struct Small s = mk_small(3, 4);
  printf("%d %f %d %ld %s\n", pad(&q.p), qsum(&q), s.a + s.b, sum_big(mk_big(10)), q.tag);
  return 0;
}
