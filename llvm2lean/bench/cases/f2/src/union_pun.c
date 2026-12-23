/* Ported from corpus/stage2/src/union_pun.c (F2 union_pun).  Type punning through unions (defined in C): float/int bytes, -0.0. */
int printf(const char *, ...); /* rt.h inlined (campaign sources take no header) */
union U { float f; unsigned u; unsigned char b[4]; };
int main(void) {
  union U x; x.f = 1.0f;
  printf("%x %u %u\n", x.u, x.b[0], x.b[3]);
  x.u = 0x40490fdbu;
  printf("%f\n", (double)x.f);
  union { double d; unsigned long long q; } y; y.d = -0.0;
  printf("%llx\n", y.q);
  return (x.b[3] + (int)(y.q >> 60)) & 0x7f;
}
