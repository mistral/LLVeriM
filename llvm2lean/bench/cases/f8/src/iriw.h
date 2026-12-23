/* F8 `iriw`: t0: x = 1.  t1: y = 1.  t2: r0 = x; r1 = y.  t3: r2 = y; r3 = x.
   main returns r0 + 2*r1 + 4*r2 + 8*r3; the weak outcome (1,0,1,0) is 5. The including file
   defines ORD_ST, ORD_LD and RC11_OK. */
#include "f8.h"
int x, y;
int r0, r1, r2, r3;
void *w0(void *a) { (void)a; __atomic_store_n(&x, 1, ORD_ST); return 0; }
void *w1(void *a) { (void)a; __atomic_store_n(&y, 1, ORD_ST); return 0; }
void *rd0(void *a) {
  (void)a;
  r0 = __atomic_load_n(&x, ORD_LD);
  r1 = __atomic_load_n(&y, ORD_LD);
  return 0;
}
void *rd1(void *a) {
  (void)a;
  r2 = __atomic_load_n(&y, ORD_LD);
  r3 = __atomic_load_n(&x, ORD_LD);
  return 0;
}
int main(void) {
  pthread_t a, b, c, d;
  pthread_create(&a, 0, w0, 0);
  pthread_create(&b, 0, w1, 0);
  pthread_create(&c, 0, rd0, 0);
  pthread_create(&d, 0, rd1, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  pthread_join(c, 0);
  pthread_join(d, 0);
  CHECK(RC11_OK);
  return r0 + 2 * r1 + 4 * r2 + 8 * r3;
}
