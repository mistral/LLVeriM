/* F8 `sb`: store buffering. t0: x = 1; [fence]; r0 = y.  t1: y = 1; [fence]; r1 = x.
   main returns r0 + 2*r1. The including file defines ORD_ST, ORD_LD, FENCE() and RC11_OK. */
#include "f8.h"
int x, y; /* accessed only atomically */
int r0, r1; /* written by one thread each, read by main after the joins */
void *t0(void *a) {
  (void)a;
  __atomic_store_n(&x, 1, ORD_ST);
  FENCE();
  r0 = __atomic_load_n(&y, ORD_LD);
  return 0;
}
void *t1(void *a) {
  (void)a;
  __atomic_store_n(&y, 1, ORD_ST);
  FENCE();
  r1 = __atomic_load_n(&x, ORD_LD);
  return 0;
}
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, t0, 0);
  pthread_create(&b, 0, t1, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  CHECK(RC11_OK);
  return r0 + 2 * r1;
}
