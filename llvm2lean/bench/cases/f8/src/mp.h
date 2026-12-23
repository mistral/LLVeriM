/* F8 `mp` (litmus form, no spin): t0: data = 1; flag = 1 (ORD_ST).  t1: r0 = flag (ORD_LD);
   r1 = data. main returns r0 + 2*r1. The including file defines ORD_ST, ORD_LD, ST_DATA(v),
   LD_DATA() and RC11_OK. */
#include "f8.h"
int data, flag;
int r0, r1;
void *t0(void *a) {
  (void)a;
  ST_DATA(1);
  __atomic_store_n(&flag, 1, ORD_ST);
  return 0;
}
void *t1(void *a) {
  (void)a;
  r0 = __atomic_load_n(&flag, ORD_LD);
  r1 = LD_DATA();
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
