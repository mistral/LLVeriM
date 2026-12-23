/* F8 `peterson`: two threads, one critical section each, a plain counter inside it.
   The including file defines ORD_ST, ORD_LD and RC11_OK. main returns count (2). */
#include "f8.h"
int flag0, flag1, turn;
int count; /* plain: accessed only in the critical sections and by main after the joins */
void *p0(void *a) {
  (void)a;
  __atomic_store_n(&flag0, 1, ORD_ST);
  __atomic_store_n(&turn, 1, ORD_ST);
  while (__atomic_load_n(&flag1, ORD_LD) && __atomic_load_n(&turn, ORD_LD) == 1) {
  }
  count++;
  __atomic_store_n(&flag0, 0, ORD_ST);
  return 0;
}
void *p1(void *a) {
  (void)a;
  __atomic_store_n(&flag1, 1, ORD_ST);
  __atomic_store_n(&turn, 0, ORD_ST);
  while (__atomic_load_n(&flag0, ORD_LD) && __atomic_load_n(&turn, ORD_LD) == 0) {
  }
  count++;
  __atomic_store_n(&flag1, 0, ORD_ST);
  return 0;
}
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, p0, 0);
  pthread_create(&b, 0, p1, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  CHECK(RC11_OK);
  return count;
}
