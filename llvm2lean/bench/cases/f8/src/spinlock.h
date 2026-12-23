/* F8 `spinlock_tas`: test-and-test-and-set lock, two workers, two critical sections each, a
   plain counter. The including file defines ORD_XCHG, ORD_UNLOCK. main returns count (4). */
#include "f8.h"
int lk;
int count;
static void lockit(void) {
  while (__atomic_exchange_n(&lk, 1, ORD_XCHG)) {
    while (__atomic_load_n(&lk, RLX)) {
    }
  }
}
static void unlockit(void) { __atomic_store_n(&lk, 0, ORD_UNLOCK); }
void *worker(void *a) {
  (void)a;
  for (int i = 0; i < 2; i++) {
    lockit();
    count++;
    unlockit();
  }
  return 0;
}
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, worker, 0);
  pthread_create(&b, 0, worker, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  CHECK(count == 4);
  return count;
}
