/* F8 `ticket_lock`: fetch_add a ticket (relaxed), spin until `serving` (acquire) equals it;
   unlock by a release store of serving + 1. Two workers, two critical sections each, a plain
   counter. main returns count (4). */
#include "f8.h"
int next_ticket, serving;
int count;
static void lockit(void) {
  int my = __atomic_fetch_add(&next_ticket, 1, RLX);
  while (__atomic_load_n(&serving, ACQ) != my) {
  }
}
static void unlockit(void) {
  int s = __atomic_load_n(&serving, RLX);
  __atomic_store_n(&serving, s + 1, REL);
}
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
