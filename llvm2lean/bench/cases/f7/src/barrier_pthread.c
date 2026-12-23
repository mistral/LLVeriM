/* Two workers write their slot, meet at a barrier, then read the other's slot. */
#include "threads.h"
static pthread_barrier_t bar;
static int slot[2], seen[2];
static void *worker(void *p) {
  int i = (int)(long)p;
  slot[i] = i + 1;
  pthread_barrier_wait(&bar);
  seen[i] = slot[1 - i];
  return 0;
}
int main(void) {
  pthread_t a, b;
  pthread_barrier_init(&bar, 0, 2);
  create_thread(&a, worker, (void *)0L);
  create_thread(&b, worker, (void *)1L);
  pthread_join(a, 0);
  pthread_join(b, 0);
  pthread_barrier_destroy(&bar);
  CHECK(seen[0] == 2 && seen[1] == 1);
  return seen[0] * 10 + seen[1];
}
