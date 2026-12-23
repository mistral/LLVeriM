/* Litmus MP (message passing) with a release store and an acquire load of the flag, and relaxed
   atomic accesses of the data, so that nothing races. If the reader sees flag = 1 it sees data = 1:
   r0=1 r1=0 is forbidden, the three other results are allowed. */
#include "../threads.h"
int data, flag, r0, r1;
static void *writer(void *p) {
  (void)p;
  __atomic_store_n(&data, 1, __ATOMIC_RELAXED);
  __atomic_store_n(&flag, 1, __ATOMIC_RELEASE);
  return 0;
}
int main(void) {
  pthread_t t;
  create_thread(&t, writer, 0);
  r0 = __atomic_load_n(&flag, __ATOMIC_ACQUIRE);
  r1 = __atomic_load_n(&data, __ATOMIC_RELAXED);
  pthread_join(t, 0);
  printf("r0=%d r1=%d\n", r0, r1);
  return 0;
}
