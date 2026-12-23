/* F9 rare_race: the child writes the plain x only if it reads the gate closed, that is only if it
   runs PAD atomic increments and its gate load before main's very next step after the create; main
   then reads x before the join. The race (child's store, main's load) exists only on those
   schedules. PAD (default 2; 1-4 or 10) sets how rare they are. */
#include "threads.h"
#ifndef PAD
#define PAD 2
#endif
int x;
int gate;
int ticks;
static void *t(void *p) {
  (void)p;
#if PAD >= 1
  __atomic_fetch_add(&ticks, 1, __ATOMIC_RELAXED);
#endif
#if PAD >= 2
  __atomic_fetch_add(&ticks, 1, __ATOMIC_RELAXED);
#endif
#if PAD >= 3
  __atomic_fetch_add(&ticks, 1, __ATOMIC_RELAXED);
#endif
#if PAD >= 4
  __atomic_fetch_add(&ticks, 1, __ATOMIC_RELAXED);
#endif
#if PAD >= 10
  __atomic_fetch_add(&ticks, 1, __ATOMIC_RELAXED);
  __atomic_fetch_add(&ticks, 1, __ATOMIC_RELAXED);
  __atomic_fetch_add(&ticks, 1, __ATOMIC_RELAXED);
  __atomic_fetch_add(&ticks, 1, __ATOMIC_RELAXED);
  __atomic_fetch_add(&ticks, 1, __ATOMIC_RELAXED);
  __atomic_fetch_add(&ticks, 1, __ATOMIC_RELAXED);
#endif
  if (__atomic_load_n(&gate, __ATOMIC_SEQ_CST) == 0)
    x = 1;
  return 0;
}
int main(void) {
  pthread_t th;
  create_thread(&th, t, 0);
  __atomic_store_n(&gate, 1, __ATOMIC_SEQ_CST);
  int v = x;
  pthread_join(th, 0);
  printf("%d\n", v);
  return 0;
}
