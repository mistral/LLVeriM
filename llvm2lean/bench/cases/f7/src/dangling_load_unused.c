/* Probe: a worker returns a pointer to its own local; main loads through it after the join and
   never uses the value (dangling_retval without the use). */
#include "threads.h"
static void *worker(void *p) {
  int local = (int)(long)p * 2;
  int *q = &local;
  return q;
}
int main(void) {
  pthread_t t;
  void *r;
  create_thread(&t, worker, (void *)21L);
  pthread_join(t, &r);
  int v = *(int *)r;
  (void)v;
  return 0;
}
