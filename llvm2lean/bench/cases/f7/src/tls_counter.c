/* A _Thread_local counter: each thread bumps its own copy; main's copy is untouched by them. */
#include "threads.h"
static _Thread_local int tls;
static int out[2];
static void bump(int k) {
  for (int j = 0; j < k; j++) tls = tls + 1;
}
static void *worker(void *p) {
  int i = (int)(long)p;
  bump(i + 2);
  out[i] = tls;
  return 0;
}
int main(void) {
  pthread_t a, b;
  bump(1);
  create_thread(&a, worker, (void *)0L);
  create_thread(&b, worker, (void *)1L);
  pthread_join(a, 0);
  pthread_join(b, 0);
  CHECK(out[0] == 2 && out[1] == 3 && tls == 1);
  return out[0] * 100 + out[1] * 10 + tls;
}
