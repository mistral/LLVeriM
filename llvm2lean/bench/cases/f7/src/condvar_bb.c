/* Bounded buffer of CAP slots, used as a stack, guarded by a mutex with condition variables for
   "not full" and "not empty"; two producers push 1..3 and 11..13, two consumers pop three items
   each. Every wait re-checks its condition in a loop (spurious wake-ups, several woken waiters).
   With IF_WAIT (condvar_bb_if.c) the consumers check once: a consumer woken without an item pops
   buf[-1]. */
#include "threads.h"
#define CAP 2
#define N 3
#ifdef IF_WAIT
#define WAIT_WHILE if
#else
#define WAIT_WHILE while
#endif
static pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t notfull = PTHREAD_COND_INITIALIZER;
static pthread_cond_t notempty = PTHREAD_COND_INITIALIZER;
static int buf[CAP];
static int count;
static int sums[2];
static void *producer(void *p) {
  int base = (int)(long)p;
  for (int i = 1; i <= N; i++) {
    pthread_mutex_lock(&m);
    while (count == CAP) pthread_cond_wait(&notfull, &m);
    buf[count] = base + i;
    count = count + 1;
    pthread_cond_signal(&notempty);
    pthread_mutex_unlock(&m);
  }
  return 0;
}
static void *consumer(void *p) {
  int id = (int)(long)p;
  int s = 0;
  for (int i = 0; i < N; i++) {
    pthread_mutex_lock(&m);
    WAIT_WHILE (count == 0) pthread_cond_wait(&notempty, &m);
    count = count - 1;
    s += buf[count];
    pthread_cond_signal(&notfull);
    pthread_mutex_unlock(&m);
  }
  sums[id] = s;
  return 0;
}
int main(void) {
  pthread_t pr[2], co[2];
  create_thread(&co[0], consumer, (void *)0L);
  create_thread(&co[1], consumer, (void *)1L);
  create_thread(&pr[0], producer, (void *)0L);
  create_thread(&pr[1], producer, (void *)10L);
  for (int k = 0; k < 2; k++) {
    pthread_join(pr[k], 0);
    pthread_join(co[k], 0);
  }
  int total = sums[0] + sums[1];
  CHECK(total == 42);
  printf("%d\n", total);
  return total;
}
