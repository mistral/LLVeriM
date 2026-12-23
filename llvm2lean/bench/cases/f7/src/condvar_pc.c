/* Race-free: a producer hands the numbers 1..N to the consumer (main) through a one-slot buffer
   guarded by a mutex, with a condition variable for "full" and one for "empty". */
#include "threads.h" /* port of LLVM2Lean/Tests/IR/Concurrency/threads/src/condvar_pc.c */
#define N 30
static pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t notfull = PTHREAD_COND_INITIALIZER;
static pthread_cond_t notempty;
static int full, slot;
static void *producer(void *p) {
  (void)p;
  for (int i = 1; i <= N; i++) {
    pthread_mutex_lock(&m);
    while (full) pthread_cond_wait(&notfull, &m);
    slot = i;
    full = 1;
    pthread_cond_signal(&notempty);
    pthread_mutex_unlock(&m);
  }
  return 0;
}
int main(void) {
  pthread_t t;
  long sum = 0, prod = 1;
  pthread_cond_init(&notempty, 0);
  create_thread(&t, producer, 0);
  for (int i = 1; i <= N; i++) {
    pthread_mutex_lock(&m);
    while (!full) pthread_cond_wait(&notempty, &m);
    sum += slot;
    prod = (prod * slot) % 1000003;
    full = 0;
    pthread_cond_broadcast(&notfull);
    pthread_mutex_unlock(&m);
  }
  pthread_join(t, 0);
  pthread_cond_destroy(&notempty);
  printf("%ld %ld\n", sum, prod);
  return (int)(sum % 256);
}
