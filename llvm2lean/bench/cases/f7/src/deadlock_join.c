/* A deadlock on every schedule: main holds the mutex and joins a thread that takes it. Natively
   the program hangs; ours reports a deadlock (a stop with the main thread blocked). */
#include "threads.h" /* port of LLVM2Lean/Tests/IR/Concurrency/threads/src/deadlock_join.c */
static pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
static void *work(void *p) {
  (void)p;
  pthread_mutex_lock(&m);
  pthread_mutex_unlock(&m);
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_mutex_lock(&m);
  create_thread(&t, work, 0);
  pthread_join(t, 0);
  pthread_mutex_unlock(&m);
  return 0;
}
