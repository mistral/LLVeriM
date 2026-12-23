/* pthread_exit from a nested call ends the thread with its value. */
#include "../threads.h"
int value = 7;
static void inner(void) { pthread_exit(&value); }
static void *work(void *p) {
  (void)p;
  inner();
  return 0;
}
int main(void) {
  pthread_t t;
  void *r;
  pthread_create(&t, 0, work, 0);
  pthread_join(t, &r);
  printf("%d\n", *(int *)r);
  return *(int *)r;
}
