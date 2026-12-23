/* Positive: setjmp and longjmp inside a second thread, on that thread's own buffer; main joins it and
   prints what the landing stored. */
#include <pthread.h>
#include <setjmp.h>
#include <stdio.h>
__attribute__((noinline)) static void jump(jmp_buf *b) { longjmp(*b, 1); }
static void *worker(void *arg) {
  int *out = arg;
  jmp_buf b;
  if (setjmp(b)) { *out = 1; return NULL; }
  jump(&b);
  return NULL;
}
int main(void) {
  pthread_t t;
  int landed = 0;
  if (pthread_create(&t, NULL, worker, &landed) != 0) return 2;
  pthread_join(t, NULL);
  printf("landed=%d\n", landed);
  return 0;
}
