/* F9 flag_poll: a plain int used as a signal. The writer stores a plain payload then sets a plain
   flag; the reader spins on the plain flag, then copies the payload into `seen`; main joins both
   and prints `seen`. The writer is created first so that mode det (first-created ready thread)
   ends. Twin of pilot/mp, whose flag is atomic. */
#include "threads.h"
int data;
int flag;
int seen;
static void *writer(void *p) {
  (void)p;
  data = 42;
  flag = 1;
  return 0;
}
static void *reader(void *p) {
  (void)p;
  while (!flag) {
  }
  seen = data;
  return 0;
}
int main(void) {
  pthread_t w, r;
  create_thread(&w, writer, 0);
  create_thread(&r, reader, 0);
  pthread_join(w, 0);
  pthread_join(r, 0);
  printf("%d\n", seen);
  return 0;
}
