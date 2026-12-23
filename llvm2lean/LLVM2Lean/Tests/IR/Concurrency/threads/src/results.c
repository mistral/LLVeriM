/* Race-free: each thread writes its own result; main joins them all and prints. */
#include "../threads.h"
#define N 4
long results[N];
int ids[N];
static void *work(void *p) {
  int i = *(int *)p;
  long s = 0;
  for (int k = i * 50; k < (i + 1) * 50; k++) s += (long)k * k;
  results[i] = s;
  return 0;
}
int main(void) {
  pthread_t ts[N];
  for (int i = 0; i < N; i++) {
    ids[i] = i;
    pthread_create(&ts[i], 0, work, &ids[i]);
  }
  long total = 0;
  for (int i = 0; i < N; i++) {
    pthread_join(ts[i], 0);
    printf("thread %d: %ld\n", i, results[i]);
    total += results[i];
  }
  printf("total %ld\n", total);
  return (int)(total % 256);
}
