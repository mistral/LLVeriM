/* F8 `seqlock` (Boehm 2012): the writer bumps seq to odd (relaxed), release fence, writes the two
   data words, release-stores seq even; the reader retries until it reads the same even seq
   before (acquire) and after (acquire fence, relaxed load) its data reads. The including file
   defines ST_D(p, v), LD_D(p). main returns ra + 2*rb: 0 or 3. */
#include "f8.h"
int seq;
int d0, d1;
int ra, rb;
void *writer(void *a) {
  (void)a;
  int s = __atomic_load_n(&seq, RLX);
  __atomic_store_n(&seq, s + 1, RLX);
  __atomic_thread_fence(REL);
  ST_D(&d0, 1);
  ST_D(&d1, 1);
  __atomic_store_n(&seq, s + 2, REL);
  return 0;
}
void *reader(void *a) {
  (void)a;
  int s1, s2, x, y;
  do {
    s1 = __atomic_load_n(&seq, ACQ);
    x = LD_D(&d0);
    y = LD_D(&d1);
    __atomic_thread_fence(ACQ);
    s2 = __atomic_load_n(&seq, RLX);
  } while ((s1 & 1) || s1 != s2);
  ra = x;
  rb = y;
  return 0;
}
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, writer, 0);
  pthread_create(&b, 0, reader, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  CHECK(ra == rb);
  return ra + 2 * rb;
}
