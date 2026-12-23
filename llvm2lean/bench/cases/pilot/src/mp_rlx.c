/* MUTANT of mp.c (rlx): both flag accesses relaxed; the payload accesses race. */
#define FLAG_ST __ATOMIC_RELAXED
#define FLAG_LD __ATOMIC_RELAXED
/* Pilot F8 `mp`: message passing. The writer stores a plain payload, then a release store to
   `flag`; the reader spins on an acquire load of `flag`, then reads the payload into `seen`;
   `main` joins both and returns `seen`. Self-contained (no header): the pthread prototypes are
   declared here and the atomics are the GCC/Clang `__atomic` builtins on a plain `int`, as the
   campaign's cached clang has no resource directory. FLAG_ST/FLAG_LD select the variant
   (mp_rlx.c: both relaxed). */
#ifndef FLAG_ST
#define FLAG_ST __ATOMIC_RELEASE
#define FLAG_LD __ATOMIC_ACQUIRE
#endif

typedef unsigned long pthread_t;
int pthread_create(pthread_t *t, const void *attr, void *(*fn)(void *), void *arg);
int pthread_join(pthread_t t, void **ret);

int payload; /* plain */
int flag;    /* accessed only atomically */
int seen;    /* written by the reader, read by main after the join */

void *writer(void *arg) {
  (void)arg;
  payload = 42;
  __atomic_store_n(&flag, 1, FLAG_ST);
  return 0;
}

void *reader(void *arg) {
  (void)arg;
  while (__atomic_load_n(&flag, FLAG_LD) == 0) {
  }
  seen = payload;
  return 0;
}

int main(void) {
  pthread_t w, r;
  pthread_create(&w, 0, writer, 0);
  pthread_create(&r, 0, reader, 0);
  pthread_join(w, 0);
  pthread_join(r, 0);
  return seen; /* 42 */
}
