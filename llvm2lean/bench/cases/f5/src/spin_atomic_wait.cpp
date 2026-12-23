// F5 spin_atomic_wait (probe, shared with F8): main creates a worker that stores a payload and
// then sets a flag with a release store; main spins on an acquire load of the flag. LangRef and
// [intro.progress] count atomic accesses as progress, so the spin owes nothing. Mutant
// spin_atomic_wait_plain (-DPLAIN): the flag is read with a plain load (a data race; the
// spin may then be silent).
extern "C" {
typedef unsigned long pthread_t;
int pthread_create(pthread_t *, const void *, void *(*)(void *), void *);
int pthread_join(pthread_t, void **);
}
int flag;
int data;
extern "C" void *setter(void *) {
  data = 42;
  __atomic_store_n(&flag, 1, __ATOMIC_RELEASE);
  return nullptr;
}
int main() {
  pthread_t t;
  pthread_create(&t, nullptr, setter, nullptr);
#ifdef PLAIN
  while (!flag) {
  }
#else
  while (!__atomic_load_n(&flag, __ATOMIC_ACQUIRE)) {
  }
#endif
  int r = data;
  pthread_join(t, nullptr);
  return r;
}
