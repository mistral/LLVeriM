// F4 cpp_static_local: ported verbatim from LLVM2Lean/Tests/IR/Concurrency/threads/src/static_init.cpp
// (threads.h copied beside it from LLVM2Lean/Tests/IR/Concurrency/threads/threads.h).
// Race-free: a function-local static with a dynamic initialiser, reached from two threads and
// main at once; C++ initialises it exactly once (thread-safe statics: __cxa_guard_*).
#include "../threads.h"
static int inits;
static int compute(int x) {
  inits = inits + 1;
  return x * 7;
}
static int get(int x) {
  static int v = compute(x);
  return v;
}
static int seen[3];
static void *worker(void *p) {
  int i = *(int *)p;
  seen[i] = get(i + 1);
  return 0;
}
int main() {
  pthread_t a, b;
  int ia = 1, ib = 2;
  create_thread(&a, worker, &ia);
  create_thread(&b, worker, &ib);
  seen[0] = get(1);
  pthread_join(a, 0);
  pthread_join(b, 0);
  int same = seen[0] == seen[1] && seen[1] == seen[2];
  printf("%d %d\n", inits, same);
  return inits == 1 && same ? 0 : 1;
}
