/* F7's copy of LLVM2Lean/Tests/IR/Concurrency/threads/threads.h (the libc and POSIX-threads subset, at
   glibc's x86-64 prototypes and object sizes, without system headers), extended with the
   functions the F7 hole cards call (pthread_detach, pthread_once, pthread_barrier_*) and CHECK:
   an assert for the model checkers only (they compile with -DNATIVE; llubi lacks
   __assert_fail, so the cards' .ll files never contain it). */
#ifndef THREADS_H
#define THREADS_H
#ifdef NATIVE
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#define CHECK(c) assert(c)
#else
#define CHECK(c) ((void)0)
#ifdef __cplusplus
extern "C" {
#endif
typedef __SIZE_TYPE__ size_t;
typedef unsigned long pthread_t;
typedef union pthread_attr_t pthread_attr_t;
typedef union { char __size[40]; long __align; } pthread_mutex_t;
typedef union { char __size[4]; int __align; } pthread_mutexattr_t;
typedef union { char __size[48]; long long __align; } pthread_cond_t;
typedef union { char __size[4]; int __align; } pthread_condattr_t;
typedef int pthread_once_t;
typedef union { char __size[32]; long __align; } pthread_barrier_t;
typedef union { char __size[4]; int __align; } pthread_barrierattr_t;
#define PTHREAD_MUTEX_INITIALIZER { { 0 } }
#define PTHREAD_COND_INITIALIZER { { 0 } }
#define PTHREAD_ONCE_INIT 0
int printf(const char *, ...);
int puts(const char *);
void *malloc(size_t);
void free(void *);
void exit(int) __attribute__((noreturn));
void abort(void) __attribute__((noreturn));
int pthread_create(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
int pthread_join(pthread_t, void **);
void pthread_exit(void *) __attribute__((noreturn));
pthread_t pthread_self(void);
int pthread_detach(pthread_t);
int pthread_once(pthread_once_t *, void (*)(void));
int pthread_barrier_init(pthread_barrier_t *, const pthread_barrierattr_t *, unsigned);
int pthread_barrier_wait(pthread_barrier_t *);
int pthread_barrier_destroy(pthread_barrier_t *);
int pthread_mutex_init(pthread_mutex_t *, const pthread_mutexattr_t *);
int pthread_mutex_destroy(pthread_mutex_t *);
int pthread_mutex_lock(pthread_mutex_t *);
int pthread_mutex_trylock(pthread_mutex_t *);
int pthread_mutex_unlock(pthread_mutex_t *);
int pthread_cond_init(pthread_cond_t *, const pthread_condattr_t *);
int pthread_cond_destroy(pthread_cond_t *);
int pthread_cond_wait(pthread_cond_t *, pthread_mutex_t *);
int pthread_cond_signal(pthread_cond_t *);
int pthread_cond_broadcast(pthread_cond_t *);
#ifdef __cplusplus
}
#endif
#endif
/* pthread_create, checked: POSIX lets it fail (EAGAIN), and a program that then joins the
   unwritten id has undefined behaviour, so a failure stops the program, as the corpus does after a
   failed malloc. */
static void create_thread(pthread_t *t, void *(*fn)(void *), void *arg) {
  if (pthread_create(t, 0, fn, arg) != 0)
    abort();
}
#endif
