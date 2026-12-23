/* The libc and POSIX-threads subset the threaded programs use. Without NATIVE: declared without
   system headers, at glibc's x86-64 prototypes and object sizes (pthread_t is unsigned long,
   pthread_mutex_t 40 bytes, pthread_cond_t 48, both all zeros when statically initialised), so
   that the programs compile for x86_64-unknown-linux-gnu on any host, as corpus/stage2/src/rt.h
   does; in C++ with C linkage. With NATIVE: the host's headers, for the native reference run.
   Programs treat pthread_t as opaque (they compare ids, never print them: the host's ids are
   addresses). */
#ifndef THREADS_H
#define THREADS_H
#ifdef NATIVE
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#else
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
#define PTHREAD_MUTEX_INITIALIZER { { 0 } }
#define PTHREAD_COND_INITIALIZER { { 0 } }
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
