/* corpus/libc: minimal <stdlib.h>. malloc, calloc, free, exit, abort are llubi built-ins;
   abs, labs, llabs, atoi, atol, qsort are defined in corpus/libc/libc.c. */
#ifndef _CORPUS_STDLIB_H
#define _CORPUS_STDLIB_H
#include <stddef.h>
#include <alloca.h>
#define EXIT_SUCCESS 0
#define EXIT_FAILURE 1
#define RAND_MAX 2147483647
void *malloc(size_t);
void *calloc(size_t, size_t);
void *realloc(void *, size_t);
void free(void *);
__attribute__((noreturn)) void exit(int);
__attribute__((noreturn)) void abort(void);
__attribute__((noreturn)) void _Exit(int);
int atexit(void (*)(void));
int abs(int);
long labs(long);
long long llabs(long long);
int atoi(const char *);
long atol(const char *);
long strtol(const char *restrict, char **restrict, int);
unsigned long strtoul(const char *restrict, char **restrict, int);
double strtod(const char *restrict, char **restrict);
double atof(const char *);
void qsort(void *, size_t, size_t, int (*)(const void *, const void *));
void *bsearch(const void *, const void *, size_t, size_t, int (*)(const void *, const void *));
int rand(void);
void srand(unsigned);
char *getenv(const char *);
typedef struct { int quot, rem; } div_t;
typedef struct { long quot, rem; } ldiv_t;
#endif
