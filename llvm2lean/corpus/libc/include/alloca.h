/* corpus/libc: <alloca.h> as in glibc. */
#ifndef _CORPUS_ALLOCA_H
#define _CORPUS_ALLOCA_H
#include <stddef.h>
void *alloca(size_t);
#define alloca(size) __builtin_alloca(size)
#endif
