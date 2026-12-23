/* corpus/libc: minimal <strings.h>; defined in corpus/libc/libc.c. */
#ifndef _CORPUS_STRINGS_H
#define _CORPUS_STRINGS_H
#include <stddef.h>
int bcmp(const void *, const void *, size_t);
void bcopy(const void *, void *, size_t);
void bzero(void *, size_t);
int ffs(int);
int ffsl(long);
int ffsll(long long);
#endif
