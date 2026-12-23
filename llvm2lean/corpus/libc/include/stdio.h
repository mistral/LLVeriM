/* corpus/libc: minimal <stdio.h> for differential testing (x86_64-unknown-linux-gnu IR).
   printf and puts are llubi built-ins; putchar is defined in corpus/libc/libc.c. The other
   declarations let programs compile; a call to one of them leaves a `declare` that
   scripts/corpus/build.py reports as unsupported. */
#ifndef _CORPUS_STDIO_H
#define _CORPUS_STDIO_H
#include <stddef.h>
#include <stdarg.h>
typedef struct _corpus_FILE FILE;
typedef long fpos_t;
extern FILE *stdin, *stdout, *stderr;
#define EOF (-1)
#define BUFSIZ 8192
int printf(const char *restrict, ...);
int puts(const char *);
int putchar(int);
int fprintf(FILE *restrict, const char *restrict, ...);
int sprintf(char *restrict, const char *restrict, ...);
int snprintf(char *restrict, size_t, const char *restrict, ...);
int vprintf(const char *restrict, va_list);
int vfprintf(FILE *restrict, const char *restrict, va_list);
int vsprintf(char *restrict, const char *restrict, va_list);
int vsnprintf(char *restrict, size_t, const char *restrict, va_list);
int sscanf(const char *restrict, const char *restrict, ...);
int fputs(const char *restrict, FILE *restrict);
int fputc(int, FILE *);
int putc(int, FILE *);
int fflush(FILE *);
size_t fwrite(const void *restrict, size_t, size_t, FILE *restrict);
FILE *fopen(const char *restrict, const char *restrict);
int fclose(FILE *);
int getchar(void);
void perror(const char *);
#endif
