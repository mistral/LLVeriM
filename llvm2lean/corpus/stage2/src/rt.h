/* The libc subset llubi implements (docs: fidelity, "llubi as the reference oracle"), declared
   without system headers so the programs compile for x86_64-unknown-linux-gnu on any host.
   Avoid printf("x") of a single character: Clang turns it into putchar, which llubi does not
   implement. */
#ifndef RT_H
#define RT_H
#ifdef __cplusplus
extern "C" {
#endif
typedef __SIZE_TYPE__ size_t;
int printf(const char *, ...);
int puts(const char *);
void *malloc(size_t);
void *calloc(size_t, size_t);
void free(void *);
void exit(int) __attribute__((noreturn));
void abort(void) __attribute__((noreturn));
#ifdef __cplusplus
}
#endif
#endif
