/* F4 varargs_sum: ported from corpus/stage2/src/varargs.c (user-defined variadic functions,
   x86-64 va_list lowering). Changes: rt.h and <stdarg.h> replaced by declarations and Clang's
   __builtin_va_* (the campaign compiles with -nostdlibinc); the body is unchanged. */
int printf(const char *, ...);
typedef __builtin_va_list va_list;
#define va_start(ap, x) __builtin_va_start(ap, x)
#define va_arg(ap, t) __builtin_va_arg(ap, t)
#define va_end(ap) __builtin_va_end(ap)
static long sum(int n, ...) { va_list ap; va_start(ap, n); long s = 0; for (int i = 0; i < n; ++i) s += va_arg(ap, int); va_end(ap); return s; }
static double avg(int n, ...) { va_list ap; va_start(ap, n); double s = 0; for (int i = 0; i < n; ++i) s += va_arg(ap, double); va_end(ap); return s / n; }
int main(void) { long s = sum(5, 1, 2, 3, 4, 5); double a = avg(3, 1.0, 2.0, 4.5); printf("%ld %f\n", s, a); return (int)s; }
