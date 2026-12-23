/* corpus/libc: <math.h> declarations only. Calls Clang lowers to intrinsics llubi supports
   (fabs, copysign, fma, fmin/fmax via minnum/maxnum) run; the rest are reported as unsupported
   declarations by scripts/corpus/build.py. */
#ifndef _CORPUS_MATH_H
#define _CORPUS_MATH_H
#define HUGE_VAL __builtin_huge_val()
#define HUGE_VALF __builtin_huge_valf()
#define INFINITY __builtin_inff()
#define NAN __builtin_nanf("")
#define isnan(x) __builtin_isnan(x)
#define isinf(x) __builtin_isinf(x)
#define isfinite(x) __builtin_isfinite(x)
#define signbit(x) __builtin_signbit(x)
#define fpclassify(x) __builtin_fpclassify(0, 1, 4, 3, 2, x)
double fabs(double); float fabsf(float); double copysign(double, double);
double fmin(double, double); double fmax(double, double); double fma(double, double, double);
double sqrt(double); float sqrtf(float); double floor(double); double ceil(double);
double trunc(double); double round(double); double rint(double); double nearbyint(double);
double fmod(double, double); double pow(double, double); double exp(double); double log(double);
double sin(double); double cos(double); double ldexp(double, int); double frexp(double, int *);
double modf(double, double *); double scalbn(double, int); long lround(double); long lrint(double);
#endif
