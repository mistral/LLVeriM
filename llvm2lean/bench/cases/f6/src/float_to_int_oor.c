/* MUTANT of float_to_int.c (oor): F6 `float_to_int`: fptosi and fptoui at the edges of the target range. Every value here truncates
   (towards zero) to a representable integer, so every conversion is defined in C and in IR. The
   converters are noinline and external, so -O2 keeps the conversions on unknown arguments. */
int printf(const char *, ...);

__attribute__((noinline)) int to_i32(double x) { return (int)x; }
__attribute__((noinline)) unsigned to_u32(double x) { return (unsigned)x; }
__attribute__((noinline)) signed char to_i8(float x) { return (signed char)x; }

int main(void) {
  int a = to_i32(-123.9);           /* -123 */
  int b = to_i32(2147483648.0);     /* MUTANT oor: 2^31 does not fit in int: poison (IR), UB (C) */
  int c = to_i32(-2147483648.9);    /* -2147483648: truncation lands on INT_MIN */
  unsigned d = to_u32(4294967295.5); /* 4294967295 */
  unsigned e = to_u32(-0.75);       /* 0: the integral part is 0 */
  int f = to_i8(-128.9f);           /* -128 (LangRef's own example) */
  printf("%d %d %d %u %u %d\n", a, b, c, d, e, f);
  return (a + 200) & 0xff;          /* 77 */
}
