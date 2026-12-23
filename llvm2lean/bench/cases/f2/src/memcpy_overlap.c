/* MUTANT of memmove_overlap.c (memcpy). F2 memmove_overlap: an overlapping move (llvm.memmove) inside one buffer, defined. The
   mutant memcpy_overlap does the same copy with llvm.memcpy, UB for overlapping ranges. */
typedef __SIZE_TYPE__ size_t;
__attribute__((noinline)) void shift(char *d, const char *s, size_t n) { __builtin_memcpy(d, s, n); } /* MUTANT: memcpy of overlapping ranges */

int main(void) {
  char buf[8] = {1, 2, 3, 4, 5, 6, 7, 8};
  shift(buf + 1, buf, 6); /* buf = 1 1 2 3 4 5 6 8 */
  int r = 0;
  for (int i = 0; i < 8; i++) r += (i + 1) * buf[i];
  return r;               /* 1+2+6+12+20+30+42+64 = 177 */
}
