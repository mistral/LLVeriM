/* F1 rotate_masked (mutant of rotate): both shift amounts masked by 31, defined for every n
   at every level. */
int printf(const char *, ...);

__attribute__((noinline)) unsigned rotl(unsigned x, unsigned n) {
  return (x << (n & 31u)) | (x >> ((32u - n) & 31u));
}

int main(void) {
  printf("%x\n", rotl(0x12345678u, 8u));
  printf("%x\n", rotl(0x12345678u, 0u));
  return 0;
}
