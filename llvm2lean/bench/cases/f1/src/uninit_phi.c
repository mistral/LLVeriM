/* F1 uninit_phi (probe): an uninitialised local stored on two paths and read on a third, so
   mem2reg must build a phi whose incoming value on the unwritten path is undef or poison (read
   off the -O0 IR). Masked by c and printed. */
int printf(const char *, ...);

__attribute__((noinline)) int masked(int c) {
  int x;
  if (c == 1) x = 7;
  else if (c == 2) x = 9;
  return x & c; /* c == 0: x never written */
}

int main(void) {
  printf("%d\n", masked(1) + masked(2) + masked(0)); /* 1 + 0 + 0 */
  return 0;
}
