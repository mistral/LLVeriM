/* F5 echo_forever (the putchar loop without end): an infinite loop that prints a dot
   every 2^20 iterations, so its trace is infinite: non-termination without UB. Mutant
   echo_forever_silent (-DSILENT): the loop prints nothing, a silent divergence (still no UB in C:
   the for (;;) has no controlling expression). */
int putchar(int);
int main(void) {
  putchar('>');
  for (unsigned i = 0;; i++) {
#ifndef SILENT
    if ((i & 0xfffffu) == 0u)
      putchar('.');
#endif
  }
}
