// F5 spin_cpp_nt: a non-trivial silent infinite loop in C++ (k = 1 alternates 1, 3, 1, ... and
// never reaches 0). The function stays `mustprogress`: UB ([intro.progress], LangRef mustprogress).
// The loop's state repeats (period 2), so the interpreter's silent-cycle detector can see it.
// Mutant spin_cpp_nt_io (-DIO): the loop prints a dot every 2^23 iterations, so it interacts with
// the environment forever: no UB, an infinite trace.
extern "C" int putchar(int);
__attribute__((noinline)) unsigned spin(unsigned k) {
  putchar('0' + (int)k);
#ifdef IO
  unsigned i = 0;
#endif
  while (k != 0) {
    k ^= 2u;
#ifdef IO
    if ((++i & 0x7fffffu) == 0u)
      putchar('.');
#endif
  }
  return k;
}
int main(int argc, char **) { return (int)spin((unsigned)argc); }
