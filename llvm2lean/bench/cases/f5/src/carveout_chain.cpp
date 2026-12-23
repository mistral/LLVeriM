// F5 carveout_chain: port of the carve-out chain (docs: readings of LangRef, "The two readings of
// the mustprogress carve-out"). g has a trivial infinite loop (Clang drops `mustprogress` on g,
// P2809R3 as a DR); c and p are ordinary `mustprogress` functions. The chain p -> c -> g must hang
// after printing 'a'. Mutant carveout_chain_mp (-DNT): g's loop is non-trivial, so g stays
// `mustprogress` and the silent loop is UB.
extern "C" int putchar(int);
#ifdef NT
unsigned gk = 1;
__attribute__((noinline)) void g() {
  unsigned k = gk;
  while (k != 0)
    k += 2;
}
#else
__attribute__((noinline)) void g() {
  while (1) {
  }
}
#endif
__attribute__((noinline)) void c() { g(); }
__attribute__((noinline)) void p() { c(); }
int main() {
  putchar('a');
  p();
  putchar('b');
  return 0;
}
