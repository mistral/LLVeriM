// F5 spin_cpp: `for (;;) {}` in C++, a trivial infinite loop. UB under C++17
// [intro.progress]; C++26 (P2809R3) makes trivial infinite loops defined and Clang applies it as
// a DR: it drops `mustprogress` from the enclosing function (ll/spin_cpp.O0.ll).
extern "C" int putchar(int);
__attribute__((noinline)) void spin(int n) {
  putchar('0' + n);
  for (;;) {
  }
}
int main(int argc, char **) {
  spin(argc);
  return 0;
}
