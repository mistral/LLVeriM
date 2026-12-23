// F4 cpp_exceptions: ported from corpus/stage2/src/cxx_exceptions.cpp (throw / catch: invoke,
// landingpad, __cxa_allocate_exception, __cxa_throw); rt.h replaced by a printf declaration.
extern "C" int printf(const char *, ...);
struct Err { int code; };
static int parse_digit(char c) { if (c < '0' || c > '9') throw Err{ c }; return c - '0'; }
int main() {
  const char *s = "12x4"; int acc = 0;
  for (int i = 0; s[i]; ++i) { try { acc = acc * 10 + parse_digit(s[i]); } catch (const Err &e) { printf("bad %d\n", e.code); acc += 1000; } }
  printf("%d\n", acc);
  return acc & 0x7f;
}
