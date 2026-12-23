// throw / catch: needs __cxa_allocate_exception, __cxa_throw and invoke/landingpad, which llubi
// does not implement (no unwinding). Expected oracle gap at every level.
#include "rt.h"
struct Err { int code; };
static int parse_digit(char c) { if (c < '0' || c > '9') throw Err{ c }; return c - '0'; }
int main() {
  const char *s = "12x4"; int acc = 0;
  for (int i = 0; s[i]; ++i) { try { acc = acc * 10 + parse_digit(s[i]); } catch (const Err &e) { printf("bad %d\n", e.code); acc += 1000; } }
  printf("%d\n", acc);
  return acc & 0x7f;
}
