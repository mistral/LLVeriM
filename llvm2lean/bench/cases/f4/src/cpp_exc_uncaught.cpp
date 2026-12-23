// F4 mutant of cpp_exceptions: the try/catch is removed, so Err{'x'} escapes main.
extern "C" int printf(const char *, ...);
struct Err { int code; };
static int parse_digit(char c) { if (c < '0' || c > '9') throw Err{ c }; return c - '0'; }
int main() {
  const char *s = "12x4"; int acc = 0;
  for (int i = 0; s[i]; ++i) acc = acc * 10 + parse_digit(s[i]);
  printf("%d\n", acc);
  return acc & 0x7f;
}
