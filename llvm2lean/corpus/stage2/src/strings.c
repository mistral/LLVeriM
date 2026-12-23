/* Hand-written strlen / strcmp / reverse on a char buffer. */
#include "rt.h"
static size_t my_strlen(const char *s) { size_t n = 0; while (s[n]) ++n; return n; }
static int my_strcmp(const char *a, const char *b) { while (*a && *a == *b) { ++a; ++b; } return (unsigned char)*a - (unsigned char)*b; }
static void my_reverse(char *s) { size_t n = my_strlen(s); for (size_t i = 0; i < n / 2; ++i) { char t = s[i]; s[i] = s[n - 1 - i]; s[n - 1 - i] = t; } }
int main(void) {
  char buf[32] = "differential";
  my_reverse(buf);
  printf("%s %u %d %d\n", buf, (unsigned)my_strlen(buf), my_strcmp("abc", "abd") < 0, my_strcmp("same", "same"));
  return (int)my_strlen(buf);
}
