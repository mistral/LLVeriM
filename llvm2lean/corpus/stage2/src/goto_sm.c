/* A goto-based state machine over a string. */
#include "rt.h"
int main(void) {
  const char *in = "aabbbcabcc"; int state = 0, transitions = 0, i = 0;
s0: if (!in[i]) goto done; if (in[i++] == 'a') { state = 1; ++transitions; goto s1; } goto s0;
s1: if (!in[i]) goto done; if (in[i++] == 'b') { state = 2; ++transitions; goto s2; } goto s1;
s2: if (!in[i]) goto done; if (in[i++] == 'c') { state = 0; ++transitions; goto s0; } goto s2;
done:
  printf("%d %d\n", state, transitions);
  return transitions;
}
