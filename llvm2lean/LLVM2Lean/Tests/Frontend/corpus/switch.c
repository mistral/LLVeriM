/* Switch: dense (jump table / lookup table), sparse, fallthrough, default. */
#include <stdio.h>
int dense(int x) { switch (x) { case 0: return 10; case 1: return 11; case 2: return 13; case 3: return 17; case 4: return 19; case 5: return 23; default: return -1; } }
int sparse(int x) { switch (x) { case 7: return 1; case 100: return 2; case 1000: return 3; case -5: return 4; } return 0; }
int fall(int x) { int r = 0; switch (x) { case 1: r += 1; case 2: r += 2; break; case 3: r += 3; default: r += 100; } return r; }
const char *name(unsigned char c) { switch (c) { case 'a': return "alpha"; case 'b': return "bravo"; case 'c': return "charlie"; default: return "?"; } }
int main(void) { int s = 0; for (int i = -6; i < 1002; i++) s += dense(i) + sparse(i) + fall(i); printf("%d %s\n", s, name('b')); return 0; }
