/* Constant tables, zero-initialised and pointer-initialised globals, static locals. */
#include "rt.h"
static const int table[8] = { 1, 1, 2, 6, 24, 120, 720, 5040 };
int counter;
static int next_id(void) { static int id = 100; return id++; }
struct Cfg { const char *name; int vals[3]; } cfgs[2] = { { "alpha", { 1, 2, 3 } }, { "beta", { 4, 5 } } };
int *gp = &counter;
int main(void) {
  for (int i = 0; i < 8; ++i) counter += table[i];
  int a = next_id(), b = next_id(), c = next_id();
  *gp += 1;
  printf("%d %d %d %d %s %d\n", counter, a, b, c, cfgs[1].name, cfgs[1].vals[2]);
  return counter & 0x7f;
}
