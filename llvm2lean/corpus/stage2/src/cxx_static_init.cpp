// A namespace-scope object with a dynamic initialiser: runs through llvm.global_ctors, which
// llubi does not execute (the stage-0 edge probe returns 0 instead of 7). Expected oracle gap.
#include "rt.h"
static int compute() { int s = 0; for (int i = 1; i <= 10; ++i) s += i; return s; }
struct Reg { int v; Reg() : v(compute()) {} };
Reg reg;
int main() { printf("%d\n", reg.v); return reg.v; }
