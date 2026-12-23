/* Mutant of condvar_bb: the consumers test "not empty" once (if) instead of in a loop. */
#define IF_WAIT
#include "condvar_bb.c"
