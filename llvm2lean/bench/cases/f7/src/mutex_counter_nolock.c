/* Mutant of mutex_counter: the increments of `counter` run without the mutex (a data race). */
#define NOLOCK
#include "mutex_counter.c"
