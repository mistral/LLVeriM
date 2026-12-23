/* F9 atomic_vs_atomic: atomic_vs_plain with FIXED. Its own file (not cflags) so that Dartagnan, which runs without the
   card's cflags, judges this variant. */
#define FIXED
#include "atomic_vs_plain.c"
