/* F9 race_exit: race_after_join with EARLY and EXIT: main returns the racy value. Its own file (not cflags) so that Dartagnan, which runs without the
   card's cflags, judges this variant. */
#define EARLY
#define EXIT
#include "race_after_join.c"
