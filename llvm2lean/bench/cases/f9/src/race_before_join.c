/* F9 race_before_join: race_after_join with EARLY. Its own file (not cflags) so that Dartagnan, which runs without the
   card's cflags, judges this variant. */
#define EARLY
#include "race_after_join.c"
