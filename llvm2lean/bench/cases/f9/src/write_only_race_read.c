/* F9 write_only_race_read: write_only_race with READ. Its own file (not cflags) so that Dartagnan, which runs without the
   card's cflags, judges this variant. */
#define READ
#include "write_only_race.c"
