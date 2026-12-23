/* seqlock, plain data: the reader's data reads race with the writer. Mutant of seqlock. */
#define ST_D(p, v) (*(p) = (v))
#define LD_D(p) (*(p))
#include "seqlock.h"
