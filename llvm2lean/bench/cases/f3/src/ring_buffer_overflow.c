/* F3 mutant ring_buffer_overflow of ring_buffer.c: the base source with MUTANT_OVERFLOW defined (one source per card: run.py
   names the IR after the source). */
#define MUTANT_OVERFLOW 1
#include "ring_buffer.c"
