/* Bitfields: packed flags, signed fields, read-modify-write. */
#include <stdio.h>
struct Flags { unsigned a : 1; unsigned b : 3; signed c : 5; unsigned d : 7; unsigned long e : 40; };
int get_c(struct Flags *f) { return f->c; }
void set_all(struct Flags *f, int v) { f->a = v; f->b = v; f->c = -v; f->d = v * 3; f->e = (unsigned long)v << 30; }
unsigned long total(struct Flags f) { return f.a + f.b + f.c + f.d + f.e; }
int main(void) { struct Flags f = {0}; set_all(&f, 5); printf("%d %lu\n", get_c(&f), total(f)); return 0; }
