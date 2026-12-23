/* h and mk6, which write 5 into their result and call g; g2, which returns (compiled at -O2). */
struct S { long a[8]; };
void g(void);
void h(struct S *out) { out->a[0] = 5; g(); }
struct S mk6(void) { struct S r = {{0}}; r.a[0] = 5; g(); return r; }
void g2(void) { }
