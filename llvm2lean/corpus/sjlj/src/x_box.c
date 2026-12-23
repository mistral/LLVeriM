/* regbox, which stores its argument, a struct holding a pointer, in a global (compiled at -O2). */
struct box { int *p; };
struct box *gbox;
void regbox(struct box *s) { gbox = s; }
