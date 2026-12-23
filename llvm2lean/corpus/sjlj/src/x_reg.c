/* reg, which stores its argument in a global (compiled at -O2). */
int *gp;
void reg(int *p) { gp = p; }
