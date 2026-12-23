/* use, which reads through its argument (compiled at -O2). */
volatile int sink;
void use(int *p) { sink = *p; }
