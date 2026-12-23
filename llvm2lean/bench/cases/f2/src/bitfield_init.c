/* F2 bitfield_init: a bitfield write into an uninitialised struct, read back. The write is a
   read-modify-write of the storage unit, so it reads uninitialised bits it then masks away. */
struct B { unsigned lo : 3; unsigned hi : 5; };

__attribute__((noinline)) unsigned setlo(unsigned v) {
  struct B b; /* uninitialised */
  b.lo = v;
  return b.lo;
}

int main(void) { return (int)setlo(5); } /* 5 */
