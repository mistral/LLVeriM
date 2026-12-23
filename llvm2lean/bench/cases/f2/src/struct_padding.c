/* F2 struct_padding: memcmp of structs with 3 padding bytes. z1/z2 are zeroed by memset
   before their fields are set, so they compare equal; u1/u2 have uninitialised padding, so
   memcmp reads indeterminate bytes. */
typedef __SIZE_TYPE__ size_t;
int memcmp(const void *, const void *, size_t);
void *memset(void *, int, size_t);
struct S { char c; int i; }; /* bytes 1..3 are padding */

__attribute__((noinline)) int same(const struct S *x, const struct S *y) {
  return memcmp(x, y, sizeof *x) == 0;
}

int main(void) {
  struct S z1, z2, u1, u2;
  memset(&z1, 0, sizeof z1);
  memset(&z2, 0, sizeof z2);
  z1.c = 7; z1.i = 9;
  z2.c = 7; z2.i = 9;
  u1.c = 7; u1.i = 9;
  u2.c = 7; u2.i = 9;
  return same(&z1, &z2) + 2 * same(&u1, &u2); /* 1 + 2 * (0 or 1) */
}
