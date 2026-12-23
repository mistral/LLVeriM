/* F2 misaligned: a 4-byte load (align 4) from an int array plus one byte. The offset comes
   from argc (1), so the optimiser cannot fold it; `rd` is noinline and external. */
__attribute__((noinline)) int rd(const int *p) { return *p; }

int main(int argc, char **argv) {
  (void)argv;
  int arr[2] = {0x01020304, 0x05060708};
  const char *b = (const char *)arr;
  return rd((const int *)(b + argc)) & 0xff; /* address = arr + 1, which is 1 mod 4 */
}
