/* strlen: the number of bytes before the first zero byte. */
unsigned long str_len(const char *s) {
  unsigned long n = 0;
  while (s[n] != 0) n++;
  return n;
}
