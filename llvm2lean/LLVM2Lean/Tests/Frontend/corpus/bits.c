/* Integer arithmetic idioms that produce flags at -O2 (nsw/nuw/exact/disjoint/nneg/samesign),
   shifts, rotates, popcount, saturation, 128-bit integers, unsigned division by constants. */
#include <stdint.h>
#include <stdio.h>
uint32_t rotl(uint32_t x, unsigned r) { return (x << (r & 31)) | (x >> ((32 - r) & 31)); }
int popc(uint64_t x) { return __builtin_popcountll(x); }
int clz(uint32_t x) { return x ? __builtin_clz(x) : 32; }
int sat_add(int a, int b) { long long s = (long long)a + b; return s > INT32_MAX ? INT32_MAX : s < INT32_MIN ? INT32_MIN : (int)s; }
uint64_t combine(uint32_t hi, uint32_t lo) { return ((uint64_t)hi << 32) | lo; }
unsigned div7(unsigned x) { return x / 7; }
int sdiv4(int x) { return x / 4; }
__int128 mul128(long a, long b) { return (__int128)a * b; }
int cmp_mixed(int a, unsigned b) { return a >= 0 && (unsigned)a < b; }
long widen(int i) { return i >= 0 ? (long)(unsigned)i : 0; }
int abs_diff(int a, int b) { return a > b ? a - b : b - a; }
int main(void) {
  printf("%u %d %d %d %llu %u %d %d %d %ld %d\n", rotl(0x80000001u, 3), popc(0xF0F0ULL), clz(1), sat_add(INT32_MAX, 5),
    (unsigned long long)combine(1, 2), div7(100), sdiv4(-9), (int)(mul128(1L << 40, 1L << 30) >> 64), cmp_mixed(3, 5), widen(-1), abs_diff(3, 10));
  return 0;
}
