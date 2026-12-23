/* F8 `rmw_table`: every atomicrmw operation C reaches through the __atomic builtins, and cmpxchg
   (strong success, strong failure, weak in a retry loop), single-threaded, at several widths and
   orderings. Each line prints the old value and the new contents. main returns g & 0xff (101). */
#include "f8.h"
int g = 5;
unsigned int u = 0xfffffff0u;
signed char c8 = 127;
long long g64 = 1;
double d = 1.0;
int *p;
int main(void) {
  int o, e, ok;
  o = __atomic_exchange_n(&g, 7, SC);   printf("xchg %d %d\n", o, g);
  o = __atomic_fetch_add(&g, 3, AR);    printf("add %d %d\n", o, g);
  o = __atomic_fetch_sub(&g, 4, ACQ);   printf("sub %d %d\n", o, g);
  o = __atomic_fetch_and(&g, 5, REL);   printf("and %d %d\n", o, g);
  o = __atomic_fetch_or(&g, 3, RLX);    printf("or %d %d\n", o, g);
  o = __atomic_fetch_xor(&g, 5, SC);    printf("xor %d %d\n", o, g);
  o = __atomic_fetch_nand(&g, 7, SC);   printf("nand %d %d\n", o, g);
  o = __atomic_fetch_max(&g, -1, SC);   printf("max %d %d\n", o, g);
  o = __atomic_fetch_min(&g, -8, SC);   printf("min %d %d\n", o, g);
  unsigned int uo = __atomic_fetch_max(&u, 5u, SC); printf("umax %u %u\n", uo, u);
  uo = __atomic_fetch_min(&u, 5u, SC);  printf("umin %u %u\n", uo, u);
  e = -8; ok = __atomic_compare_exchange_n(&g, &e, 100, 0, SC, SC);  printf("cas %d %d %d\n", ok, e, g);
  e = 5;  ok = __atomic_compare_exchange_n(&g, &e, 200, 0, AR, ACQ); printf("cas %d %d %d\n", ok, e, g);
  e = __atomic_load_n(&g, RLX);
  while (!__atomic_compare_exchange_n(&g, &e, e + 1, 1, SC, RLX)) {
  }
  printf("casw %d %d\n", e, g);
  int co = __atomic_fetch_add(&c8, 1, SC);              printf("add8 %d %d\n", co, c8);
  long long lo = __atomic_fetch_add(&g64, 1LL << 40, SC); printf("add64 %lld %lld\n", lo, g64);
  double dold = __atomic_fetch_add(&d, 1.5, SC);        printf("fadd %d %d\n", (int)(dold * 100), (int)(d * 100));
  dold = __atomic_fetch_sub(&d, 0.25, SC);              printf("fsub %d %d\n", (int)(dold * 100), (int)(d * 100));
  int *po = __atomic_exchange_n(&p, &g, SC);            printf("xchgp %d %d\n", po == 0, p == &g);
  return g & 0xff;
}
