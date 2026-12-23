// Exceptions: throw/catch by type, rethrow, cleanups (destructors during unwinding),
// noexcept, catch(...), function-try-blocks.
#include <cstdio>
#include <stdexcept>
struct Guard { const char *n; Guard(const char *n) : n(n) {} ~Guard() { std::printf("leave %s\n", n); } };
int risky(int x) { Guard g("risky"); if (x < 0) throw std::invalid_argument("neg"); if (x > 100) throw 42; return x * 2; }
int handle(int x) {
  try { Guard g("handle"); return risky(x); }
  catch (const std::invalid_argument &e) { std::printf("ia %s\n", e.what()); return -1; }
  catch (int code) { return code; }
  catch (...) { return -3; }
}
int rethrow(int x) { try { return risky(x); } catch (...) { std::printf("rethrowing\n"); throw; } }
int outer(int x) { try { return rethrow(x); } catch (std::exception &e) { return -2; } catch (int) { return -4; } }
int safe(int x) noexcept { return x + 1; }
int main() { std::printf("%d %d %d %d %d\n", handle(3), handle(-1), handle(1000), outer(-5), safe(1)); return 0; }
