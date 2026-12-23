// std::vector and std::string usage.
#include <cstdio>
#include <string>
#include <vector>
int vsum(const std::vector<int> &v) { int s = 0; for (int x : v) s += x; return s; }
std::vector<int> squares(int n) { std::vector<int> v; v.reserve(n); for (int i = 0; i < n; i++) v.push_back(i * i); return v; }
std::string join(const std::vector<std::string> &parts, const std::string &sep) {
  std::string r; for (size_t i = 0; i < parts.size(); i++) { if (i) r += sep; r += parts[i]; } return r;
}
int main() {
  std::vector<std::string> words = { "alpha", "beta", "gamma" };
  words.emplace_back("delta");
  std::string s = join(words, ", ");
  auto v = squares(10);
  v.erase(v.begin());
  std::printf("%d %zu %s\n", vsum(v), s.size(), s.c_str());
  return 0;
}
