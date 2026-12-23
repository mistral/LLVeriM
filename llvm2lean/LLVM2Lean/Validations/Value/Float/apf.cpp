// Reference results from LLVM's APFloat (the arithmetic of LLVM's constant folder and of llubi),
// for `gen.py`. One query per input line, one answer per output line, all values as hex bits:
//   bin <add|sub|mul|div|rem> <fmt> <a> <b>      APFloat add/subtract/multiply/divide/mod
//   fma <fmt> <a> <b> <c>                         fusedMultiplyAdd
//   rint <floor|ceil|trunc|round|roundeven> <fmt> <a>   roundToIntegral
//   conv <src> <dst> <a>                          convert
//   sqrt <fmt> <a>                                the host's double sqrt, rounded to <fmt>
//                                                 (half, bfloat, float, double only)
// <fmt> is half, bfloat, float, double or fp128. Build:
//   clang++ $(llvm-config --cxxflags) apf.cpp $(llvm-config --ldflags --libs support)
#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/SmallString.h"
#include <cmath>
#include <iostream>
#include <sstream>
#include <string>

using namespace llvm;

static const fltSemantics &sem(const std::string &f) {
  if (f == "half") return APFloat::IEEEhalf();
  if (f == "bfloat") return APFloat::BFloat();
  if (f == "float") return APFloat::IEEEsingle();
  if (f == "double") return APFloat::IEEEdouble();
  if (f == "fp128") return APFloat::IEEEquad();
  std::cerr << "unknown format " << f << "\n";
  std::exit(2);
}

static APFloat val(const std::string &f, const std::string &hex) {
  const fltSemantics &S = sem(f);
  return APFloat(S, APInt(APFloat::getSizeInBits(S), hex, 16));
}

static std::string hex(const APFloat &x) {
  SmallString<40> s;
  x.bitcastToAPInt().toString(s, 16, /*Signed=*/false);
  return std::string(s.str());
}

int main() {
  std::string line;
  while (std::getline(std::cin, line)) {
    std::istringstream in(line);
    std::string k;
    in >> k;
    if (k == "bin") {
      std::string op, f, a, b;
      in >> op >> f >> a >> b;
      APFloat x = val(f, a), y = val(f, b);
      auto rm = APFloat::rmNearestTiesToEven;
      if (op == "add") x.add(y, rm);
      else if (op == "sub") x.subtract(y, rm);
      else if (op == "mul") x.multiply(y, rm);
      else if (op == "div") x.divide(y, rm);
      else if (op == "rem") x.mod(y);
      else return 2;
      std::cout << hex(x) << "\n";
    } else if (k == "fma") {
      std::string f, a, b, c;
      in >> f >> a >> b >> c;
      APFloat x = val(f, a);
      x.fusedMultiplyAdd(val(f, b), val(f, c), APFloat::rmNearestTiesToEven);
      std::cout << hex(x) << "\n";
    } else if (k == "rint") {
      std::string d, f, a;
      in >> d >> f >> a;
      APFloat x = val(f, a);
      APFloat::roundingMode rm =
          d == "floor" ? APFloat::rmTowardNegative
          : d == "ceil" ? APFloat::rmTowardPositive
          : d == "trunc" ? APFloat::rmTowardZero
          : d == "round" ? APFloat::rmNearestTiesToAway
                         : APFloat::rmNearestTiesToEven;
      x.roundToIntegral(rm);
      std::cout << hex(x) << "\n";
    } else if (k == "conv") {
      std::string s, d, a;
      in >> s >> d >> a;
      APFloat x = val(s, a);
      bool loses;
      x.convert(sem(d), APFloat::rmNearestTiesToEven, &loses);
      std::cout << hex(x) << "\n";
    } else if (k == "sqrt") {
      std::string f, a;
      in >> f >> a;
      APFloat x = val(f, a);
      bool loses;
      x.convert(APFloat::IEEEdouble(), APFloat::rmNearestTiesToEven, &loses);
      APFloat r(std::sqrt(x.convertToDouble()));
      r.convert(sem(f), APFloat::rmNearestTiesToEven, &loses);
      std::cout << hex(r) << "\n";
    } else {
      return 2;
    }
  }
  return 0;
}
