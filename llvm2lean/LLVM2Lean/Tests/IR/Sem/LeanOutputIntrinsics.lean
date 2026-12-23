import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Sem.Run

/-!
# Constructs of the Lean compiler's output, end to end

Short `.ll` modules parsed, elaborated, checked and run, for the constructs clang emits on the Lean
compiler's C output (Lean v4.35.0, clang 23.1.0) that LLVM2Lean used to reject:
* `icmp samesign` on two pointers (boxed enum constructors compared by address);
* the round-to-integral intrinsics, `llvm.sqrt` (Lean's `Float.floor`/`ceil`/`round`/`sqrt` are
  libm externs clang turns into intrinsics), and `llvm.ucmp`/`llvm.scmp` (C string comparisons).

The expected floating-point bits are IEEE 754's.
-/

namespace LLVM2Lean.Tests.IR.Sem.LeanOutputIntrinsics

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-- Parse, elaborate, check and run the function `fn` with no arguments. -/
def runFn (src : String) (fn : String := "main") (o : Orc := Orc.zero) :
    Except String (Except Outcome Ret) := do
  let m ← elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == fn) | throw s!"no function {fn}"
  match runAt {} m f [] o with
  | .ret _ (r, _) => return r
  | .div _ => throw "diverges"

/-- The result of `fn`: its bits as a number, `poison`, `ub`, `unsupported`, or how the run ended. -/
def res (src : String) (fn : String := "main") (o : Orc := Orc.zero) : String :=
  match runFn src fn o with
  | .ok (.ok (.ret (.int _ (.val x)))) => toString x.toNat
  | .ok (.ok (.ret (.int _ .poison))) => "poison"
  | .ok (.ok _) => "other value"
  | .ok (.error (.ub _)) => "ub"
  | .ok (.error (.unsupported _)) => "unsupported"
  | .ok (.error e) => s!"outcome {repr e}"
  | .error e => s!"error: {e}"

/-- Whether the front end or the checker rejects `src` with a message containing `needle`. -/
def rejects (src : String) (needle : String) : Bool :=
  match (do let m ← elaborateText src; m.wf : Except String Unit) with
  | .error e => (e.splitOn needle).length > 1
  | .ok _ => false

/-! ## `icmp samesign` on pointers -/

/-- `icmp samesign ult` of two addresses of the same sign. Native: 11. -/
def samesignPtr : String := "
define i32 @main() {
  %a = inttoptr i64 3 to ptr
  %b = inttoptr i64 5 to ptr
  %c = icmp samesign ult ptr %a, %b
  %r = select i1 %c, i32 11, i32 0
  ret i32 %r
}"

#guard res samesignPtr == "11"

/-- Addresses `a` and `b` (as `i64` literals) compared by `icmp samesign <p>`, the result observed
through a branch: `1` or `0`, UB on poison. -/
def samesignBr (p a b : String) : String := s!"
define i32 @main() \{
  %a = inttoptr i64 {a} to ptr
  %b = inttoptr i64 {b} to ptr
  %c = icmp samesign {p} ptr %a, %b
  br i1 %c, label %t, label %e
t:
  ret i32 1
e:
  ret i32 0
}"

-- Same sign: the comparison of the addresses, signed or unsigned.
#guard res (samesignBr "ult" "3" "5") == "1"
#guard res (samesignBr "ugt" "3" "5") == "0"
#guard res (samesignBr "slt" "-2" "-1") == "1"
#guard res (samesignBr "eq" "-1" "-1") == "1"
-- Different signs (the top bit of the 64-bit address): poison, so the branch on it is UB.
#guard res (samesignBr "ult" "3" "-1") == "ub"
#guard res (samesignBr "eq" "-9223372036854775808" "0") == "ub"
-- Without `samesign` the same addresses compare.
#guard res ((samesignBr "ult" "3" "-1").replace "samesign " "") == "1"
-- A null pointer has sign 0: `samesign` against a pointer below 2^63 is defined.
#guard res "
define i32 @main() {
  %b = inttoptr i64 5 to ptr
  %c = icmp samesign ult ptr null, %b
  %r = zext i1 %c to i32
  ret i32 %r
}" == "1"

/-- A pointer into an `alloca` block against the boxed scalar `inttoptr i64 5`, by `icmp samesign
ult`, observed through a branch. -/
def samesignAlloca : String := "
define i32 @main() {
  %p = alloca i32
  %b = inttoptr i64 5 to ptr
  %c = icmp samesign ult ptr %b, %p
  br i1 %c, label %t, label %e
t:
  ret i32 1
e:
  ret i32 0
}"

/-- An oracle whose every internal choice is `2^63 + 4096`: an address at or above the target's top
(`Target.layout`, `2^47`), which no block may have (`Layout.Static`), so the decoder falls back to
the bump pointer (`Layout.decode`) and places every block where the zero oracle does. -/
def highOrc : Orc := { Orc.zero with int := fun _ => 2 ^ 63 + 4096 }

-- The zero oracle puts the block low, as natively: `5 < %p`.
#guard res samesignAlloca == "1"
-- No block lies at or above 2^63 under the target's top (`Mem.Wf.msb_addr`): asked for one, the
-- layout still puts the block low, the signs agree, and the comparison is defined.
#guard res samesignAlloca (o := highOrc) == "1"
-- Without `samesign` the same layout gives the address order.
#guard res (samesignAlloca.replace "samesign " "") (o := highOrc) == "1"
-- A pointer into the block against an address above 2^63 (`inttoptr i64 -1`): the signs differ,
-- poison, so the branch is UB.
#guard res (samesignAlloca.replace "i64 5" "i64 -1") == "ub"
-- Pointer vectors stay out of scope.
#guard rejects "
define <2 x i1> @main(<2 x ptr> %a) {
  %c = icmp samesign ult <2 x ptr> %a, %a
  ret <2 x i1> %c
}" "samesign on a pointer-vector comparison"

/-! ## Rounding and `llvm.sqrt` -/

/-- The overload suffix of a scalar floating-point type. -/
def sfx : String → String
  | "double" => "f64"
  | "float" => "f32"
  | "half" => "f16"
  | "fp128" => "f128"
  | "x86_fp80" => "f80"
  | "<2 x double>" => "v2f64"
  | t => t

/-- `@main` returning `llvm.<name>` of the literal `x` at type `t`. -/
def un (name t x : String) : String := s!"
define {t} @main() \{
  %r = call {t} @llvm.{name}.{sfx t}({t} {x})
  ret {t} %r
}
declare {t} @llvm.{name}.{sfx t}({t})"

-- double: signed zeros, ties, truncation (bits as numbers).
-- `floor(-0.5)` is `-1.0`; the zeros keep their sign (`floor(-0.0)`, `trunc(-0.5)`, `ceil(-0.5)`).
#guard res (un "floor" "double" "-5.000000e-01") == toString 0xBFF0000000000000      -- -1.0
#guard res (un "floor" "double" "-0.000000e+00") == toString 0x8000000000000000      -- -0.0
#guard res (un "trunc" "double" "-5.000000e-01") == toString 0x8000000000000000      -- -0.0
#guard res (un "round" "double" "-2.500000e-01") == toString 0x8000000000000000      -- -0.0
#guard res (un "ceil" "double" "-5.000000e-01") == toString 0x8000000000000000       -- -0.0
#guard res (un "trunc" "double" "-1.500000e+00") == toString 0xBFF0000000000000      -- -1.0
#guard res (un "floor" "double" "-1.500000e+00") == toString 0xC000000000000000      -- -2.0
#guard res (un "ceil" "double" "1.500000e+00") == toString 0x4000000000000000        -- 2.0
#guard res (un "round" "double" "2.500000e+00") == toString 0x4008000000000000       -- 3.0
#guard res (un "round" "double" "-2.500000e+00") == toString 0xC008000000000000      -- -3.0
#guard res (un "roundeven" "double" "2.500000e+00") == toString 0x4000000000000000   -- 2.0
#guard res (un "roundeven" "double" "3.500000e+00") == toString 0x4010000000000000   -- 4.0
#guard res (un "rint" "double" "2.500000e+00") == toString 0x4000000000000000        -- 2.0
#guard res (un "nearbyint" "double" "2.500000e+00") == toString 0x4000000000000000   -- 2.0
#guard res (un "nearbyint" "double" "-2.500000e+00") == toString 0xC000000000000000  -- -2.0
-- sqrt: signed zero, a NaN for a negative operand, the correctly rounded √2.
#guard res (un "sqrt" "double" "-0.000000e+00") == toString 0x8000000000000000       -- -0.0
#guard res (un "sqrt" "double" "-1.000000e+00") == toString 0x7FF8000000000000       -- NaN
#guard res (un "sqrt" "double" "-1.000000e+00") (o := { Orc.zero with int := fun _ => 1 }) ==
  toString 0xFFF8000000000000                                                          -- NaN, sign 1
#guard res (un "sqrt" "double" "2.000000e+00") == toString 0x3FF6A09E667F3BCD
#guard res (un "sqrt" "double" "4.000000e+00") == toString 0x4000000000000000
-- Infinities pass through; NaN of a negative infinity's root.
#guard res (un "floor" "double" "0x7FF0000000000000") == toString 0x7FF0000000000000
#guard res (un "ceil" "double" "0xFFF0000000000000") == toString 0xFFF0000000000000
#guard res (un "trunc" "double" "0x7FF0000000000000") == toString 0x7FF0000000000000
#guard res (un "round" "double" "0xFFF0000000000000") == toString 0xFFF0000000000000
#guard res (un "roundeven" "double" "0x7FF0000000000000") == toString 0x7FF0000000000000
#guard res (un "rint" "double" "0xFFF0000000000000") == toString 0xFFF0000000000000
#guard res (un "nearbyint" "double" "0x7FF0000000000000") == toString 0x7FF0000000000000
#guard res (un "sqrt" "double" "0x7FF0000000000000") == toString 0x7FF0000000000000
#guard res (un "sqrt" "double" "0xFFF0000000000000") == toString 0x7FF8000000000000
-- A signalling NaN operand with payload 1: the oracle walks LangRef's candidates, either sign with
-- the preferred NaN, the quieted payload or the operand's quiet bit and payload unchanged, and no
-- extra payload on x86 (`LangRef c46feed:4372-4385`).
#guard (List.range 6).map (fun k => res (un "floor" "double" "0x7FF0000000000001")
    (o := { Orc.zero with int := fun _ => k })) ==
  [0x7FF8000000000000, 0xFFF8000000000000, 0x7FF8000000000001, 0xFFF8000000000001,
   0x7FF0000000000001, 0xFFF0000000000001].map toString
-- float: the same cases.
#guard res (un "floor" "float" "-5.000000e-01") == toString 0xBF800000
#guard res (un "floor" "float" "-0.000000e+00") == toString 0x80000000
#guard res (un "ceil" "float" "-5.000000e-01") == toString 0x80000000
#guard res (un "trunc" "float" "-1.500000e+00") == toString 0xBF800000
#guard res (un "round" "float" "2.500000e+00") == toString 0x40400000
#guard res (un "round" "float" "-2.500000e+00") == toString 0xC0400000
#guard res (un "roundeven" "float" "2.500000e+00") == toString 0x40000000
#guard res (un "rint" "float" "2.500000e+00") == toString 0x40000000
#guard res (un "nearbyint" "float" "2.500000e+00") == toString 0x40000000
#guard res (un "sqrt" "float" "-0.000000e+00") == toString 0x80000000
#guard res (un "sqrt" "float" "-1.000000e+00") == toString 0x7FC00000
#guard res (un "sqrt" "float" "2.000000e+00") == toString 0x3FB504F3
#guard res (un "floor" "float" "0x7FF0000000000000") == toString 0x7F800000
#guard res (un "sqrt" "float" "0x7FF0000000000000") == toString 0x7F800000
#guard res (un "ceil" "float" "0xFFF0000000000000") == toString 0xFF800000
-- half and fp128 have arithmetic too.
#guard res (un "floor" "half" "-5.000000e-01") == toString 0xBC00
#guard res (un "ceil" "half" "-5.000000e-01") == toString 0x8000
#guard res (un "sqrt" "fp128" "0xL00000000000000004000000000000000") ==
  toString 0x3FFF6A09E667F3BCC908B2FB1366EA95
-- A poison operand gives poison.
#guard res (un "floor" "double" "poison") == "poison"
#guard res (un "sqrt" "float" "poison") == "poison"
#guard res (un "rint" "double" "poison") == "poison"
-- Vectors and x86_fp80: `unsupported` when the call runs (the declarations are valid IR).
#guard res (un "floor" "<2 x double>" "zeroinitializer") == "unsupported"
#guard res (un "sqrt" "<2 x double>" "zeroinitializer") == "unsupported"
#guard res (un "floor" "x86_fp80" "0xK3FFF8000000000000000") == "unsupported"
#guard res (un "sqrt" "x86_fp80" "0xK3FFF8000000000000000") == "unsupported"
-- Lean's `Float.floor`/`Float.sqrt` at -O1 and above: the libm externs become intrinsics.
#guard res "
define i32 @main() {
  %f = call double @llvm.floor.f64(double 2.750000e+00)
  %s = call double @llvm.sqrt.f64(double %f)
  %c = fcmp oeq double %s, 0x3FF6A09E667F3BCD
  %r = zext i1 %c to i32
  ret i32 %r
}
declare double @llvm.floor.f64(double)
declare double @llvm.sqrt.f64(double)" == "1"
-- The signature is checked: an integer operand is not a `llvm.sqrt`.
#guard rejects "
define i32 @main() {
  %r = call i32 @llvm.sqrt.i32(i32 4)
  ret i32 %r
}
declare i32 @llvm.sqrt.i32(i32)" "a type its intrinsic does not have"

/-! ## `llvm.ucmp` and `llvm.scmp` -/

/-- `ucmp(7, 3) + 1`. Native: exits 2. -/
def ucmpRepro : String := "
define i32 @main() {
  %c = call i32 @llvm.ucmp.i32.i64(i64 7, i64 3)
  %r = add i32 %c, 1
  ret i32 %r
}
declare i32 @llvm.ucmp.i32.i64(i64, i64)"

#guard res ucmpRepro == "2"

/-- `@main` returning `llvm.<name>` (`ucmp` or `scmp`) of `a` and `b` at operand type `t`, into
the result type `r`. -/
def cmp (name r t a b : String) : String := s!"
define {r} @main() \{
  %r = call {r} @llvm.{name}.{r}.{t}({t} {a}, {t} {b})
  ret {r} %r
}
declare {r} @llvm.{name}.{r}.{t}({t}, {t})"

-- Equal, less, greater: 0, -1, 1.
#guard res (cmp "ucmp" "i8" "i32" "5" "5") == "0"
#guard res (cmp "ucmp" "i8" "i32" "3" "5") == toString 0xFF
#guard res (cmp "ucmp" "i8" "i32" "5" "3") == "1"
#guard res (cmp "scmp" "i8" "i32" "5" "5") == "0"
#guard res (cmp "scmp" "i8" "i32" "-5" "3") == toString 0xFF
#guard res (cmp "scmp" "i8" "i32" "3" "-5") == "1"
-- Signed and unsigned disagree on -1 versus 1.
#guard res (cmp "ucmp" "i32" "i8" "-1" "1") == "1"
#guard res (cmp "scmp" "i32" "i8" "-1" "1") == toString 0xFFFFFFFF
#guard res (cmp "ucmp" "i32" "i8" "1" "-1") == toString 0xFFFFFFFF
#guard res (cmp "scmp" "i32" "i8" "1" "-1") == "1"
-- The narrowest result, `i2`, and a wide operand.
#guard res (cmp "scmp" "i2" "i64" "-9223372036854775808" "9223372036854775807") == "3"
#guard res (cmp "ucmp" "i2" "i64" "-9223372036854775808" "9223372036854775807") == "1"
#guard res (cmp "ucmp" "i2" "i1" "1" "0") == "1"
#guard res (cmp "scmp" "i2" "i1" "1" "0") == "3"
-- A poison operand gives poison.
#guard res (cmp "ucmp" "i8" "i32" "poison" "1") == "poison"
#guard res (cmp "scmp" "i8" "i32" "1" "poison") == "poison"
-- A result narrower than `i2` is not a `ucmp` signature.
#guard rejects (cmp "ucmp" "i1" "i32" "1" "2") "a type its intrinsic does not have"
-- Vectors, lane-wise: lanes `(1, 3)`, `(5, 5)`, `(-1, 0)` give `-1`, `0`, `1` unsigned.
#guard res "
define i8 @main() {
  %v = call <3 x i8> @llvm.ucmp.v3i8.v3i32(<3 x i32> <i32 1, i32 5, i32 -1>, \
    <3 x i32> <i32 3, i32 5, i32 0>)
  %a = extractelement <3 x i8> %v, i32 0
  %b = extractelement <3 x i8> %v, i32 1
  %c = extractelement <3 x i8> %v, i32 2
  %ab = shl i8 %b, 2
  %abc = shl i8 %c, 4
  %r0 = xor i8 %a, %ab
  %r = xor i8 %r0, %abc
  ret i8 %r
}
declare <3 x i8> @llvm.ucmp.v3i8.v3i32(<3 x i32>, <3 x i32>)" == toString (0xFF ^^^ (1 <<< 4))

end LLVM2Lean.Tests.IR.Sem.LeanOutputIntrinsics
