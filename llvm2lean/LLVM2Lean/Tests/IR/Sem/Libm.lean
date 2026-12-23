import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Sem.Run

/-!
# The `<math.h>` built-ins and the `llvm.minnum` family

* The `<math.h>` built-ins (`IR/Sem/Libc.lean`, `LibmFn`), end to end: `floor`, `ceil`, `trunc`,
  `round`, `roundeven`, `rint`, `nearbyint`, `fabs`, `copysign` and `sqrt`, at `double` and
  `float`, with C's results (C17 7.12, F.10: IEEE 754's), each of which glibc gives (a native
  run of the same calls); a negative `sqrt`, `unsupported`; the declarations that are not
  built-ins; the attribute checks; the function's floating-point scope.
* The minimum and maximum intrinsics (`FMinMax`, `FP.minMax`): their rules against the side
  library's tests (`FVM/Tests/IEEEFloat/MinMax.lean`); every result llubi 23.1.3 printed for the
  scalar calls of the corpus module `corpus/stage1/expanded/intr_fp_minmax.ll` (its `CHECK` lines,
  at `float`) is a candidate; end to end at `double`, with the choices at the zero oracle and at an
  oracle answering 1.

The expected bits are IEEE 754's; NaN candidates follow LangRef (`LangRef c46feed:4373-4388`).
-/

namespace LLVM2Lean.Tests.IR.Sem.Libm

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-- The oracle that answers 1 to every internal choice. -/
def orc1 : Orc := { Orc.zero with int := fun _ => 1 }

/-- The oracle that answers 2 to every internal choice. -/
def orc2 : Orc := { Orc.zero with int := fun _ => 2 }

/-- Parse, elaborate, check and run `@main` with no arguments. -/
def runMain (src : String) (o : Orc := Orc.zero) : Except String (Except Outcome Ret) := do
  let m ← elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == "main") | throw "no function main"
  match runAt {} m f [] o with
  | .ret _ (r, _) => return r
  | .div _ => throw "diverges"

/-- The result of `@main`: its bits as a number, `poison`, `ub`, `unsupported`, or how the run
ended. -/
def res (src : String) (o : Orc := Orc.zero) : String :=
  match runMain src o with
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

/-- The bits of a `double` or `float` (`x.toNat`, as `res` prints them). -/
def b (x : Nat) : String := toString x

/-! ## The `<math.h>` built-ins -/

/-- `@main` (attributes `attrs`) returning the C function `name` of the literal `x` at type `t`,
declared with the attributes `dattrs`. -/
def lib (name t x : String) (attrs dattrs : String := "") : String := s!"
declare {t} @{name}({t}) {dattrs}
define {t} @main() {attrs} \{
  %r = call {t} @{name}({t} {x})
  ret {t} %r
}"

/-- `@main` returning the two-argument C function `name` of `x` and `y` at type `t`. -/
def lib2 (name t x y : String) : String := s!"
declare {t} @{name}({t}, {t})
define {t} @main() \{
  %r = call {t} @{name}({t} {x}, {t} {y})
  ret {t} %r
}"

-- The declarations are built-ins: by name and C prototype (`Decl.builtin?`).
#guard Libc.Fn.ofName? "floor" == some (.math (.toIntegral .floor) .double)
#guard Libc.Fn.ofName? "nearbyintf" == some (.math .nearbyint .float)
#guard Libc.Fn.ofName? "copysign" == some (.math .copysign .double)
#guard Libc.Fn.ofName? "floorl" == none
#guard Libc.Fn.ofName? "sin" == none
#guard (Libc.Fn.math .copysign .float).ty == ⟨[.fp .float, .fp .float], .fp .float, false⟩

-- `floor` (C17 7.12.9.2): toward −∞; a zero keeps its sign.
#guard res (lib "floor" "double" "-5.000000e-01") == b 0xBFF0000000000000
#guard res (lib "floor" "double" "-0.000000e+00") == b 0x8000000000000000
#guard res (lib "floor" "double" "2.500000e+00") == b 0x4000000000000000
#guard res (lib "floorf" "float" "-5.000000e-01") == b 0xBF800000
-- `ceil` (7.12.9.1): toward +∞; `ceil(-0.5)` is `-0`.
#guard res (lib "ceil" "double" "-5.000000e-01") == b 0x8000000000000000
#guard res (lib "ceil" "double" "5.000000e-01") == b 0x3FF0000000000000
#guard res (lib "ceilf" "float" "-5.000000e-01") == b 0x80000000
-- `trunc` (7.12.9.8): toward zero.
#guard res (lib "trunc" "double" "0xBFFB333333333333") == b 0xBFF0000000000000
#guard res (lib "truncf" "float" "-1.500000e+00") == b 0xBF800000
-- `round` (7.12.9.6): to nearest, ties away from zero.
#guard res (lib "round" "double" "2.500000e+00") == b 0x4008000000000000
#guard res (lib "round" "double" "-2.500000e+00") == b 0xC008000000000000
#guard res (lib "roundf" "float" "-2.500000e+00") == b 0xC0400000
-- `roundeven` (C23 7.12.9.8): to nearest, ties to even.
#guard res (lib "roundeven" "double" "2.500000e+00") == b 0x4000000000000000
#guard res (lib "roundeven" "double" "3.500000e+00") == b 0x4010000000000000
#guard res (lib "roundeven" "double" "-5.000000e-01") == b 0x8000000000000000
#guard res (lib "roundevenf" "float" "2.500000e+00") == b 0x40000000
-- `rint` and `nearbyint` (7.12.9.4, 7.12.9.3): the default environment's direction, to nearest
-- with ties to even.
#guard res (lib "rint" "double" "2.500000e+00") == b 0x4000000000000000
#guard res (lib "nearbyint" "double" "3.500000e+00") == b 0x4010000000000000
#guard res (lib "rintf" "float" "2.500000e+00") == b 0x40000000
#guard res (lib "nearbyintf" "float" "-1.500000e+00") == b 0xC0000000
-- `fabs` and `copysign` (7.12.7.2, 7.12.11.1): the sign bit only, a NaN's payload kept.
#guard res (lib "fabs" "double" "-2.000000e+00") == b 0x4000000000000000
#guard res (lib "fabs" "double" "0xFFF0000000000001") == b 0x7FF0000000000001
#guard res (lib "fabsf" "float" "-2.000000e+00") == b 0x40000000
#guard res (lib2 "copysign" "double" "1.000000e+00" "-0.000000e+00") == b 0xBFF0000000000000
#guard res (lib2 "copysignf" "float" "-2.000000e+00" "1.000000e+00") == b 0x40000000
-- `sqrt` (7.12.7.5): IEEE's square root; `-0` is `-0`, `+∞` is `+∞`.
#guard res (lib "sqrt" "double" "4.000000e+00") == b 0x4000000000000000
#guard res (lib "sqrt" "double" "2.000000e+00") == b 0x3FF6A09E667F3BCD
#guard res (lib "sqrt" "double" "-0.000000e+00") == b 0x8000000000000000
#guard res (lib "sqrt" "double" "0x7FF0000000000000") == b 0x7FF0000000000000
#guard res (lib "sqrtf" "float" "2.000000e+00") == b 0x3FB504F3
-- A negative `sqrt` is a domain error, which sets `errno`: `unsupported`. `-∞` and a negative
-- subnormal are below zero; a NaN with its sign bit set is not.
#guard res (lib "sqrt" "double" "-1.000000e+00") == "unsupported"
#guard res (lib "sqrt" "double" "0xFFF0000000000000") == "unsupported"
#guard res (lib "sqrt" "double" "0x8000000000000001") == "unsupported"
#guard res (lib "sqrtf" "float" "-2.000000e+00") == "unsupported"
#guard res (lib "sqrt" "double" "0xFFF8000000000000") == b 0x7FF8000000000000

-- A NaN result is one of LangRef's NaNs: the preferred NaN at the zero oracle, its negation at an
-- oracle answering 1 (`nanCands`: the preferred NaN, its negation, then the operand's payload).
#guard res (lib "floor" "double" "0x7FF0000000000001") == b 0x7FF8000000000000
#guard res (lib "sqrt" "double" "0x7FF0000000000001") == b 0x7FF8000000000000
#guard res (lib "floor" "double" "0x7FF0000000000001") orc1 == b 0xFFF8000000000000
-- glibc's results (the operand quieted) are candidates: at an oracle answering 2.
#guard res (lib "floor" "double" "0x7FF0000000000001") orc2 == b 0x7FF8000000000001
#guard res (lib "sqrt" "double" "0x7FF0000000000001") orc2 == b 0x7FF8000000000001

-- A poison argument is UB, as for every built-in (Clang marks the parameter `noundef`).
#guard res (lib "floor" "double" "poison") == "ub"
#guard res (lib2 "copysign" "double" "1.000000e+00" "poison") == "ub"
-- The built-ins access no memory: a `memory(none)` caller may call them (`Fn.effects`), and a
-- declaration that says `memory(none)` is true.
#guard res (lib "floor" "double" "2.500000e+00" "memory(none)" "memory(none)") ==
  b 0x4000000000000000
-- A false claim on the declaration is UB: `noreturn` on a function that returns.
#guard res (lib "floor" "double" "2.500000e+00" "" "noreturn") == "ub"

-- Not built-ins, so standard-library names without built-in semantics: `unsupported`. Another
-- prototype (`floor` at `float`), `long double` (`floorl`), a transcendental function (`sin`,
-- not rounded exactly by libm).
#guard res (lib "floor" "float" "2.500000e+00") == "unsupported"
#guard res (lib "floorl" "x86_fp80" "0xK3FFF8000000000000000") == "unsupported"
#guard res (lib "sin" "double" "0.000000e+00") == "unsupported"

-- A call of a built-in is floating-point math for the function's scope (`callsLibm`,
-- `checkFpScope`): a denormal mode other than IEEE, or `strictfp`, is rejected, as for the
-- intrinsics LLVM may put in its place.
#guard rejects (lib "floor" "double" "2.500000e+00" "denormal_fpenv(preservesign)")
  "unsupported denormal_fpenv(preservesign)"
#guard rejects (lib "sqrtf" "float" "2.500000e+00" "strictfp") "unsupported strictfp"
#guard res (lib "floor" "double" "2.500000e+00" "denormal_fpenv(ieee)") == b 0x4000000000000000

/-- `@main` (attributes `attrs`) calling `floor` through a pointer, `double (*p)(double) = floor;
p(2.5)`. -/
def libPtr (attrs : String) : String := s!"
declare double @floor(double)
define double @main() {attrs} \{
  %a = alloca ptr
  store ptr @floor, ptr %a
  %p = load ptr, ptr %a
  %r = call double %p(double 2.500000e+00)
  ret double %r
}"

-- Through a pointer the front end does not see the callee: the built-in reads the calling
-- function's environment, which the call carries (`FnAttrs.fpEnvNonDefault`), when it runs
-- (`Libc.prelude`).
#guard res (libPtr "denormal_fpenv(preservesign)") == "unsupported"
#guard res (libPtr "strictfp") == "unsupported"
#guard res (libPtr "\"denormal-fp-math\"=\"preserve-sign,preserve-sign\"") == "unsupported"
#guard res (libPtr "denormal_fpenv(ieee)") == b 0x4000000000000000
#guard res (libPtr "") == b 0x4000000000000000

/-! ## The minimum and maximum intrinsics -/

/-! ### The rules -/

-- LangRef's rules, as the side library's tests state them (`llvmNum`, `llvmNumber`, `llvmProp` of
-- `FVM/Tests/IEEEFloat/MinMax.lean`, without `nsz`).
example : FMinMax.rule .minnum = { propagate := false, sNaN := .either, zeroEither := false } :=
  rfl
example : FMinMax.rule .maximumnum = { propagate := false, sNaN := .asQuiet, zeroEither := false } :=
  rfl
example : FMinMax.rule .minimum = { propagate := true, zeroEither := false } := rfl

-- `llvm.minnum` can be refined into `llvm.minimumnum` (`LangRef c46feed:18019-18020`).
example (x y : BitVec FTy.double.width) :
    FP.minMax .minimumnum .preferred .double x y ⊆ FP.minMax .minnum .preferred .double x y :=
  (FP.minMax_num_subset .preferred .double x y).1

/-! ### Against llubi

`corpus/stage1/expanded/intr_fp_minmax.ll`: `float` operands `1.0` (`0x3F800000`), `2.0`
(`0x40000000`), `-0.0`, `+0.0`, `+nan(0x42)` (`0x7FC00042`) and `+snan(0x42)` (`0x7F800042`).
llubi chooses among the allowed results at random (its NaNs, and the signalling NaN of
`llvm.minnum`), so each result it printed must be a candidate. -/

/-- Whether llubi's result `r` of `k x y` at `float` is a candidate (`FP.minMax`). -/
def llubiOk (k : FMinMax) (x y r : BitVec 32) : Bool :=
  (FP.minMax k .preferred .float x y).contains r

#guard llubiOk .maxnum 0x3F800000#32 0x40000000#32 0x40000000#32
#guard llubiOk .maxnum 0x80000000#32 0x00000000#32 0x00000000#32
#guard llubiOk .maxnum 0x7FC00042#32 0x40000000#32 0x40000000#32
#guard llubiOk .maxnum 0x40000000#32 0x7FC00042#32 0x40000000#32
#guard llubiOk .maxnum 0x7F800042#32 0x40000000#32 0xFFC00042#32
#guard llubiOk .maxnum 0x40000000#32 0x7F800042#32 0x7F800042#32
#guard llubiOk .minnum 0x3F800000#32 0x40000000#32 0x3F800000#32
#guard llubiOk .minnum 0x80000000#32 0x00000000#32 0x80000000#32
#guard llubiOk .minnum 0x7FC00042#32 0x40000000#32 0x40000000#32
#guard llubiOk .minnum 0x40000000#32 0x7FC00042#32 0x40000000#32
#guard llubiOk .minnum 0x7F800042#32 0x40000000#32 0x40000000#32
#guard llubiOk .minnum 0x40000000#32 0x7F800042#32 0x7F800042#32
#guard llubiOk .maximum 0x3F800000#32 0x40000000#32 0x40000000#32
#guard llubiOk .maximum 0x80000000#32 0x00000000#32 0x00000000#32
#guard llubiOk .maximum 0x7FC00042#32 0x40000000#32 0xFFC00000#32
#guard llubiOk .maximum 0x40000000#32 0x7FC00042#32 0x7FC00000#32
#guard llubiOk .maximum 0x7F800042#32 0x40000000#32 0x7F800042#32
#guard llubiOk .maximum 0x40000000#32 0x7F800042#32 0xFF800042#32
#guard llubiOk .minimum 0x3F800000#32 0x40000000#32 0x3F800000#32
#guard llubiOk .minimum 0x80000000#32 0x00000000#32 0x80000000#32
#guard llubiOk .minimum 0x7FC00042#32 0x40000000#32 0xFFC00042#32
#guard llubiOk .minimum 0x40000000#32 0x7FC00042#32 0x7FC00000#32
#guard llubiOk .minimum 0x7F800042#32 0x40000000#32 0x7FC00042#32
#guard llubiOk .minimum 0x40000000#32 0x7F800042#32 0x7FC00000#32
#guard llubiOk .maximumnum 0x3F800000#32 0x40000000#32 0x40000000#32
#guard llubiOk .maximumnum 0x80000000#32 0x00000000#32 0x00000000#32
#guard llubiOk .maximumnum 0x7FC00042#32 0x40000000#32 0x40000000#32
#guard llubiOk .maximumnum 0x40000000#32 0x7FC00042#32 0x40000000#32
#guard llubiOk .maximumnum 0x7F800042#32 0x40000000#32 0x40000000#32
#guard llubiOk .maximumnum 0x40000000#32 0x7F800042#32 0x40000000#32
#guard llubiOk .minimumnum 0x3F800000#32 0x40000000#32 0x3F800000#32
#guard llubiOk .minimumnum 0x80000000#32 0x00000000#32 0x80000000#32
#guard llubiOk .minimumnum 0x7FC00042#32 0x40000000#32 0x40000000#32
#guard llubiOk .minimumnum 0x40000000#32 0x7FC00042#32 0x40000000#32
#guard llubiOk .minimumnum 0x7F800042#32 0x40000000#32 0x40000000#32
#guard llubiOk .minimumnum 0x40000000#32 0x7F800042#32 0x40000000#32

-- Where LangRef leaves no choice, the candidates are exactly one result.
#guard FP.minMax .minimumnum .preferred .float 0x7F800042#32 0x40000000#32 == [0x40000000#32]
#guard FP.minMax .minimum .preferred .float 0x80000000#32 0x00000000#32 == [0x80000000#32]
-- `llvm.minnum` of `-0` and `+0` in the value layer: `-0` alone, LangRef's order, which x86-64
-- follows (docs: readings of LangRef, "Signed zeros in llvm.minnum and llvm.maxnum");
-- `llvm.maxnum`'s, `+0` alone, in both orders.
#guard FP.minMax .minnum .preferred .float 0x00000000#32 0x80000000#32 == [0x80000000#32]
#guard FP.minMax .minnum .preferred .float 0x80000000#32 0x00000000#32 == [0x80000000#32]
#guard FP.minMax .maxnum .preferred .float 0x00000000#32 0x80000000#32 == [0x00000000#32]
#guard FP.minMax .maxnum .preferred .float 0x80000000#32 0x00000000#32 == [0x00000000#32]

/-! ### End to end -/

/-- `@main` returning `llvm.<name>.f64` of `x` and `y`. -/
def mm (name x y : String) (t : String := "double") (sfx : String := "f64") : String := s!"
define {t} @main() \{
  %r = call {t} @llvm.{name}.{sfx}({t} {x}, {t} {y})
  ret {t} %r
}
declare {t} @llvm.{name}.{sfx}({t}, {t})"

#guard res (mm "maxnum" "1.000000e+00" "2.000000e+00") == b 0x4000000000000000
#guard res (mm "minimumnum" "1.000000e+00" "2.000000e+00") == b 0x3FF0000000000000
-- `llvm.minnum` and `llvm.maxnum` of `-0` and `+0`: `-0` is below `+0` (LangRef c46feed:18001-18002),
-- as LLVM 23.1.6's constant folding and llubi order them (`corpus/stage0/coverage/minmax_zeros.ll`);
-- its native x86-64 code does not (`corpus/llvm-readings/c61-minmax-zeros.ll`), and the semantics
-- follows the text (the rule's step 1), whatever the oracle (it was
-- `unsupported`; docs: readings of LangRef, "Signed zeros in llvm.minnum and llvm.maxnum"). Two
-- zeros of one sign are defined.
#guard res (mm "minnum" "-0.000000e+00" "0.000000e+00") == b 0x8000000000000000
#guard res (mm "minnum" "0.000000e+00" "-0.000000e+00") == b 0x8000000000000000
#guard res (mm "minnum" "0.000000e+00" "-0.000000e+00") orc1 == b 0x8000000000000000
#guard res (mm "maxnum" "0.000000e+00" "-0.000000e+00") == b 0x0000000000000000
#guard res (mm "maxnum" "-0.000000e+00" "0.000000e+00") orc1 == b 0x0000000000000000
#guard res (mm "maxnum" "-0.000000e+00" "0.000000e+00" "float" "f32") == b 0x00000000
#guard res (mm "minnum" "-0.000000e+00" "-0.000000e+00") == b 0x8000000000000000
#guard res (mm "minimum" "-0.000000e+00" "0.000000e+00") == b 0x8000000000000000
-- `llvm.minimum` orders them: `-0` whatever the oracle.
#guard res (mm "minimum" "-0.000000e+00" "0.000000e+00") orc1 == b 0x8000000000000000
-- A quiet NaN: ignored by `llvm.maxnum`, propagated by `llvm.maximum`.
#guard res (mm "maxnum" "0x7FF8000000000042" "2.000000e+00") == b 0x4000000000000000
#guard res (mm "maximum" "0x7FF8000000000042" "2.000000e+00") == b 0x7FF8000000000000
-- A signalling NaN: `llvm.minnum` gives the number or a NaN, `llvm.minimumnum` the number.
#guard res (mm "minnum" "0x7FF0000000000042" "2.000000e+00") == b 0x4000000000000000
#guard res (mm "minnum" "0x7FF0000000000042" "2.000000e+00") orc1 == b 0x7FF8000000000000
#guard res (mm "minimumnum" "0x7FF0000000000042" "2.000000e+00") orc1 == b 0x4000000000000000
-- At `float`.
#guard res (mm "maximum" "1.000000e+00" "2.000000e+00" "float" "f32") == b 0x40000000
-- Poison propagates.
#guard res (mm "maxnum" "poison" "2.000000e+00") == "poison"
#guard res (mm "minimum" "1.000000e+00" "poison") == "poison"
-- Vectors and `x86_fp80` are `unsupported`.
#guard res "
define <2 x double> @main() {
  %r = call <2 x double> @llvm.maxnum.v2f64(<2 x double> zeroinitializer, <2 x double> zeroinitializer)
  ret <2 x double> %r
}
declare <2 x double> @llvm.maxnum.v2f64(<2 x double>, <2 x double>)" == "unsupported"
#guard res (mm "minnum" "0xK3FFF8000000000000000" "0xK3FFF8000000000000000" "x86_fp80" "f80") ==
  "unsupported"
-- A declaration whose name is not its type's mangling, a call at another type: rejected.
#guard rejects "
define double @main() {
  %r = call double @llvm.minnum.f32(double 1.0, double 2.0)
  ret double %r
}
declare double @llvm.minnum.f32(double, double)" "AutoUpgrade"
-- Floating-point math for the function's scope (`instFpMath`).
#guard rejects ((mm "maximumnum" "1.000000e+00" "2.000000e+00").replace "@main() {"
  "@main() strictfp {") "unsupported strictfp"

end LLVM2Lean.Tests.IR.Sem.Libm
