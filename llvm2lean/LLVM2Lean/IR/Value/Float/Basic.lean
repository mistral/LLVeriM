import FVM.Libraries.IEEEFloat
import LLVM2Lean.IR.Value.Float.Ops

/-!
# Floating-point values: formats, the codec and the operations

(docs: floating point, "Operations and rounding")

A floating-point value is its bits, `BitVec f.width` for `f : FTy`, an encoding of the side
library `FVM.IEEEFloat` at the format `f.fmt`. The operations are the library's, in LLVM's default
floating-point environment: rounding to nearest with ties to even, no exception flags
(`LangRef c46feed:4340-4343`). They compute on Lean core's `UnpackedFloat`
(`Init/Data/Float/Model/`); a result that is a NaN is the set of NaNs LangRef allows
(`LangRef c46feed:4373-4388`), as a non-empty list of candidates (`FP.Res`), which the instruction
step resolves with an internal choice (docs: floating point, "Floating-point results as choices").
LangRef's NaN rules and `APFloat`'s NaNs are this file's: the library leaves the NaN of a NaN result
to its user (`FVM.IEEEFloat.NaNPolicy`).

* Formats: `FTy.fmt` gives each format as the library's (`FVM.IEEEFloat.binary16` …); `FTy.arith`
  says where the operations compute (every format with an implicit bit: `x86_fp80` is not one).
* Bit operations: `fneg`, `fabs`, `copysign` touch the sign bit only; the classes (`isNaN`,
  `isInf`, `isZero`, …, `isClass` for LangRef's 10-bit test mask) read the fields. They are the
  library's (`FVM.IEEEFloat.neg` …, `FVM.IEEEFloat.classify`) at `f.fmt`.
* Math operations, each returning `Res`: `FBinOp.bits` (`fadd` … `frem`), `fma`, `sqrt`,
  `roundInt` (the round-to-integral intrinsics), `fpcast` (`fpext`, `fptrunc`); and `minMax`
  (the minimum and maximum intrinsics, `FMinMax`), which returns its candidates.
* Exact operations: `FCmpPred.bits` (`fcmp`), `itofp` (`uitofp`, `sitofp`), and `fptoi`
  (`fptoui`, `fptosi`), which is `none` where LangRef makes the result poison.
-/

namespace LLVM2Lean.IR

open Float.Model

namespace FTy

/-- Whether the operations of `IR.FP` compute at this format: every format with an implicit bit
(`half`, `bfloat`, `float`, `double`, `fp128`). `x86_fp80` stores its integer bit, which Lean
core's model does not describe; callers reject its arithmetic before calling (docs: floating point,
"Operations and rounding"). -/
def arith : FTy → Bool
  | .x86_fp80 => false
  | _ => true

/-- Each format as the library's (`FVM.IEEEFloat.Format`). `x86_fp80` gets a placeholder of its total
width (64 fraction bits, its integer bit counted among them), so that the operations are total;
their results there are not its semantics (`FTy.arith`). -/
def fmt : FTy → Format
  | .half => FVM.IEEEFloat.binary16
  | .bfloat => FVM.IEEEFloat.bfloat16
  | .float => FVM.IEEEFloat.binary32
  | .double => FVM.IEEEFloat.binary64
  | .x86_fp80 => { mantissaBitsWithoutImplicit := 64, exponentBits := 15 }
  | .fp128 => FVM.IEEEFloat.binary128

theorem numBits_fmt (f : FTy) : f.fmt.numBits = f.width := by cases f <;> rfl

/-- The number of stored fraction bits; the highest is a NaN's quiet bit. -/
abbrev fracBits (f : FTy) : Nat := f.fmt.mantissaBitsWithoutImplicit

/-- The number of exponent bits. -/
abbrev expBits (f : FTy) : Nat := f.fmt.exponentBits

end FTy

/-- The library's rounding mode of a round-to-integral intrinsic: `floor` toward −∞, `ceil`
toward +∞, `trunc` toward zero, `round` to nearest with ties away from zero, `roundeven` to
nearest with ties to even. -/
def FRound.toRM : FRound → FVM.IEEEFloat.RoundingMode
  | .floor => .rdn
  | .ceil => .rup
  | .trunc => .rtz
  | .round => .rna
  | .roundeven => .rne

namespace FP

open Float.Model.UnpackedFloat (Sign)

variable {w : Nat}

/-! ## Codec and fields -/

/-- The bits as an encoding of `f.fmt` (the same bits). -/
def core (f : FTy) (x : BitVec f.width) : FVM.IEEEFloat.Bits f.fmt := x.cast f.numBits_fmt.symm

/-- The value of the bits (`FVM.IEEEFloat.unpack`). -/
def unpack (f : FTy) (x : BitVec f.width) : UnpackedFloat := FVM.IEEEFloat.unpack f.fmt (core f x)

/-- The bits of a value of `f` rounded for `f.fmt` (`FVM.IEEEFloat.pack`: a NaN is the preferred
NaN). -/
def pack (f : FTy) (u : UnpackedFloat) : BitVec f.width :=
  (FVM.IEEEFloat.pack f.fmt u).cast f.numBits_fmt

/-- The biased exponent field. -/
def expField (f : FTy) (x : BitVec f.width) : BitVec f.expBits :=
  FVM.IEEEFloat.expField f.fmt (core f x)

/-- The stored fraction field (a NaN's quiet bit and payload). -/
def fracField (f : FTy) (x : BitVec f.width) : BitVec f.fracBits :=
  FVM.IEEEFloat.fracField f.fmt (core f x)

/-- The sign bit, the top bit of every format. -/
def signMask (w : Nat) : BitVec w := FVM.IEEEFloat.signMask w

/-- The quiet bit of a NaN, the highest stored fraction bit (`LangRef c46feed:4357-4361`), for a
format with `f.arith`: on `x86_fp80` this is the integer bit (`FTy.fmt`). -/
def quietMask (f : FTy) : BitVec f.width := (FVM.IEEEFloat.quietMask f.fmt).cast f.numBits_fmt

/-- The positive quiet NaN with an all-zero payload, LangRef's "preferred NaN"
(`LangRef c46feed:4378`): the library's canonical NaN, core's `packedNaN`. -/
def preferredNaN (f : FTy) : BitVec f.width := (FVM.IEEEFloat.canonicalNaN f.fmt).cast f.numBits_fmt

/-! ## Classes

The class functions read the fields of `FTy.fmt`, so, like the operations, they hold only for the
formats with `f.arith`. `x86_fp80`'s placeholder counts its explicit integer bit as the top
fraction bit: there `+∞` reads as a quiet NaN and a signalling NaN as quiet. No caller reaches
them on `x86_fp80`: the front end rejects `nofpclass` on it, and the step rejects its arithmetic,
`fcmp`, conversions and the value flags of its `fneg` (`FTy.arith`). -/

/-- A NaN: exponent all ones, fraction non-zero. -/
def isNaN (f : FTy) (x : BitVec f.width) : Bool := FVM.IEEEFloat.isNaN f.fmt (core f x)
/-- `+∞` or `−∞`: exponent all ones, fraction zero. -/
def isInf (f : FTy) (x : BitVec f.width) : Bool := FVM.IEEEFloat.isInf f.fmt (core f x)
/-- `+0` or `−0`. -/
def isZero (f : FTy) (x : BitVec f.width) : Bool := FVM.IEEEFloat.isZero f.fmt (core f x)
/-- A subnormal: exponent zero, fraction non-zero. -/
def isSubnormal (f : FTy) (x : BitVec f.width) : Bool := FVM.IEEEFloat.isSubnormal f.fmt (core f x)
/-- A normal number: exponent neither zero nor all ones. -/
def isNormal (f : FTy) (x : BitVec f.width) : Bool := FVM.IEEEFloat.isNormal f.fmt (core f x)

/-- A NaN with its quiet bit clear (`LangRef c46feed:4357-4361`). -/
def isSNaN (f : FTy) (x : BitVec f.width) : Bool := FVM.IEEEFloat.isSignaling f.fmt (core f x)

/-- The class of a value as its bit in LangRef's 10-bit test mask (`llvm.is.fpclass`,
`nofpclass`, `LangRef c46feed:1772-1791`): 0 signalling NaN, 1 quiet NaN, 2 −∞, 3 negative normal,
4 negative subnormal, 5 −0, 6 +0, 7 positive subnormal, 8 positive normal, 9 +∞. LangRef's bits
follow IEEE 754-2019 §5.7.2's list of classes, so this is the library's `Class.idx`. -/
def classIdx (f : FTy) (x : BitVec f.width) : Fin 10 :=
  (FVM.IEEEFloat.classify f.fmt (core f x)).idx

/-- Whether the value is in a class of the test mask. -/
def isClass (mask : BitVec 10) (f : FTy) (x : BitVec f.width) : Bool := mask.getLsbD (classIdx f x)

/-! ## Bit operations

`fneg`, `llvm.fabs` and `llvm.copysign` are not floating-point math operations: they change the
sign bit only, NaNs included (`LangRef c46feed:4366-4370`). -/

/-- `fneg`: the sign bit flipped (`FVM.IEEEFloat.neg`). -/
def fneg (x : BitVec w) : BitVec w := FVM.IEEEFloat.neg x
/-- `llvm.fabs`: the sign bit cleared (`FVM.IEEEFloat.abs`). -/
def fabs (x : BitVec w) : BitVec w := FVM.IEEEFloat.abs x
/-- `llvm.copysign`: the bits of `x` with the sign bit of `y` (`FVM.IEEEFloat.copySign`). -/
def copysign (x y : BitVec w) : BitVec w := FVM.IEEEFloat.copySign x y

theorem fneg_fneg (x : BitVec w) : fneg (fneg x) = x := FVM.IEEEFloat.neg_neg x

/-! ## Results and NaN candidates -/

/-- The result of a floating-point math operation: exact bits, or a NaN, which LangRef leaves
non-deterministic among `dflt :: rest` (`dflt` is the candidate at index 0). -/
inductive Res (w : Nat) where
  | bits (x : BitVec w)
  | nan (dflt : BitVec w) (rest : List (BitVec w))
  deriving DecidableEq, Repr

namespace Res

/-- The allowed results, the one at index 0 first. -/
def cands : Res w → List (BitVec w)
  | .bits x => [x]
  | .nan d r => d :: r

/-- The result at index 0. -/
def dflt : Res w → BitVec w
  | .bits x => x
  | .nan d _ => d

/-- Whether the result is a NaN. -/
def isNaN : Res w → Bool
  | .bits _ => false
  | .nan .. => true

theorem cands_ne_nil (r : Res w) : r.cands ≠ [] := by cases r <;> simp [cands]

theorem dflt_mem (r : Res w) : r.dflt ∈ r.cands := by cases r <;> simp [cands, dflt]

end Res

/-- LangRef's NaN results of an operation whose NaN operands are among `ins`
(`LangRef c46feed:4373-4388`), on x86-64, whose set of "extra" payloads is empty: either sign, with
the quiet bit set and an all-zero payload (the preferred NaN), the quiet bit set and a NaN
operand's payload, or a NaN operand's quiet bit and payload. A candidate that is not a NaN (the
unchanged payload of a signalling NaN that a narrowing conversion truncated to zero,
`LangRef c46feed:13260-13266`) is dropped. -/
def nanCands (f : FTy) (ins : List (BitVec f.width)) : List (BitVec f.width) :=
  let ps := preferredNaN f :: (ins.filter (isNaN f)).flatMap (fun x => [x ||| quietMask f, x])
  ((ps.flatMap fun p => [fabs p, fneg (fabs p)]).filter (isNaN f)).eraseDups

/-- The NaN LLVM's `APFloat` returns when an operation with operands `ins` (in order) returns a
NaN, for its binary operations and `roundToIntegral`: the first NaN operand, its sign kept and
quieted, or the positive preferred NaN when no operand is a NaN (an invalid operation:
`makeNaN()`). `llvm/lib/Support/APFloat.cpp` at `llvmorg-23.1.3`: `addOrSubtractSpecials`
`:1699-1711`, `:1735-1739`; `multiplySpecials` `:1844-1859`, `:1872-1875`; `divideSpecials`
`:1888-1903`, `:1921-1924`; `modSpecials` `:1937-1950`, `:1954-1962`; `roundToIntegral`
`:2300-2307`; `makeNaN`'s defaults, `include/llvm/ADT/APFloat.h:671`. -/
def apfNaN (f : FTy) (ins : List (BitVec f.width)) : BitVec f.width :=
  match ins.find? (isNaN f) with
  | some x => x ||| quietMask f
  | none => preferredNaN f

/-- The NaN result over the operands `ins`, the candidate `nd` names first: the preferred NaN, or
`apf`, the NaN `APFloat` returns, when it is one of LangRef's candidates (it always is for the
operations of this file). -/
def nanRes (nd : NanDefault) (f : FTy) (ins : List (BitVec f.width))
    (apf : BitVec f.width := apfNaN f ins) : Res f.width :=
  let cs := nanCands f ins
  let d := match nd with
    | .preferred => preferredNaN f
    | .propagate => if cs.contains apf then apf else preferredNaN f
  .nan d (cs.filter (· != d))

/-- The result of a core operation on the operands `ins`: its bits, or a NaN result whose
`APFloat` NaN is `apf`. -/
def ofCore (nd : NanDefault) (f : FTy) (ins : List (BitVec f.width)) (u : UnpackedFloat)
    (apf : BitVec f.width := apfNaN f ins) : Res f.width :=
  match u with
  | .notANumber => nanRes nd f ins apf
  | u => .bits (pack f u)

/-- The library's result as LLVM's: `ofCore` is `FVM.IEEEFloat.Out.resolve` under LangRef's NaN set
(`nanRes`), so values that agree in the format give the same result. -/
theorem ofCore_congr {nd : NanDefault} {f : FTy} {ins : List (BitVec f.width)} {u v : UnpackedFloat}
    {apf : BitVec f.width} (h : FVM.IEEEFloat.Agree f.fmt u v) :
    ofCore nd f ins u apf = ofCore nd f ins v apf := by
  obtain ⟨hn, hp⟩ := h
  cases u <;> cases v <;> simp_all [ofCore, pack, UnpackedFloat.isNaN]

/-! ## The remainder

`frem` is C's `fmod`, not IEEE 754's `remainder` (which takes the nearest quotient), so it is
LLVM's, not the library's. -/

/-- The remainder of `x / y` truncated toward zero (C `fmod`), exact, with the sign of the
dividend, a zero result included (`LangRef c46feed:11647-11650`). -/
def remU (s : Format) : UnpackedFloat → UnpackedFloat → UnpackedFloat
  | .notANumber, _ | _, .notANumber => .notANumber
  | .infinity _, _ => .notANumber
  | _, .zero _ => .notANumber
  | x, .infinity _ => x
  | .zero sg, _ => .zero sg
  | .finite s₁ m₁ e₁ _, .finite _ m₂ e₂ _ =>
    let e := min e₁ e₂
    let (m₁, _) := UnpackedFloat.decreaseExponent m₁ e₁ e
    let (m₂, _) := UnpackedFloat.decreaseExponent m₂ e₂ e
    UnpackedFloat.normalize s (s₁.apply (m₁ % m₂ : Nat)) e s₁

/-! ## Math operations

Each is the library's operation at `rne`, the round-to-integral intrinsics' at their own direction
(`FRound.toRM`), with its flags dropped; the NaN of a NaN result goes through `ofCore` with
`APFloat`'s NaN for that operation. -/

/-- The NaN `APFloat`'s `fusedMultiplyAdd` returns: a NaN factor (the first, quieted); else the
positive preferred NaN for `0 × ∞`, even when `z` is a NaN; else `z` quieted, or the preferred NaN
for `∞ − ∞` (`APFloat.cpp:2243-2287` at `llvmorg-23.1.3`: `multiplySpecials`, then the addition
only when it did not signal). -/
def fmaNaN (f : FTy) (x y z : BitVec f.width) : BitVec f.width :=
  if isNaN f x || isNaN f y then apfNaN f [x, y]
  else if (isZero f x && isInf f y) || (isInf f x && isZero f y) then preferredNaN f
  else apfNaN f [z]

/-- `llvm.fma` (`LangRef c46feed:17858`): `x * y + z` rounded once. -/
def fma (nd : NanDefault) (f : FTy) (x y z : BitVec f.width) : Res f.width :=
  ofCore nd f [x, y, z] (FVM.IEEEFloat.fma {} f.fmt .rne (core f x) (core f y) (core f z)).val
    (fmaNaN f x y z)

/-- `llvm.sqrt` (`LangRef c46feed:16983`). `APFloat` has no square root; its NaN under
`propagate` follows its other unary operations (`apfNaN`). -/
def sqrt (nd : NanDefault) (f : FTy) (x : BitVec f.width) : Res f.width :=
  ofCore nd f [x] (FVM.IEEEFloat.sqrt {} f.fmt .rne (core f x)).val

/-- The round-to-integral intrinsics (`FRound`), in the library's mode `dir.toRM`. -/
def roundInt (dir : FRound) (nd : NanDefault) (f : FTy) (x : BitVec f.width) : Res f.width :=
  ofCore nd f [x] (FVM.IEEEFloat.roundToIntegral f.fmt dir.toRM false (core f x)).val

/-- A NaN of `src` as a NaN carrier of `dst`: the sign kept, the stored fraction aligned at its
top, its low bits dropped when narrowing and zeros appended when widening
(`LangRef c46feed:13260-13266`, `:13306-13309`). Not a NaN when a signalling NaN's payload
truncates to zero. -/
def convNaN (src dst : FTy) (x : BitVec src.width) : BitVec dst.width :=
  let fr := fracField src x
  let fr' : BitVec dst.fracBits :=
    if src.fracBits ≤ dst.fracBits then fr.setWidth dst.fracBits <<< (dst.fracBits - src.fracBits)
    else (fr >>> (src.fracBits - dst.fracBits)).setWidth dst.fracBits
  let sg : Sign := if x.msb then .negative else .positive
  (UnpackedFloat.packComponents dst.fmt sg (-1) fr').cast dst.numBits_fmt

/-- `fpext` and `fptrunc` (`LangRef c46feed:13235`, `:13280`): exact when widening, rounded when
narrowing. `APFloat`'s NaN is the moved payload, quieted, so a negative signalling NaN whose
payload truncates to zero becomes the negative preferred NaN (`APFloat.cpp:2531-2558` at
`llvmorg-23.1.3`). -/
def fpcast (nd : NanDefault) (src dst : FTy) (x : BitVec src.width) : Res dst.width :=
  ofCore nd dst [convNaN src dst x] (FVM.IEEEFloat.convert {} src.fmt dst.fmt .rne (core src x)).val
    (convNaN src dst x ||| quietMask dst)

/-! ## Exact operations -/

/-- `fptoui` (`signed = false`) and `fptosi` (`signed = true`) to `iw`: the operand truncated
toward zero (the library's `toInt` at `rtz`), `none` (poison) when it is a NaN, an infinity, or
out of range after truncation (`LangRef c46feed:13344-13346`, `:13381-13383`). -/
def fptoi (signed : Bool) (w : Nat) (f : FTy) (x : BitVec f.width) : Option (BitVec w) :=
  match (FVM.IEEEFloat.toInt f.fmt .rtz signed w false (core f x)).1 with
  | .ok v => some v
  | .nan | .over _ => none

/-- `uitofp` (`signed = false`) and `sitofp` (`signed = true`) (`LangRef c46feed:13397`,
`:13448`): rounded to nearest, ties to even; zero is `+0`. -/
def itofp (signed : Bool) (f : FTy) (x : BitVec w) : BitVec f.width :=
  pack f (FVM.IEEEFloat.ofInt {} f.fmt .rne (if signed then x.toInt else (x.toNat : Int))).val

/-! ## Lemmas -/

theorem unpack_of_isNaN {f : FTy} {x : BitVec f.width} (h : isNaN f x = true) :
    unpack f x = .notANumber :=
  FVM.IEEEFloat.unpack_of_isNaN h

theorem fptoi_nan {signed : Bool} {w : Nat} {f : FTy} {x : BitVec f.width}
    (h : isNaN f x = true) : fptoi signed w f x = none := by
  unfold fptoi FVM.IEEEFloat.toInt
  rw [FVM.IEEEFloat.unpack_of_isNaN h]

theorem isNaN_preferredNaN (f : FTy) : isNaN f (preferredNaN f) = true := by
  cases f <;> decide

theorem isNaN_of_mem_nanCands {f : FTy} {ins : List (BitVec f.width)} {c : BitVec f.width}
    (h : c ∈ nanCands f ins) : isNaN f c = true := by
  simp only [nanCands, List.mem_eraseDups, List.mem_filter] at h
  exact h.2

/-- A NaN result's candidates are LangRef's: the candidate set is `nanCands`, whatever the order. -/
theorem mem_nanRes_iff {nd : NanDefault} {f : FTy} {ins : List (BitVec f.width)}
    {apf c : BitVec f.width} : c ∈ (nanRes nd f ins apf).cands ↔ c ∈ nanCands f ins := by
  have hp : preferredNaN f ∈ nanCands f ins := by
    simp only [nanCands, List.mem_eraseDups, List.mem_filter, List.mem_flatMap, List.mem_cons]
    refine ⟨⟨preferredNaN f, Or.inl rfl, ?_⟩, isNaN_preferredNaN f⟩
    left; cases f <;> decide
  have hd : ∀ d, d ∈ nanCands f ins →
      (c ∈ d :: (nanCands f ins).filter (· != d) ↔ c ∈ nanCands f ins) := by
    intro d hd
    simp only [List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq]
    constructor
    · rintro (rfl | ⟨h, _⟩) <;> assumption
    · intro h; by_cases e : c = d
      · exact Or.inl e
      · exact Or.inr ⟨h, e⟩
  cases nd with
  | preferred => exact hd _ hp
  | propagate =>
    simp only [nanRes, Res.cands]
    split
    · exact hd _ (List.contains_iff_mem.mp ‹_›)
    · exact hd _ hp

/-- Every candidate of a NaN result is a NaN of the format. -/
theorem isNaN_of_mem_nanRes {nd : NanDefault} {f : FTy} {ins : List (BitVec f.width)}
    {apf c : BitVec f.width} (h : c ∈ (nanRes nd f ins apf).cands) : isNaN f c = true :=
  isNaN_of_mem_nanCands (mem_nanRes_iff.mp h)

/-- The candidates of a result `ofCore` gives as a NaN are NaNs of the format. -/
theorem isNaN_of_ofCore_eq_nan {nd : NanDefault} {f : FTy} {ins : List (BitVec f.width)}
    {u : UnpackedFloat} {apf d : BitVec f.width} {r : List (BitVec f.width)}
    (h : ofCore nd f ins u apf = .nan d r) : ∀ c ∈ d :: r, isNaN f c = true := by
  intro c hc
  unfold ofCore at h
  split at h
  · exact isNaN_of_mem_nanRes (apf := apf) (nd := nd) (by rw [h]; exact hc)
  · cases h

end FP

/-! ## Minimum and maximum

The intrinsics of `FMinMax` return an operand, its bits unchanged, or a NaN: the side library's
choice form (`FVM.IEEEFloat.minMaxPicks`) under LangRef's rule for each (`FMinMax.rule`), a NaN result
being LangRef's set over both operands (`FP.nanRes`). -/

namespace FMinMax

/-- Whether the intrinsic returns the greater operand. -/
def isMax : FMinMax → Bool
  | .maxnum | .maximum | .maximumnum => true
  | .minnum | .minimum | .minimumnum => false

/-- LangRef's results for the intrinsic, as the side library's rule (`FVM.IEEEFloat.MinMaxRule`),
without `nsz`, which the front end rejects on a call:
* `llvm.minnum`, `llvm.maxnum` (`LangRef c46feed:17999-18008`, `:18059-18068`): a quiet NaN is
  ignored when the other operand is a number; a signalling NaN gives a NaN or is treated as a
  quiet one (`either`); `−0` is below `+0`, LangRef's order (`:18001-18002`). LangRef warns
  that without `nsz` not all backends respect that order (`:18023-18025`, `:18083-18085`). LLVM
  23.1.6's constant folding (`APFloat.h:1728-1729`) and llubi return `−0` for the minimum and `+0`
  for the maximum, but its native x86-64 code does not order the zeros: the minimum of `+0` and
  `−0` is `+0` at `-O2`, and each call returns its first operand on a tie at `-O0`
  (`corpus/llvm-readings/c61-minmax-zeros.ll`). The semantics follows the text, whose letter wins
  over the code generator (step 1, docs: readings of LangRef, "How a reading is chosen"); a
  recorded reading (docs: readings of LangRef, "Signed zeros in llvm.minnum and llvm.maxnum");
* `llvm.minimumnum`, `llvm.maximumnum` (`:18205-18208`, `:18253-18257`): a NaN, signalling or
  quiet, is ignored when the other operand is a number;
* `llvm.minimum`, `llvm.maximum` (`:18118-18120`, `:18161-18163`): a NaN when either operand is
  one.

Otherwise `−0` is below `+0`, as in IEEE 754-2019 §9.6. -/
def rule : FMinMax → FVM.IEEEFloat.MinMaxRule
  | .minnum | .maxnum => { propagate := false, sNaN := .either }
  | .minimumnum | .maximumnum => { propagate := false, sNaN := .asQuiet }
  | .minimum | .maximum => { propagate := true }

end FMinMax

namespace FP

/-- The candidates of the minimum or maximum intrinsic `k` on `x` and `y` (`FMinMax.rule`): the
operands the rule allows, with their bits, and for a NaN result LangRef's NaNs over both operands
(`nanRes`, `LangRef c46feed:4373-4388`), the result of IEEE 754-2019's operation first. -/
def minMax (k : FMinMax) (nd : NanDefault) (f : FTy) (x y : BitVec f.width) :
    List (BitVec f.width) :=
  let pick := if k.isMax then FVM.IEEEFloat.greater f.fmt else FVM.IEEEFloat.lesser f.fmt
  (FVM.IEEEFloat.minMaxPicks k.rule f.fmt pick (core f x) (core f y)).flatMap fun
    | some z => [z.cast f.numBits_fmt]
    | none => (nanRes nd f [x, y]).cands

end FP

/-! ## Binary operations and comparisons -/

namespace FBinOp

/-- The value of a floating-point binary operation on defined operands: the library's `add`,
`sub`, `mul`, `div` at `rne`, and `FP.remU` for `frem`. -/
def bits (op : FBinOp) (nd : NanDefault) (f : FTy) (x y : BitVec f.width) : FP.Res f.width :=
  let a := FP.core f x
  let b := FP.core f y
  FP.ofCore nd f [x, y] <| match op with
    | .fadd => (FVM.IEEEFloat.add {} f.fmt .rne a b).val
    | .fsub => (FVM.IEEEFloat.sub {} f.fmt .rne a b).val
    | .fmul => (FVM.IEEEFloat.mul {} f.fmt .rne a b).val
    | .fdiv => (FVM.IEEEFloat.div {} f.fmt .rne a b).val
    | .frem => FP.remU f.fmt (FP.unpack f x) (FP.unpack f y)

end FBinOp

namespace FCmpPred

/-- Whether the predicate holds when an operand is a NaN. -/
def unordered : FCmpPred → Bool
  | .uno | .ueq | .ugt | .uge | .ult | .ule | .une | .true => Bool.true
  | _ => Bool.false

/-- `fcmp` on defined operands (`LangRef c46feed:13882`): the IEEE comparison (core's, the
library's `FVM.IEEEFloat.compare` at `f.fmt`), `none` when an operand is a NaN; `+0` and `−0` compare
equal. -/
def bits (p : FCmpPred) (f : FTy) (x y : BitVec f.width) : Bool :=
  let o := UnpackedFloat.compare (FP.unpack f x) (FP.unpack f y)
  match p with
  | .false => Bool.false
  | .oeq => o == some .eq
  | .ogt => o == some .gt
  | .oge => o.any (·.isGE)
  | .olt => o == some .lt
  | .ole => o.any (·.isLE)
  | .one => o.any (· != .eq)
  | .ord => o.isSome
  | .uno => o.isNone
  | .ueq => o.all (· == .eq)
  | .ugt => o.all (· == .gt)
  | .uge => o.all (·.isGE)
  | .ult => o.all (· == .lt)
  | .ule => o.all (·.isLE)
  | .une => o.all (· != .eq)
  | .true => Bool.true

private theorem compare_nan_left (b : UnpackedFloat) :
    UnpackedFloat.compare .notANumber b = none := rfl

private theorem compare_nan_right (a : UnpackedFloat) :
    UnpackedFloat.compare a .notANumber = none := by
  cases a with
  | infinity s => cases s <;> rfl
  | finite s => cases s <;> rfl
  | _ => rfl

/-- With a NaN operand, a predicate holds iff it is unordered. -/
theorem bits_nan_left {p : FCmpPred} {f : FTy} {x y : BitVec f.width}
    (h : FP.isNaN f x = Bool.true) : p.bits f x y = p.unordered := by
  cases p <;> simp [bits, unordered, FP.unpack_of_isNaN h, compare_nan_left]

theorem bits_nan_right {p : FCmpPred} {f : FTy} {x y : BitVec f.width}
    (h : FP.isNaN f y = Bool.true) : p.bits f x y = p.unordered := by
  cases p <;> simp [bits, unordered, FP.unpack_of_isNaN h, compare_nan_right]

end FCmpPred

/-! ## The operations on core's model

Each operation equals the same operation computed with Lean core's model (`UnpackedFloat.add` …),
which rounds to nearest with ties to even: the library at `rne` agrees with core
(`FVM.IEEEFloat.Agree`), and `ofCore` respects agreement (`FP.ofCore_congr`). -/

namespace FBinOp

theorem bits_core (op : FBinOp) (nd : NanDefault) (f : FTy) (x y : BitVec f.width) :
    op.bits nd f x y = FP.ofCore nd f [x, y] (match op with
      | .fadd => UnpackedFloat.add f.fmt (FP.unpack f x) (FP.unpack f y)
      | .fsub => UnpackedFloat.sub f.fmt (FP.unpack f x) (FP.unpack f y)
      | .fmul => UnpackedFloat.mul f.fmt (FP.unpack f x) (FP.unpack f y)
      | .fdiv => UnpackedFloat.div f.fmt (FP.unpack f x) (FP.unpack f y)
      | .frem => FP.remU f.fmt (FP.unpack f x) (FP.unpack f y)) := by
  cases op
  · exact FP.ofCore_congr (FVM.IEEEFloat.addU_rne {} f.fmt (FP.unpack f x) (FP.unpack f y))
  · exact FP.ofCore_congr (FVM.IEEEFloat.subU_rne {} f.fmt (FP.unpack f x) (FP.unpack f y))
  · exact FP.ofCore_congr (FVM.IEEEFloat.mulU_rne {} f.fmt (FP.unpack f x) (FP.unpack f y))
  · exact FP.ofCore_congr (FVM.IEEEFloat.divU_rne {} f.fmt (FP.unpack f x) (FP.unpack f y))
  · rfl

end FBinOp

namespace FP

theorem fma_core (nd : NanDefault) (f : FTy) (x y z : BitVec f.width) :
    fma nd f x y z = ofCore nd f [x, y, z]
      (UnpackedFloat.fma f.fmt (unpack f x) (unpack f y) (unpack f z)) (fmaNaN f x y z) :=
  ofCore_congr (FVM.IEEEFloat.fmaU_rne {} f.fmt (unpack f x) (unpack f y) (unpack f z))

theorem sqrt_core (nd : NanDefault) (f : FTy) (x : BitVec f.width) :
    sqrt nd f x = ofCore nd f [x] (UnpackedFloat.sqrt f.fmt (unpack f x)) :=
  ofCore_congr (FVM.IEEEFloat.sqrtU_rne {} f.fmt (unpack f x))

theorem fpcast_core (nd : NanDefault) (src dst : FTy) (x : BitVec src.width) :
    fpcast nd src dst x = ofCore nd dst [convNaN src dst x]
      (match unpack src x with
        | .finite s m e _ => UnpackedFloat.round dst.fmt s m e
        | u => u)
      (convNaN src dst x ||| quietMask dst) :=
  ofCore_congr (FVM.IEEEFloat.convertU_rne {} dst.fmt (unpack src x))

theorem itofp_core {w : Nat} (signed : Bool) (f : FTy) (x : BitVec w) :
    itofp signed f x =
      pack f (UnpackedFloat.ofInt f.fmt (if signed then x.toInt else (x.toNat : Int))) := by
  unfold itofp pack
  rw [(FVM.IEEEFloat.ofInt_rne {} f.fmt _).2]

theorem fptoi_core (signed : Bool) (w : Nat) (f : FTy) (x : BitVec f.width) :
    fptoi signed w f x = match unpack f x with
      | .zero _ => some 0
      | .finite s m e _ =>
        let n := UnpackedFloat.roundToInt s m e
        let fits := if signed then -((2 : Int) ^ (w - 1)) ≤ n ∧ n < (2 : Int) ^ (w - 1)
          else 0 ≤ n ∧ n < (2 : Int) ^ w
        if fits then some (BitVec.ofInt w n) else none
      | _ => none := by
  unfold fptoi FVM.IEEEFloat.toInt unpack
  generalize FVM.IEEEFloat.unpack f.fmt (core f x) = u
  rcases u with s | _ | s | ⟨s, m, e, h⟩
  · rfl
  · rfl
  · rfl
  · dsimp only
    rw [← FVM.IEEEFloat.roundToInteger_rtz]
    generalize FVM.IEEEFloat.roundToInteger .rtz s m e = p
    obtain ⟨n, b⟩ := p
    dsimp only
    by_cases hc : (if signed then -((2 : Int) ^ (w - 1)) ≤ n ∧ n < (2 : Int) ^ (w - 1)
      else 0 ≤ n ∧ n < (2 : Int) ^ w) <;> simp [hc]


/-- The increment of the round-to-integral intrinsics, by direction, from the remainder `r` of
`m / 2^k`. -/
theorem roundsUp_toRM (dir : FRound) (sg : UnpackedFloat.Sign) (q r k : Nat) (hk : 1 ≤ k)
    (hr : r < 2 ^ k) :
    FVM.IEEEFloat.roundsUp dir.toRM sg q (UnpackedFloat.accuracyOfFraction r (2 ^ k)) =
      match dir with
      | .trunc => false
      | .floor => sg == .negative && r != 0
      | .ceil => sg == .positive && r != 0
      | .round => decide (2 ^ k / 2 ≤ r)
      | .roundeven => decide (2 ^ k / 2 < r) || (r == 2 ^ k / 2 && q % 2 == 1) := by
  have h2 : 2 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
    simpa using this
  have hd : 2 ^ k = 2 * (2 ^ k / 2) := by
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    omega
  unfold UnpackedFloat.accuracyOfFraction
  by_cases h0 : r = 0
  · subst h0; cases dir <;> simp [FVM.IEEEFloat.roundsUp] <;> omega
  · simp only [h0, ite_false]
    cases hc : compare (2 * r) (2 ^ k)
    · have hl : r < 2 ^ k / 2 := by have := Nat.compare_eq_lt.mp hc; omega
      have hl' : ¬ 2 ^ k / 2 ≤ r := by omega
      cases dir <;> simp +decide [FRound.toRM, FVM.IEEEFloat.roundsUp, h0, hl', Nat.ne_of_lt hl] <;>
        omega
    · have he : r = 2 ^ k / 2 := by have := Nat.compare_eq_eq.mp hc; omega
      subst he
      cases dir <;> simp +decide [FRound.toRM, FVM.IEEEFloat.roundsUp, h0]
    · have hg : 2 ^ k / 2 < r := by have := Nat.compare_eq_gt.mp hc; omega
      cases dir <;> simp +decide [FRound.toRM, FVM.IEEEFloat.roundsUp, h0, hg, Nat.le_of_lt hg]

theorem roundInt_core (dir : FRound) (nd : NanDefault) (f : FTy) (x : BitVec f.width) :
    roundInt dir nd f x = ofCore nd f [x] (match unpack f x with
      | .finite sg m e h =>
        if 0 ≤ e then .finite sg m e h
        else
          let k := (-e).toNat
          let q := m / 2 ^ k
          let r := m % 2 ^ k
          let up : Bool := match dir with
            | .trunc => false
            | .floor => sg == .negative && r != 0
            | .ceil => sg == .positive && r != 0
            | .round => decide (2 ^ k / 2 ≤ r)
            | .roundeven => decide (2 ^ k / 2 < r) || (r == 2 ^ k / 2 && q % 2 == 1)
          let n := if up then q + 1 else q
          if n = 0 then .zero sg else UnpackedFloat.round f.fmt sg n 0
      | u => u) := by
  unfold roundInt FVM.IEEEFloat.roundToIntegral FVM.IEEEFloat.roundToIntegralU unpack
  congr 1
  generalize FVM.IEEEFloat.unpack f.fmt (core f x) = u
  rcases u with s | _ | s | ⟨sg, m, e, h⟩
  · rfl
  · rfl
  · rfl
  · dsimp only
    split
    · rfl
    · rw [roundsUp_toRM dir sg _ _ _ (by omega) (Nat.mod_lt _ (Nat.two_pow_pos _))]
      generalize (match dir with
        | .trunc => false
        | .floor => sg == .negative && m % 2 ^ (-e).toNat != 0
        | .ceil => sg == .positive && m % 2 ^ (-e).toNat != 0
        | .round => decide (2 ^ (-e).toNat / 2 ≤ m % 2 ^ (-e).toNat)
        | .roundeven => decide (2 ^ (-e).toNat / 2 < m % 2 ^ (-e).toNat) ||
            (m % 2 ^ (-e).toNat == 2 ^ (-e).toNat / 2 && m / 2 ^ (-e).toNat % 2 == 1) : Bool) = b
      cases b <;> rfl

/-! ### Minimum and maximum -/

/-- Every candidate of a minimum or maximum is an operand or a NaN. -/
theorem mem_minMax {k : FMinMax} {nd : NanDefault} {f : FTy} {x y c : BitVec f.width}
    (h : c ∈ minMax k nd f x y) : c = x ∨ c = y ∨ isNaN f c = true := by
  simp only [minMax, List.mem_flatMap] at h
  obtain ⟨o, ho, hc⟩ := h
  have hp : (if k.isMax then FVM.IEEEFloat.greater f.fmt else FVM.IEEEFloat.lesser f.fmt) (core f x)
        (core f y) = core f x ∨
      (if k.isMax then FVM.IEEEFloat.greater f.fmt else FVM.IEEEFloat.lesser f.fmt) (core f x)
        (core f y) = core f y := by
    split
    · exact FVM.IEEEFloat.greater_eq _ _
    · exact FVM.IEEEFloat.lesser_eq _ _
  rcases FVM.IEEEFloat.mem_minMaxPicks hp ho with rfl | rfl | rfl
  · left; simpa [core] using hc
  · right; left; simpa [core] using hc
  · right; right; exact isNaN_of_mem_nanRes hc

/-- `llvm.minnum` can be refined into `llvm.minimumnum`, and `llvm.maxnum` into
`llvm.maximumnum` (`LangRef c46feed:18019-18020`, `:18079-18080`): every result of the second is
one of the first. -/
theorem minMax_num_subset (nd : NanDefault) (f : FTy) (x y : BitVec f.width) :
    minMax .minimumnum nd f x y ⊆ minMax .minnum nd f x y ∧
      minMax .maximumnum nd f x y ⊆ minMax .maxnum nd f x y := by
  have hs := fun pick => FVM.IEEEFloat.minMaxPicks_subset (r := FMinMax.rule .minnum)
    (s := FMinMax.rule .minimumnum) ⟨rfl, .inl rfl, fun h => absurd h (by decide)⟩ (fmt := f.fmt) pick
    (core f x) (core f y)
  constructor
  all_goals
    intro c hc
    simp only [minMax, FMinMax.isMax, List.mem_flatMap] at hc ⊢
    obtain ⟨o, ho, hc⟩ := hc
    exact ⟨o, hs _ ho, hc⟩

end FP

end LLVM2Lean.IR
