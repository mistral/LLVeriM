import Equiv.Bridge.Ty
import Vellvm.Semantics.DynamicValues
import Vellvm.Semantics.Implementations.ParamsV
import Vellvm.Semantics.Implementations.IPtrInfinite
import LLVM2Lean.IR.Value.Dyn
import Equiv.Bridge.Int
import Equiv.Bridge.Float

/-!
# The value bridge `ValRel ι`

`ValRel ι dt v w`: the Vellvm value `v` (`dvalue`, `Vellvm/Semantics/DynamicValues.lean:181-202`), at
the Vellvm type `dt`, is the LLVM2Lean value `w` (`Val`, `LLVM2Lean/IR/Basic.lean:249`), pointers
being related through the pointer map `ι`.

Vellvm's values are taken at the interpreter's parameters, `@ParamsV IPZ IPZTheory`
(`VellvmDriver/Interpreter.lean:34`, `TopLevel.interpreter`): a pointer is an unbounded address
`Z` and a provenance `Option (List N)` (`Implementations/Pointer.lean:42`,
`Implementations/Provenance.lean`): `none` is the wildcard provenance of `inttoptr`
(`Implementations/Memory.lean:165`), `some []` the empty one of `null` and of pointers read back
from integer bytes (`Implementations/Pointer.lean:44`, `MemoryBytes.lean:395`), and `some [aid]`
the provenance of allocation `aid` (`Implementations/Memory.lean:615`). No other provenance is
ever built.

## The cases

| Vellvm, at type | LLVM2Lean |
|---|---|
| `DVALUE_I sz x` at `DTYPE_I sz` | `int sz.toNat (.val (Equiv.Bridge.Int.toBV sz x))` |
| `DVALUE_Float f` at `DTYPE_FP FP_float` | `int 32 (.val (Equiv.Bridge.Float.toBits32 f))`: the bits of `f` (`Flocq/IEEE754/Bits.lean:232`), NaN payload included |
| `DVALUE_Double f` at `DTYPE_FP FP_double` | `int 64 (.val (Equiv.Bridge.Float.toBits64 f))` (`Bits.lean:278`) |
| `DVALUE_Pointer p` at `DTYPE_Pointer` | `ptr q` with `PtrRel ι p q` |
| `DVALUE_None` at `DTYPE_Void` | `unit` |
| `DVALUE_Poison` at any `dt` with `toTy? dt = some t` | `Val.poisonOf t`: poison in every scalar leaf, so the one Vellvm poison of an aggregate is an aggregate of poisons (`ValRel.poison_iff`, `ValRel.canonicalize_agg`) |
| `DVALUE_Struct p vs` at `DTYPE_Struct p dts` | `agg ws`, field by field |
| `DVALUE_Array false vs` at `DTYPE_Array false n dt` | `agg ws`, `n` elements |
| `DVALUE_Array true vs` at `DTYPE_Array true n dt` | `vec ws`, `n` lanes |

Related to nothing: `DVALUE_Iptr` (no counterpart type), values of `half`, `bfloat`, `x86_fp80`,
`fp128` other than poison (Vellvm has none), a value at a type it does not have (`DVALUE_I 8 _` at
`DTYPE_I 32`), and, **in this version**, the values `DVALUE_B` of the byte type `bN` other than
poison (their bits mix integer, pointer and poison bits, `DynamicValues.lean:164-179`, against
LLVM2Lean's `Byte`s, `Basic.lean:196`).

## Pointers: the map `ι`

`ι : PtrMap` gives, for a Vellvm allocation `aid`, the LLVM2Lean block that stands for it and the
Vellvm address where the allocation starts. `PtrRel ι p q`:

* `(a, some [aid])` is the pointer `⟨b, a - base, []⟩` of block `b` when `ι.blockOf aid = some (b,
  base)`: same object, same offset. Addresses may differ (they are not compared here); a memory
  relation (`MemRel`) or an oracle says more about them.
* `(a, some [])`, empty provenance, is a pointer into the null block `⟨0, a, []⟩` (the `null`
  constant, `Val.zeroOf`, and `getelementptr` on it), or an address without provenance `noprov a`.
* `(a, none)`, wildcard provenance (`inttoptr`), is an address without provenance `noprov a`; what
  LLVM2Lean knows of its contributors (`res`, `sole`) is not constrained.
* `(a, none)` is also a pointer into the null block `⟨0, a, []⟩` (`nullBlockWild`; `wildNull` at
  `a = 0`): LLVM2Lean folds the constant `inttoptr (i64 0 to ptr)` to `null` at parse time, as LLVM
  does (`Frontend/Elab/Consts.lean:365-380`, `ConstantFoldCastInstruction`), where Vellvm evaluates
  it at run time to `(0, none)` (`Implementations/Memory.lean:161-165`). Pointers derived from it
  stay related: a `getelementptr` keeps Vellvm's wildcard provenance (`Operations/Gep.lean:219`)
  and moves LLVM2Lean's offset in the null block (`Sem/Gep.lean:184-186`). It is the only fold of
  LLVM2Lean that changes a pointer's provenance class: the other null folds give `0` (`ptrtoint (ptr
  null)`, which relates), and `foldCastScalar` does not fold `inttoptr`/`ptrtoint` otherwise. The
  case adds no ambiguity beyond `(a, some [])`'s (`nullBlock` and `noprovNil`).

`PtrRel` over-approximates on purpose: `noprovNil`/`noprovWild` leave `res`/`sole`/`st` free, though
they decide LLVM2Lean's behaviour (`res`: an access checked against a block or `unsupported`, `sole`:
`getelementptr inbounds`, `st`: the `I2PStamp` of what the `inttoptr` saw, which resolves the
pointer by exposure at its use, `PPtr.resolveR`). At v0.3.1 every runtime `inttoptr` at a non-zero
address is stamped (`PPtr.stampIn`), so fixing `st := none` would relate none of them
(`PtrRel.noprov_st` changes the stamp). **No theorem may use `PtrRel` alone to conclude anything
about access behaviour through a `noprov` pointer.** `PtrRel` does not require `ι.Injective` (two
allocations may share a block); theorems that need it (E-statements, `MemRel`) take it as a
hypothesis.

Offsets and addresses are taken modulo `2^64` (`BitVec.ofInt 64`), as LLVM2Lean's pointer
arithmetic wraps (`Basic.lean:157-163`); Vellvm's addresses are unbounded. A pointer of LLVM2Lean
with roots (`tags ≠ []`, created by attributes and `inrange`) is related to nothing. Theorems about
pointer comparison or `ptrtoint` across the bridge need an in-range hypothesis (addresses in
`[0, 2^64)`) or a recorded difference.

## Degenerate types

At a type with no scalar leaves the relation is not injective: `DVALUE_Poison` at `DTYPE_Void`
relates to `unit`, as `DVALUE_None` does; poison at an empty struct or a zero-length array relates to
`agg []`, as `DVALUE_Struct p []` and `DVALUE_Array false []` do. Vellvm never builds poison at an
empty type (`dvalue_is_canonical`, `DynamicValues.lean:855-856`) but does consider poison at `void`
canonical; so `ValRel.poison_iff`, read from right to left at such a type, can give a Vellvm value
that Vellvm does not produce. Proofs that care add `dtyp_is_empty dt = false` (the checker stays
structural, so it is not part of `ValRel`).

## Checkers

`ptrRel?` and `valRel?` are Boolean functions by structural recursion, sound (`ptrRel?_sound`,
`valRel?_sound`) and complete. `ValRel` is typed on both sides (`ValRel.hasTy`).
-/

namespace Equiv.Bridge

open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base dtyp_is_empty dvalue_is_poison
  fields_all_poison agg_is_poison)
open LLVM2Lean.IR (Val)

attribute [local instance] IPZ IPZTheory

/-! ## Scalars -/

/-- A Vellvm pointer at the interpreter's parameters: an address and a provenance. -/
abbrev VPtr : Type := Z × Option (List N)

/-! The scalars' bits are those of the integer and float bridges:
`Equiv.Bridge.Int.toBV sz` (`Equiv/Bridge/Int.lean`) and `Equiv.Bridge.Float.toBits32/64`
(`Equiv/Bridge/Float.lean`, Flocq's `bits_of_b32/b64`, `Flocq/IEEE754/Bits.lean:232,273`, NaN payload
included). The three theorems below define `intToBV` and `floatBits32/64`. -/

/-- The placeholder `intToBV` of the reviewed statement, by `rfl`. -/
theorem toBV_eq_placeholder {sz : positive} (x : Vellvm.Numeric.Integers.bit_int sz) :
    Equiv.Bridge.Int.toBV sz x
      = BitVec.ofNat sz.toNat (Vellvm.Numeric.Integers.unsigned sz x).toInt.toNat := rfl

/-- The placeholder `floatBits32` of the reviewed statement (`toBits32_eq_ofInt`). -/
theorem toBits32_eq_placeholder (f : Bits.binary32) :
    Equiv.Bridge.Float.toBits32 f = BitVec.ofInt 32 (Bits.bits_of_b32 f).toInt :=
  Equiv.Bridge.Float.toBits32_eq_ofInt f

/-- The placeholder `floatBits64` of the reviewed statement (`toBits64_eq_ofInt`). -/
theorem toBits64_eq_placeholder (f : Bits.binary64) :
    Equiv.Bridge.Float.toBits64 f = BitVec.ofInt 64 (Bits.bits_of_b64 f).toInt :=
  Equiv.Bridge.Float.toBits64_eq_ofInt f

/-! The transitional spellings `intToBV`, `floatBits32` and `floatBits64` were removed in P2.3c
(phase 1 rewrote the callers and deprecated them; phase 2 deleted them): write
`Equiv.Bridge.Int.toBV _` and `Equiv.Bridge.Float.toBits32/64`. -/

/-! ## Pointers -/

/-- **The pointer map** `ι`, given as data: the LLVM2Lean block that stands for a Vellvm
allocation, and the Vellvm address where that allocation starts. -/
structure PtrMap where
  blockOf : N → Option (LLVM2Lean.IR.BlockId × Z)

/-- A pointer map from a finite table, the first entry of an allocation winning. -/
def PtrMap.ofList (l : List (N × LLVM2Lean.IR.BlockId × Z)) : PtrMap :=
  ⟨fun aid => (l.find? (fun e => e.1 == aid)).map Prod.snd⟩

/-- The map of no allocation: only pointers without allocation are related. -/
def PtrMap.empty : PtrMap := ⟨fun _ => none⟩

/-- Distinct allocations go to distinct blocks, none to the null block. (Not part of `PtrRel`;
`MemRel` will require it.) -/
def PtrMap.Injective (ι : PtrMap) : Prop :=
  (∀ aid b base, ι.blockOf aid = some (b, base) → b ≠ 0) ∧
  ∀ aid aid' b base base', ι.blockOf aid = some (b, base) → ι.blockOf aid' = some (b, base') →
    aid = aid'

/-- **The pointer relation** (module docstring). -/
inductive PtrRel (ι : PtrMap) : VPtr → LLVM2Lean.IR.PPtr → Prop where
  | alloc (a : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) :
      ι.blockOf aid = some (b, base) →
      PtrRel ι (a, some [aid]) (.val ⟨b, BitVec.ofInt 64 (a.toInt - base.toInt), []⟩)
  | nullBlock (a : Z) :
      PtrRel ι (a, some []) (.val ⟨0, BitVec.ofInt 64 a.toInt, []⟩)
  | noprovNil (a : Z) (res : Option LLVM2Lean.IR.Ptr) (sole : Bool)
      (st : Option LLVM2Lean.IR.I2PStamp := none) :
      PtrRel ι (a, some []) (.noprov (BitVec.ofInt 64 a.toInt) res sole st)
  | noprovWild (a : Z) (res : Option LLVM2Lean.IR.Ptr) (sole : Bool)
      (st : Option LLVM2Lean.IR.I2PStamp := none) :
      PtrRel ι (a, none) (.noprov (BitVec.ofInt 64 a.toInt) res sole st)
  | nullBlockWild (a : Z) :
      PtrRel ι (a, none) (.val ⟨0, BitVec.ofInt 64 a.toInt, []⟩)

/-- The checker of `PtrRel`. -/
def ptrRel? (ι : PtrMap) : VPtr → LLVM2Lean.IR.PPtr → Bool
  | (a, some [aid]), .val q =>
    match ι.blockOf aid with
    | some (b, base) => q == ⟨b, BitVec.ofInt 64 (a.toInt - base.toInt), []⟩
    | none => false
  | (a, some []), .val q => q == ⟨0, BitVec.ofInt 64 a.toInt, []⟩
  | (a, some []), .noprov x _ _ _ => x == BitVec.ofInt 64 a.toInt
  | (a, none), .noprov x _ _ _ => x == BitVec.ofInt 64 a.toInt
  | (a, none), .val q => q == ⟨0, BitVec.ofInt 64 a.toInt, []⟩
  | _, _ => false

theorem ptrRel?_sound {ι : PtrMap} {p : VPtr} {q : LLVM2Lean.IR.PPtr} :
    ptrRel? ι p q = true → PtrRel ι p q := by
  obtain ⟨a, pr⟩ := p
  rcases pr with _ | _ | ⟨aid, _ | _⟩
  · cases q with
    | val q =>
      simp only [ptrRel?, beq_iff_eq]; rintro rfl; exact .nullBlockWild _
    | noprov x _ _ st =>
      simp only [ptrRel?, beq_iff_eq]; rintro rfl; exact .noprovWild _ _ _ _
    | poison => simp [ptrRel?]
  · cases q with
    | val q => simp only [ptrRel?, beq_iff_eq]; rintro rfl; exact .nullBlock _
    | noprov x _ _ st =>
      simp only [ptrRel?, beq_iff_eq]; rintro rfl; exact .noprovNil _ _ _ _
    | poison => simp [ptrRel?]
  · cases q with
    | val q =>
      simp only [ptrRel?]
      split
      · rename_i b base h; simp only [beq_iff_eq]; rintro rfl; exact .alloc _ _ _ _ h
      · simp
    | noprov _ _ _ | poison => simp [ptrRel?]
  · cases q <;> simp [ptrRel?]

theorem ptrRel?_complete {ι : PtrMap} {p : VPtr} {q : LLVM2Lean.IR.PPtr} :
    PtrRel ι p q → ptrRel? ι p q = true := by
  rintro (⟨a, aid, b, base, h⟩ | _ | _ | _ | _) <;> simp [ptrRel?, *]

/-- `PtrRel` does not read an address without provenance's stamp `st` (module docstring): any other
stamp, `none` included, is related too. -/
theorem PtrRel.noprov_st {ι : PtrMap} {p : VPtr} {a : BitVec 64} {r : Option LLVM2Lean.IR.Ptr}
    {s : Bool} {st : Option LLVM2Lean.IR.I2PStamp} (h : PtrRel ι p (.noprov a r s st))
    (st' : Option LLVM2Lean.IR.I2PStamp) : PtrRel ι p (.noprov a r s st') := by
  cases h
  · exact .noprovNil _ _ _ _
  · exact .noprovWild _ _ _ _

/-- `inttoptr (i64 0 to ptr)`, folded to `null` by LLVM2Lean (module docstring). -/
theorem PtrRel.wildNull (ι : PtrMap) : PtrRel ι ((0 : Z), none) (.val LLVM2Lean.IR.Ptr.null) :=
  .nullBlockWild 0

/-- The null pointers correspond. -/
theorem PtrRel.null (ι : PtrMap) : PtrRel ι ((0 : Z), some []) (.val LLVM2Lean.IR.Ptr.null) :=
  .nullBlock 0

/-- Poison pointers are not `PtrRel`-related: a poison pointer is `DVALUE_Poison`, below. -/
theorem PtrRel.not_poison (ι : PtrMap) (p : VPtr) : ¬ PtrRel ι p .poison := nofun

/-! ## Values -/

mutual
/-- **The value bridge** (module docstring). -/
inductive ValRel (ι : PtrMap) : dtyp → dvalue → LLVM2Lean.IR.Val → Prop where
  | int (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) :
      ValRel ι (.DTYPE_Base (.DTYPE_I sz)) (.DVALUE_Base (.DVALUE_I sz x))
        (.int sz.toNat (.val (Equiv.Bridge.Int.toBV sz x)))
  | float (f : Bits.binary32) :
      ValRel ι (.DTYPE_Base (.DTYPE_FP .FP_float)) (.DVALUE_Base (.DVALUE_Float f))
        (.int 32 (.val (Equiv.Bridge.Float.toBits32 f)))
  | double (f : Bits.binary64) :
      ValRel ι (.DTYPE_Base (.DTYPE_FP .FP_double)) (.DVALUE_Base (.DVALUE_Double f))
        (.int 64 (.val (Equiv.Bridge.Float.toBits64 f)))
  | ptr (p : VPtr) (q : LLVM2Lean.IR.PPtr) :
      PtrRel ι p q →
      ValRel ι (.DTYPE_Base .DTYPE_Pointer) (.DVALUE_Base (.DVALUE_Pointer p)) (.ptr q)
  | none : ValRel ι (.DTYPE_Base .DTYPE_Void) (.DVALUE_Base .DVALUE_None) .unit
  | poison (dt : dtyp) (t : LLVM2Lean.IR.Ty) :
      toTy? dt = some t →
      ValRel ι dt (.DVALUE_Base .DVALUE_Poison) (LLVM2Lean.IR.Val.poisonOf t)
  | struct (packed : Bool) (dts : List dtyp) (vs : List dvalue) (ws : List LLVM2Lean.IR.Val) :
      ValRelFields ι dts vs ws →
      ValRel ι (.DTYPE_Struct packed dts) (.DVALUE_Struct packed vs) (.agg ws)
  | arr (n : N) (dt : dtyp) (t : LLVM2Lean.IR.Ty) (vs : List dvalue) (ws : List LLVM2Lean.IR.Val) :
      TyRel dt t → vs.length = n.toNat → ValRelElts ι dt vs ws →
      ValRel ι (.DTYPE_Array false n dt) (.DVALUE_Array false vs) (.agg ws)
  | vec (n : N) (dt : dtyp) (t : LLVM2Lean.IR.Ty) (vs : List dvalue) (ws : List LLVM2Lean.IR.Val) :
      TyRel dt t → vs.length = n.toNat → ValRelElts ι dt vs ws →
      ValRel ι (.DTYPE_Array true n dt) (.DVALUE_Array true vs) (.vec ws)

/-- The fields of a struct, position by position. -/
inductive ValRelFields (ι : PtrMap) : List dtyp → List dvalue → List LLVM2Lean.IR.Val → Prop where
  | nil : ValRelFields ι [] [] []
  | cons {dt : dtyp} {v : dvalue} {w : LLVM2Lean.IR.Val} {dts : List dtyp} {vs : List dvalue}
      {ws : List LLVM2Lean.IR.Val} :
      ValRel ι dt v w → ValRelFields ι dts vs ws → ValRelFields ι (dt :: dts) (v :: vs) (w :: ws)

/-- The elements of an array or vector of element type `dt`, position by position. -/
inductive ValRelElts (ι : PtrMap) : dtyp → List dvalue → List LLVM2Lean.IR.Val → Prop where
  | nil (dt : dtyp) : ValRelElts ι dt [] []
  | cons {dt : dtyp} {v : dvalue} {w : LLVM2Lean.IR.Val} {vs : List dvalue}
      {ws : List LLVM2Lean.IR.Val} :
      ValRel ι dt v w → ValRelElts ι dt vs ws → ValRelElts ι dt (v :: vs) (w :: ws)
end

/-- The checker of `ValRel` on Vellvm's scalar values (no recursion). -/
def baseRel? (ι : PtrMap) (dt : dtyp) : dvalue_base → LLVM2Lean.IR.Val → Bool
  | .DVALUE_Poison, w =>
    match toTy? dt with
    | some t => w == LLVM2Lean.IR.Val.poisonOf t
    | none => false
  | .DVALUE_I sz x, w =>
    match dt with
    | .DTYPE_Base (.DTYPE_I sz') => sz == sz' && w == .int sz.toNat (.val (Equiv.Bridge.Int.toBV sz x))
    | _ => false
  | .DVALUE_Float f, w =>
    match dt with
    | .DTYPE_Base (.DTYPE_FP .FP_float) => w == .int 32 (.val (Equiv.Bridge.Float.toBits32 f))
    | _ => false
  | .DVALUE_Double f, w =>
    match dt with
    | .DTYPE_Base (.DTYPE_FP .FP_double) => w == .int 64 (.val (Equiv.Bridge.Float.toBits64 f))
    | _ => false
  | .DVALUE_Pointer p, w =>
    match dt, w with
    | .DTYPE_Base .DTYPE_Pointer, .ptr q => ptrRel? ι p q
    | _, _ => false
  | .DVALUE_None, w =>
    match dt with
    | .DTYPE_Base .DTYPE_Void => w == .unit
    | _ => false
  | .DVALUE_Iptr _, _ | .DVALUE_B _ _, _ => false

mutual
/-- **The checker** of `ValRel`. -/
def valRel? (ι : PtrMap) (dt : dtyp) : dvalue → LLVM2Lean.IR.Val → Bool
  | .DVALUE_Base b, w => baseRel? ι dt b w
  | .DVALUE_Struct p vs, w =>
    match dt, w with
    | .DTYPE_Struct p' dts, .agg ws => p == p' && valRelFields? ι dts vs ws
    | _, _ => false
  | .DVALUE_Array vb vs, w =>
    match dt, w with
    | .DTYPE_Array vb' n et, .agg ws =>
      !vb && !vb' && (toTy? et).isSome && vs.length == n.toNat && valRelElts? ι et vs ws
    | .DTYPE_Array vb' n et, .vec ws =>
      vb && vb' && (toTy? et).isSome && vs.length == n.toNat && valRelElts? ι et vs ws
    | _, _ => false

/-- The checker of `ValRelFields`. -/
def valRelFields? (ι : PtrMap) : List dtyp → List dvalue → List LLVM2Lean.IR.Val → Bool
  | dt :: dts, v :: vs, w :: ws => valRel? ι dt v w && valRelFields? ι dts vs ws
  | [], [], [] => true
  | _, _, _ => false

/-- The checker of `ValRelElts`. -/
def valRelElts? (ι : PtrMap) (dt : dtyp) : List dvalue → List LLVM2Lean.IR.Val → Bool
  | v :: vs, w :: ws => valRel? ι dt v w && valRelElts? ι dt vs ws
  | [], [] => true
  | _, _ => false
end

theorem baseRel?_sound {ι : PtrMap} {dt : dtyp} {b : dvalue_base} {w : LLVM2Lean.IR.Val}
    (h : baseRel? ι dt b w = true) : ValRel ι dt (.DVALUE_Base b) w := by
  cases b with
  | DVALUE_Poison =>
    simp only [baseRel?] at h; split at h
    · rename_i t ht; simp at h; subst h; exact .poison dt t ht
    · simp at h
  | DVALUE_I sz x =>
    simp only [baseRel?] at h; split at h
    · simp at h; obtain ⟨rfl, rfl⟩ := h; exact .int sz x
    · simp at h
  | DVALUE_Float f =>
    simp only [baseRel?] at h; split at h
    · simp at h; subst h; exact .float f
    · simp at h
  | DVALUE_Double f =>
    simp only [baseRel?] at h; split at h
    · simp at h; subst h; exact .double f
    · simp at h
  | DVALUE_Pointer p =>
    simp only [baseRel?] at h; split at h
    · exact .ptr _ _ (ptrRel?_sound h)
    · simp at h
  | DVALUE_None =>
    simp only [baseRel?] at h; split at h
    · simp at h; subst h; exact .none
    · simp at h
  | DVALUE_Iptr _ | DVALUE_B _ _ => simp [baseRel?] at h

mutual
/-- **Soundness** of the checker. -/
theorem valRel?_sound {ι : PtrMap} : ∀ {dt : dtyp} {v : dvalue} {w : LLVM2Lean.IR.Val},
    valRel? ι dt v w = true → ValRel ι dt v w
  | _, .DVALUE_Base b, w, h => baseRel?_sound h
  | dt, .DVALUE_Struct p vs, w, h => by
    simp only [valRel?] at h; split at h
    · rename_i p' dts ws
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact .struct p dts vs ws (valRelFields?_sound h)
    · simp at h
  | dt, .DVALUE_Array vb vs, w, h => by
    simp only [valRel?] at h; split at h
    · rename_i vb' n et ws
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, t, ht⟩, hl⟩, h⟩ := h
      exact .arr n et t vs ws (toTy?_sound ht) hl (valRelElts?_sound h)
    · rename_i vb' n et ws
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, t, ht⟩, hl⟩, h⟩ := h
      exact .vec n et t vs ws (toTy?_sound ht) hl (valRelElts?_sound h)
    · simp at h
theorem valRelFields?_sound {ι : PtrMap} : ∀ {dts : List dtyp} {vs : List dvalue} {ws : List LLVM2Lean.IR.Val},
    valRelFields? ι dts vs ws = true → ValRelFields ι dts vs ws
  | [], [], [], _ => .nil
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [valRelFields?, Bool.and_eq_true] at h
    exact .cons (valRel?_sound h.1) (valRelFields?_sound h.2)
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [valRelFields?] at h
theorem valRelElts?_sound {ι : PtrMap} : ∀ {dt : dtyp} {vs : List dvalue} {ws : List LLVM2Lean.IR.Val},
    valRelElts? ι dt vs ws = true → ValRelElts ι dt vs ws
  | _, [], [], _ => .nil _
  | _, _ :: _, _ :: _, h => by
    simp only [valRelElts?, Bool.and_eq_true] at h
    exact .cons (valRel?_sound h.1) (valRelElts?_sound h.2)
  | _, [], _ :: _, h | _, _ :: _, [], h => by simp [valRelElts?] at h
end

mutual
/-- Completeness of the checker. -/
theorem valRel?_complete {ι : PtrMap} : ∀ {dt : dtyp} {v : dvalue} {w : LLVM2Lean.IR.Val},
    ValRel ι dt v w → valRel? ι dt v w = true
  | _, _, _, .int _ _ => by simp [valRel?, baseRel?]
  | _, _, _, .float _ => by simp [valRel?, baseRel?]
  | _, _, _, .double _ => by simp [valRel?, baseRel?]
  | _, _, _, .ptr _ _ h => by simpa [valRel?, baseRel?] using ptrRel?_complete h
  | _, _, _, .none => by simp [valRel?, baseRel?]
  | _, _, _, .poison _ _ h => by simp [valRel?, baseRel?, h]
  | _, _, _, .struct _ _ _ _ h => by simp [valRel?, valRelFields?_complete h]
  | _, _, _, .arr _ _ _ _ _ ht hl h => by
    simp [valRel?, toTy?_complete ht, hl, valRelElts?_complete h]
  | _, _, _, .vec _ _ _ _ _ ht hl h => by
    simp [valRel?, toTy?_complete ht, hl, valRelElts?_complete h]
theorem valRelFields?_complete {ι : PtrMap} : ∀ {dts : List dtyp} {vs : List dvalue} {ws : List LLVM2Lean.IR.Val},
    ValRelFields ι dts vs ws → valRelFields? ι dts vs ws = true
  | _, _, _, .nil => rfl
  | _, _, _, .cons h hs => by simp [valRelFields?, valRel?_complete h, valRelFields?_complete hs]
theorem valRelElts?_complete {ι : PtrMap} : ∀ {dt : dtyp} {vs : List dvalue} {ws : List LLVM2Lean.IR.Val},
    ValRelElts ι dt vs ws → valRelElts? ι dt vs ws = true
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons h hs => by simp [valRelElts?, valRel?_complete h, valRelElts?_complete hs]
end

instance ValRel.decide (ι : PtrMap) (dt : dtyp) (v : dvalue) (w : LLVM2Lean.IR.Val) :
    Decidable (ValRel ι dt v w) :=
  decidable_of_iff _ ⟨valRel?_sound, valRel?_complete⟩

/-! ## Properties -/

mutual
/-- Related values are typed on both sides: the type has a counterpart, and the LLVM2Lean value
has it. -/
theorem ValRel.hasTy {ι : PtrMap} : ∀ {dt : dtyp} {v : dvalue} {w : LLVM2Lean.IR.Val},
    ValRel ι dt v w → ∃ t, TyRel dt t ∧ w.hasTy t = true
  | _, _, _, .int sz _ => ⟨_, .int sz, by simp⟩
  | _, _, _, .float _ => ⟨_, .fp _ .float rfl, by simp [LLVM2Lean.IR.Val.hasTy, LLVM2Lean.IR.FTy.width]⟩
  | _, _, _, .double _ => ⟨_, .fp _ .double rfl, by simp [LLVM2Lean.IR.Val.hasTy, LLVM2Lean.IR.FTy.width]⟩
  | _, _, _, .ptr _ _ _ => ⟨_, .ptr, rfl⟩
  | _, _, _, .none => ⟨_, .void, rfl⟩
  | _, _, _, .poison _ t h => ⟨t, toTy?_sound h, LLVM2Lean.IR.Val.poisonOf_hasTy t⟩
  | _, _, _, .struct p _ _ _ h => by
    obtain ⟨ts, hts, hw⟩ := ValRelFields.hasTy h
    exact ⟨_, .struct p _ ts hts, by simpa [LLVM2Lean.IR.Val.hasTy] using hw⟩
  | _, _, _, .arr _ _ t _ _ ht hl h => by
    obtain ⟨hlen, hw⟩ := ValRelElts.hasTy h ht
    exact ⟨_, .arr _ _ t ht, by simp [LLVM2Lean.IR.Val.hasTy, hlen, hl, hw]⟩
  | _, _, _, .vec _ _ t _ _ ht hl h => by
    obtain ⟨hlen, hw⟩ := ValRelElts.hasTy h ht
    exact ⟨_, .vec _ _ t ht, by simp [LLVM2Lean.IR.Val.hasTy, hlen, hl, hw]⟩
theorem ValRelFields.hasTy {ι : PtrMap} : ∀ {dts : List dtyp} {vs : List dvalue} {ws : List LLVM2Lean.IR.Val},
    ValRelFields ι dts vs ws → ∃ ts, TyRelList dts ts ∧ LLVM2Lean.IR.Val.haveTys ws ts = true
  | _, _, _, .nil => ⟨[], .nil, rfl⟩
  | _, _, _, .cons h hs => by
    obtain ⟨t, ht, hw⟩ := ValRel.hasTy h
    obtain ⟨ts, hts, hws⟩ := ValRelFields.hasTy hs
    exact ⟨t :: ts, .cons ht hts, by simp [LLVM2Lean.IR.Val.haveTys, hw, hws]⟩
theorem ValRelElts.hasTy {ι : PtrMap} : ∀ {dt : dtyp} {vs : List dvalue} {ws : List LLVM2Lean.IR.Val}
    {t : LLVM2Lean.IR.Ty}, ValRelElts ι dt vs ws → TyRel dt t →
    ws.length = vs.length ∧ LLVM2Lean.IR.Val.allHaveTy ws t = true
  | _, _, _, _, .nil _, _ => ⟨rfl, rfl⟩
  | _, _, _, _, .cons h hs, ht => by
    obtain ⟨t', ht', hw⟩ := ValRel.hasTy h
    obtain rfl := TyRel.unique ht ht'
    obtain ⟨hl, hws⟩ := ValRelElts.hasTy hs ht
    exact ⟨by simp [hl], by simp [LLVM2Lean.IR.Val.allHaveTy, hw, hws]⟩
end

/-- **Poison.** Vellvm's one poison, at a type with a counterpart `t`, is exactly LLVM2Lean's
value with poison in every scalar leaf: for an aggregate, an aggregate of poisons. -/
theorem ValRel.poison_iff {ι : PtrMap} {dt : dtyp} {t : LLVM2Lean.IR.Ty} (ht : TyRel dt t)
    (w : LLVM2Lean.IR.Val) :
    ValRel ι dt (.DVALUE_Base .DVALUE_Poison) w ↔ w = LLVM2Lean.IR.Val.poisonOf t := by
  constructor
  · intro h; cases h with
    | poison _ t' h' => rw [toTy?_complete ht] at h'; cases h'; rfl
  · rintro rfl; exact .poison dt t (toTy?_complete ht)

private abbrev poisonLeaves : LLVM2Lean.IR.Leaves := ⟨fun _ => .poison, .poison⟩

private theorem allHaveTy_eq_replicate {t : LLVM2Lean.IR.Ty} {v : Val}
    (hu : ∀ w : Val, w.hasTy t = true → w = v) :
    ∀ ws : List Val, Val.allHaveTy ws t = true → ws = List.replicate ws.length v
  | [], _ => rfl
  | w :: ws, h => by
    simp only [Val.allHaveTy, Bool.and_eq_true] at h
    have e := allHaveTy_eq_replicate hu ws h.2
    rw [List.length_cons, List.replicate_succ, hu w h.1]; exact congrArg _ e

mutual
/-- At a Vellvm type with no scalar leaves (`dtyp_is_empty`), the counterpart type has exactly one
value, its poison value. -/
theorem empty_unique : ∀ {dt : dtyp} {t : LLVM2Lean.IR.Ty}, TyRel dt t → dtyp_is_empty dt = true →
    ∀ w : Val, w.hasTy t = true → w = Val.poisonOf t
  | _, _, .int _, h, _, _ | _, _, .byte _, h, _, _ | _, _, .ptr, h, _, _ | _, _, .void, h, _, _
  | _, _, .fp _ _ _, h, _, _ => by simp [dtyp_is_empty] at h
  | _, _, .struct p dts ts hts, h, w, hw => by
    rw [dtyp_is_empty.eq_2] at h
    cases w <;> simp [Val.hasTy] at hw
    rename_i ws
    simp only [Val.poisonOf, Val.fill]
    rw [emptyList_unique hts h ws hw]
  | _, _, .arr n dt t ht, h, w, hw => by
    rw [dtyp_is_empty.eq_3] at h
    cases w <;> simp [Val.hasTy] at hw
    rename_i ws
    obtain ⟨hl, hw⟩ := hw
    simp only [Val.poisonOf, Val.fill, Val.agg.injEq]
    rcases Bool.or_eq_true_iff.mp h with h | h
    · cases n with
      | N0 => cases ws <;> simp_all [N.toNat]
      | Npos _ => cases h
    · rw [allHaveTy_eq_replicate (empty_unique ht h) ws hw, hl]; rfl
  | _, _, .vec n dt t ht, h, w, hw => by
    rw [dtyp_is_empty.eq_3] at h
    cases w <;> simp [Val.hasTy] at hw
    rename_i ws
    obtain ⟨hl, hw⟩ := hw
    simp only [Val.poisonOf, Val.fill, Val.vec.injEq]
    rcases Bool.or_eq_true_iff.mp h with h | h
    · cases n with
      | N0 => cases ws <;> simp_all [N.toNat]
      | Npos _ => cases h
    · rw [allHaveTy_eq_replicate (empty_unique ht h) ws hw, hl]; rfl
theorem emptyList_unique : ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty}, TyRelList dts ts →
    dts.all dtyp_is_empty = true →
    ∀ ws : List Val, Val.haveTys ws ts = true → ws = Val.fillList poisonLeaves ts
  | _, _, .nil, _, [], _ => rfl
  | _, _, .nil, _, _ :: _, hw => by simp [Val.haveTys] at hw
  | _, _, .cons _ _, _, [], hw => by simp [Val.haveTys] at hw
  | _, _, .cons ht hts, h, w :: ws, hw => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Val.haveTys, Bool.and_eq_true] at hw
    simp only [Val.fillList]
    rw [empty_unique ht h.1 w hw.1, emptyList_unique hts h.2 ws hw.2]; rfl
end
private theorem fields_poison {ι : PtrMap} : ∀ {dts : List dtyp} {vs : List dvalue} {ws : List Val}
    {ts : List LLVM2Lean.IR.Ty}, ValRelFields ι dts vs ws → TyRelList dts ts →
    fields_all_poison dts vs = true → ws = Val.fillList poisonLeaves ts
  | _, _, _, _, .nil, .nil, _ => rfl
  | _, _, _, _, .cons (v := v) (w := w) h hs, .cons ht hts, hp => by
    simp only [fields_all_poison, Bool.and_eq_true, Bool.or_eq_true] at hp
    rw [Val.fillList, fields_poison hs hts hp.2]
    congr 1
    rcases hp.1 with he | hv
    · obtain ⟨t', ht', hw⟩ := ValRel.hasTy h
      obtain rfl := TyRel.unique ht ht'
      exact empty_unique ht he w hw
    · cases v with
      | DVALUE_Base b => cases b <;> simp [dvalue_is_poison] at hv; exact (ValRel.poison_iff ht w).mp h
      | _ => simp [dvalue_is_poison] at hv

private theorem elts_poison {ι : PtrMap} : ∀ {dt : dtyp} {vs : List dvalue} {ws : List Val}
    {t : LLVM2Lean.IR.Ty}, ValRelElts ι dt vs ws → TyRel dt t →
    vs.all dvalue_is_poison = true → ws = List.replicate ws.length (Val.poisonOf t)
  | _, _, _, _, .nil _, _, _ => rfl
  | _, _, _, _, .cons (v := v) (w := w) h hs, ht, hp => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    have e := elts_poison hs ht hp.2
    rw [List.length_cons, List.replicate_succ]
    rw [← e]; congr 1
    cases v with
    | DVALUE_Base b => cases b <;> simp [dvalue_is_poison] at hp; exact (ValRel.poison_iff ht w).mp h
    | _ => simp [dvalue_is_poison] at hp

/-- **Poison, the aggregate case.** Vellvm's canonicalising constructor of aggregates
(`canonicalize_agg`, `DynamicValues.lean:845`), which turns an aggregate of poisons into the one
`DVALUE_Poison`, preserves `ValRel`: related to an aggregate of poisons before, related to the
same LLVM2Lean value after. -/
theorem ValRel.canonicalize_agg {ι : PtrMap} {dt : dtyp} {vs : List dvalue}
    {w : LLVM2Lean.IR.Val} :
    ValRel ι dt (match dt with
      | .DTYPE_Struct p _ => .DVALUE_Struct p vs
      | .DTYPE_Array b _ _ => .DVALUE_Array b vs
      | .DTYPE_Base _ => .DVALUE_Base .DVALUE_Poison) w →
    ValRel ι dt (Vellvm.Semantics.DynamicValues.canonicalize_agg dt vs) w := by
  intro h
  unfold Vellvm.Semantics.DynamicValues.canonicalize_agg
  split
  · rename_i hp
    obtain ⟨t, ht, -⟩ := ValRel.hasTy h
    refine (ValRel.poison_iff ht w).mpr ?_
    simp only [agg_is_poison, Bool.and_eq_true] at hp
    obtain ⟨-, hp⟩ := hp
    cases dt with
    | DTYPE_Base _ => exact (ValRel.poison_iff ht w).mp h
    | DTYPE_Struct p dts =>
      cases h with
      | struct _ _ _ ws hf =>
        cases ht with
        | struct _ _ ts hts => simp only [Val.poisonOf, Val.fill]; rw [fields_poison hf hts hp]
    | DTYPE_Array b n et =>
      cases h with
      | arr _ _ t' _ ws ht' hl he =>
        cases ht with
        | arr _ _ t ht =>
          obtain rfl := TyRel.unique ht ht'
          have := (ValRelElts.hasTy he ht).1
          simp only [Val.poisonOf, Val.fill]; rw [elts_poison he ht hp, this, hl]; rfl
      | vec _ _ t' _ ws ht' hl he =>
        cases ht with
        | vec _ _ t ht =>
          obtain rfl := TyRel.unique ht ht'
          have := (ValRelElts.hasTy he ht).1
          simp only [Val.poisonOf, Val.fill]; rw [elts_poison he ht hp, this, hl]; rfl
  · cases dt <;> exact h

/-- An integer has exactly one image. (`ValRel` is not functional in general: a pointer without
provenance has several images, `PtrRel`.) -/
theorem ValRel.int_iff {ι : PtrMap} {sz : positive} (x : Vellvm.Numeric.Integers.bit_int sz)
    (w : LLVM2Lean.IR.Val) :
    ValRel ι (.DTYPE_Base (.DTYPE_I sz)) (.DVALUE_Base (.DVALUE_I sz x)) w ↔
      w = .int sz.toNat (.val (Equiv.Bridge.Int.toBV sz x)) := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .int sz x

/-! ## Examples: non-vacuity on corpus results, and mutations

Each value below is the result Vellvm's interpreter records for a corpus program
(`data/vellvm-ocaml/<program>.vellvm-i.json`, "Program terminated with: …"), related to the
LLVM2Lean value of the same bits; each mutation changes one thing and is rejected. All by
`decide`, through the checker. -/

section Examples
open Vellvm.Numeric.Integers (repr)

/-- `third_party/vellvm/tests/llvm-arith/i32/sub_neg.ll`: `sub i32 9, 10` returns `i32 4294967295`. -/
example : ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 4294967295)))) (.int 32 (.val 0xFFFFFFFF)) := by
  decide
/-- Mutation: another constant. -/
example : ¬ ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 4294967295)))) (.int 32 (.val 0xFFFFFFFE)) := by
  decide
/-- Mutation: another width (on the LLVM2Lean side). -/
example : ¬ ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 4294967295)))) (.int 64 (.val 0xFFFFFFFF)) := by
  decide
/-- Mutation: another type (on the Vellvm side). -/
example : ¬ ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_I 64))
    (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 4294967295)))) (.int 32 (.val 0xFFFFFFFF)) := by
  decide
/-- Mutation: a poison result for a defined one. -/
example : ¬ ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 4294967295)))) (.int 32 .poison) := by
  decide

/-- `third_party/vellvm/tests/llvm-arith/i32/shl_nuw.ll`: `add nuw i32 4294967295, 100000` returns
`poison`. -/
example : ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_I 32)) (.DVALUE_Base .DVALUE_Poison)
    (.int 32 .poison) := by decide
/-- Mutation: a defined value for poison. -/
example : ¬ ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_I 32)) (.DVALUE_Base .DVALUE_Poison)
    (.int 32 (.val 0)) := by decide

/-- `third_party/vellvm/tests/llvm-arith/double/max2.ll`: `maxnum(1.0, qNaN)` returns
`double 0x3ff0000000000000`. -/
example : ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_FP .FP_double))
    (.DVALUE_Base (.DVALUE_Double (Bits.b64_of_bits (Z.ofInt 0x3ff0000000000000))))
    (.int 64 (.val 0x3ff0000000000000)) := by decide
/-- Mutation: the qNaN instead (the bug the test pins down). -/
example : ¬ ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_FP .FP_double))
    (.DVALUE_Base (.DVALUE_Double (Bits.b64_of_bits (Z.ofInt 0x3ff0000000000000))))
    (.int 64 (.val 0x7ff8000000000000)) := by decide

/-- `third_party/vellvm/tests/llvm-arith/float/i8_uitofp_float.ll`: `uitofp i8 10 to float` returns
`float 10.0` (printed `0x4024000000000000`, LLVM's double spelling of floats), bits `0x41200000`. -/
example : ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_FP .FP_float))
    (.DVALUE_Base (.DVALUE_Float (Bits.b32_of_bits (Z.ofInt 0x41200000))))
    (.int 32 (.val 0x41200000)) := by decide
/-- Mutation: one bit off. -/
example : ¬ ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_FP .FP_float))
    (.DVALUE_Base (.DVALUE_Float (Bits.b32_of_bits (Z.ofInt 0x41200000))))
    (.int 32 (.val 0x41200001)) := by decide
/-- Mutation: the float at type `double`. -/
example : ¬ ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_FP .FP_double))
    (.DVALUE_Base (.DVALUE_Float (Bits.b32_of_bits (Z.ofInt 0x41200000))))
    (.int 32 (.val 0x41200000)) := by decide

/-- The type `{ i32, i1 }` of `third_party/vellvm/tests/undef/alive2/sadd_overflow.srctgt.ll`
(`@tgt` builds `{ i32 %x, i1 false }`). -/
private def sadd : dtyp := .DTYPE_Struct false [.DTYPE_Base (.DTYPE_I 32), .DTYPE_Base (.DTYPE_I 1)]

example : ValRel PtrMap.empty sadd
    (.DVALUE_Struct false [.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 7))),
      .DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 0)))])
    (.agg [.int 32 (.val 7), .int 1 (.val 0)]) := by decide
/-- Mutation: the packed flag. -/
example : ¬ ValRel PtrMap.empty sadd
    (.DVALUE_Struct true [.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 7))),
      .DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 0)))])
    (.agg [.int 32 (.val 7), .int 1 (.val 0)]) := by decide
/-- Mutation: fields swapped. -/
example : ¬ ValRel PtrMap.empty sadd
    (.DVALUE_Struct false [.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 7))),
      .DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 0)))])
    (.agg [.int 1 (.val 0), .int 32 (.val 7)]) := by decide
/-- The poison of `{ i32, i1 }` (`@src` with an overflow) is the aggregate of poisons. -/
example : ValRel PtrMap.empty sadd (.DVALUE_Base .DVALUE_Poison)
    (.agg [.int 32 .poison, .int 1 .poison]) := by decide
/-- Mutation: one leaf defined. -/
example : ¬ ValRel PtrMap.empty sadd (.DVALUE_Base .DVALUE_Poison)
    (.agg [.int 32 .poison, .int 1 (.val 0)]) := by decide

/-- A vector `<2 x i32>` is a `vec`, an array `[2 x i32]` an `agg`. -/
example : ValRel PtrMap.empty (.DTYPE_Array true (N.ofNat 2) (.DTYPE_Base (.DTYPE_I 32)))
    (.DVALUE_Array true [.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1))),
      .DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 2)))])
    (.vec [.int 32 (.val 1), .int 32 (.val 2)]) := by decide
/-- Mutation: the vector flag. -/
example : ¬ ValRel PtrMap.empty (.DTYPE_Array true (N.ofNat 2) (.DTYPE_Base (.DTYPE_I 32)))
    (.DVALUE_Array true [.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1))),
      .DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 2)))])
    (.agg [.int 32 (.val 1), .int 32 (.val 2)]) := by decide
/-- Mutation: the length in the type. -/
example : ¬ ValRel PtrMap.empty (.DTYPE_Array true (N.ofNat 3) (.DTYPE_Base (.DTYPE_I 32)))
    (.DVALUE_Array true [.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1))),
      .DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 2)))])
    (.vec [.int 32 (.val 1), .int 32 (.val 2)]) := by decide

/-- Pointers: allocation `1` is LLVM2Lean's block `3`, starting at Vellvm address `1000`; the
pointer `1008` of allocation `1` is offset `8` in block `3`. -/
private def ι₀ : PtrMap := PtrMap.ofList [(N.ofNat 1, 3, Z.ofInt 1000)]

example : ValRel ι₀ (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 1008, some [N.ofNat 1])))
    (.ptr (.val ⟨3, 8, []⟩)) := by decide
/-- Mutation: another provenance. -/
example : ¬ ValRel ι₀ (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 1008, some [N.ofNat 2])))
    (.ptr (.val ⟨3, 8, []⟩)) := by decide
/-- Mutation: another offset. -/
example : ¬ ValRel ι₀ (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 1008, some [N.ofNat 1])))
    (.ptr (.val ⟨3, 0, []⟩)) := by decide
/-- Mutation: the wildcard provenance of `inttoptr` is not a pointer into a block. -/
example : ¬ ValRel ι₀ (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 1008, none)))
    (.ptr (.val ⟨3, 8, []⟩)) := by decide
/-- The null pointer. -/
example : ValRel ι₀ (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 0, some []))) (.ptr (.val LLVM2Lean.IR.Ptr.null)) := by
  decide

/-- `inttoptr`'s wildcard provenance is an address without provenance
(`third_party/vellvm/tests/ub/provenance.ll`, `@inttoptr_roundtrip_ok`), whatever LLVM2Lean records
of its contributors. -/
example : ValRel ι₀ (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 1008, none)))
    (.ptr (.noprov 1008 (some ⟨3, 8, []⟩) true)) := by decide
/-- Mutation: another address. -/
example : ¬ ValRel ι₀ (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 1008, none)))
    (.ptr (.noprov 1000 none false)) := by decide
/-- A runtime `inttoptr` result carries the stamp of what its cast saw (`PPtr.stampIn`,
`StG.i2pStamp`, `Sem/Resolve.lean:187-194`); `PtrRel` relates it whatever the stamp. -/
example : ValRel ι₀ (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 1008, none)))
    (.ptr (.noprov 1008 (some ⟨3, 8, []⟩) true (some ⟨[3], 1008⟩))) := by decide
/-- Mutation: the stamp does not relax the address, which must still agree. -/
example : ¬ ValRel ι₀ (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 1008, none)))
    (.ptr (.noprov 1000 none false (some ⟨[3], 1008⟩))) := by decide
/-- Empty provenance, also an address without provenance (`noprovNil`). -/
example : ValRel ι₀ (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 16, some []))) (.ptr (.noprov 16 none false)) := by
  decide
/-- `inttoptr (i64 0 to ptr)`, which LLVM2Lean folds to `null`
(`../../llvm2lean/corpus/neg/cases/alias-folds-to-null.ll`) and Vellvm evaluates to
`(0, none)` (`wildNull`). -/
example : ValRel ι₀ (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 0, none))) (.ptr (.val LLVM2Lean.IR.Ptr.null)) := by
  decide
/-- A `getelementptr i8, ptr inttoptr (i64 0 to ptr), i64 8` (review 2, F9): Vellvm keeps the
wildcard provenance (`(8, none)`), LLVM2Lean moves in the null block (`⟨0, 8, []⟩`). -/
example : ValRel ι₀ (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 8, none))) (.ptr (.val ⟨0, 8, []⟩)) := by decide
/-- Mutation: another offset in the null block. -/
example : ¬ ValRel ι₀ (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 8, none))) (.ptr (.val ⟨0, 16, []⟩)) := by decide
/-- Mutation: a wildcard address is not a pointer of an allocated block. -/
example : ¬ ValRel ι₀ (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 1008, none))) (.ptr (.val ⟨3, 8, []⟩)) := by decide
/-- Mutation: an allocation that `ι` does not map. -/
example : ¬ ValRel PtrMap.empty (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 1008, some [N.ofNat 1])))
    (.ptr (.val ⟨3, 8, []⟩)) := by decide
/-- Mutation: a pointer with a root (`tags ≠ []`). -/
example : ¬ ValRel ι₀ (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 1008, some [N.ofNat 1])))
    (.ptr (.val ⟨3, 8, [.env]⟩)) := by decide
/-- Mutation: a poison pointer for a defined one. -/
example : ¬ ValRel ι₀ (.DTYPE_Base .DTYPE_Pointer)
    (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 1008, some [N.ofNat 1]))) (.ptr .poison) := by decide

/-- A NaN keeps its payload: `third_party/vellvm/tests/llvm-arith/double/max4.ll` returns the sNaN
`double 0x7ff0000000000001`. -/
example : ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_FP .FP_double))
    (.DVALUE_Base (.DVALUE_Double (Bits.b64_of_bits (Z.ofInt 0x7ff0000000000001))))
    (.int 64 (.val 0x7ff0000000000001)) := by decide
/-- Mutation: the quiet NaN, another payload. -/
example : ¬ ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_FP .FP_double))
    (.DVALUE_Base (.DVALUE_Double (Bits.b64_of_bits (Z.ofInt 0x7ff0000000000001))))
    (.int 64 (.val 0x7ff8000000000000)) := by decide

/-- Mutation: `DVALUE_I 8` at `DTYPE_I 32` (`third_party/vellvm/tests/llvm-arith/i8/udiv.ll` returns
`i8 1`). -/
example : ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_I 8))
    (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt 1)))) (.int 8 (.val 1)) := by decide
example : ¬ ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt 1)))) (.int 8 (.val 1)) := by decide

/-- Poison at a vector `<2 x i32>` is a vector of poisons; mutation: an array of poisons. -/
example : ValRel PtrMap.empty (.DTYPE_Array true (N.ofNat 2) (.DTYPE_Base (.DTYPE_I 32)))
    (.DVALUE_Base .DVALUE_Poison) (.vec [.int 32 .poison, .int 32 .poison]) := by decide
example : ¬ ValRel PtrMap.empty (.DTYPE_Array true (N.ofNat 2) (.DTYPE_Base (.DTYPE_I 32)))
    (.DVALUE_Base .DVALUE_Poison) (.agg [.int 32 .poison, .int 32 .poison]) := by decide

/-- `ret void` (120 programs end with `none`). -/
example : ValRel PtrMap.empty (.DTYPE_Base .DTYPE_Void) (.DVALUE_Base .DVALUE_None) .unit := by
  decide
/-- Related to nothing: `DVALUE_Iptr`. -/
example : ¬ ValRel PtrMap.empty (.DTYPE_Base .DTYPE_Iptr)
    (.DVALUE_Base (.DVALUE_Iptr (Z.ofInt 0))) (.int 64 (.val 0)) := by decide

end Examples

end Equiv.Bridge
