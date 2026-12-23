import Equiv.Whole.F4

/-!
# LLVM2Lean's UB-freedom discharges `RunHypF4`'s UB conjuncts (statements only)

**Status: statements only**. Every lemma below is stated as a `Prop`-valued `def …_stmt`; no
proof is attempted and there is no `sorry`.

## (a) UB-freedom, run-outcome form

`UBFreeL m file`: at every `LibOk` oracle, LLVM2Lean's run of `main` (`runL`, the run
`llvm2lean-run` makes: `startL`'s arguments, then `Module.call` through `runSetup`) does not end
in UB. It is a property of LLVM2Lean's module alone. A run that diverges, returns, exits,
or ends in `oom`, `unsupported` or `illFormed` is UB-free by this definition. The program-logic form
(vcgen/WP) is not used.

## (b) One lemma per `RunHypF4` conjunct that LLVM2Lean treats as UB

Each lemma's shape is `Setting p m file → UBFreeL m file → Kept p → X p` (all kept premises, so
the prefix lock may pass every non-UB `Bad4` kind). A Vellvm position that is `Bad` in a
conjunct's sense is reached by the lockstep simulation before LLVM2Lean's run ends, and the
LLVM2Lean step related to it is UB. So UB-freedom excludes it, *where LLVM2Lean's rule is at least
as strict as the run hypothesis*. Where it is not, the conjunct splits: the part that follows is a
lemma here, and the part that does not stays a premise of `equiv_F4_of_ubfree`, with a rule-6
program showing why.

| conjunct | verdict | LLVM2Lean's rule | why / witness |
|---|---|---|---|
| `RunF3On4`, `AccessInRange`, `BadRange` (D-0045) | **does not follow**, premise `AccessInRange64`; `accessInRange4_iff` (proved) | none: offsets wrap mod `2^64` | `D0045.runL_d45`: `ret 42`, Vellvm UB |
| `RunF3On4`, `AccessInRange`, `BadAllocEnd` (D-0026) | **follows for globals and scalar/array/struct `alloca`s and `malloc`; not for a vector `alloca` whose store size is below its alloc size**: premise `AllocEndVec` | \"out-of-bounds access\" (`Mem.lean:778`) against the block's alloc size | `allocend_v3i8.ll`: `alloca <3 x i8>`, byte 3: Vellvm UB (3-byte block), LLVM2Lean `ret 7` (4-byte block) |
| `RunF3On4`, `AlignedRun` (D-0009, D-0050, D-0053) | **follows outside `BadAlignL`** (`AlignedProved`); premise `AlignedRunL` for the positions where `k` divides the offset and an alignment LLVM2Lean gives the block (`AlignLCand`: a global's `Ty.globalAlign`, an unaligned `alloca`'s `Ty.prefAlign`), so LLVM2Lean is defined; `alignedRun4_iff` (proved) | "misaligned access" (`Mem.lean:779`, `alignsAt` over every layout) | three sources: `align_bigglobal.ll` (global over 128 bits, `ret 67305985`), `align_structglobal.ll` (`{i32, i32}` global, `ret 1`), `D-0053.ll` (`{i8}` global, `ret 5`; `GlobalAlignF4.not_alignedOn4_d53` (BadAlign at the `load i8 @g, align 8` position; also `not_runF3On4_d53`, via the shared `badAlign_logG_global`)), `D-0050.ll` (`alloca {i8}`, `ret 5`, `D0050.runL_d50`) |
| `NoConstWrite` (D-0008) | follows | \"store to read-only memory\" (`Mem.lean:777`) | mutation `constwrite.ll` (UB at `Orc.zero`) |
| `IntrAccessOk`, constant-write and allocation-end disjuncts | follow (allocation end: the same `AllocEndVec` caveat) | `memsetExec`/`memcpyExec` check the block | `IntrF4Examples.const_ub` |
| `IntrAccessOk`, `[0, 2^64)` disjunct | **does not follow**, premise `IntrRange64`; `intrAccessOk_iff` (proved) | wraps, as D-0045 | as D-0045 |
| `FreeOk` (D-0042) | follows | `Mem.free` (`Mem.lean:1312-1324`): \"double free\", \"not the start of its block\", non-heap | `dfree_direct.ll` (UB \"double free\") |
| `PutsDefined` (D-0049) | follows | `readCStr` (`CStr.lean:47-51`): UB on a poison/uninit byte | `differences/D-0049.ll` |
| `RunF3On4`, `InboundsInObject` (D-0007) | **kept**, premise `InboundsInObject4` | none: an out-of-object flagged `gep` is poison, not UB | D-0007 |
| `RunF3On4`, `MemBound` (`alloca` budget) | **kept**, premise `MemBound4` | `oom`, not UB | - |
| `MallocBound` (H2) | **kept**, premise `GlueF4.MallocBound` | `oom`, not UB | - |

`RunF3On4` is split at the granularity of `RunHypF3.Bad`'s four disjuncts by `runF3On4_iff`
(proved): `AccessInRange4 ∧ InboundsInObject4 ∧ AlignedRun4 ∧ MemBound4`.

## (c) The corollary

`equiv_F4_of_ubfree_stmt`: `equiv_F4` with `NoConstWrite`, `PutsDefined`, `FreeOk`, the
`BadAllocEnd`/aligned/constant parts of `RunF3On4` and `IntrAccessOk` replaced by `UBFreeL`;
`InboundsInObject4`, `MemBound4`, `MallocBound`, `AccessInRange64`, `IntrRange64`, `AllocEndVec`
and `AlignedRunL` kept. Each split conjunct is `proved part ∧ residual` (`accessInRange4_iff`,
`alignedRun4_iff`, `intrAccessOk_iff`, proved; `AllocEndVec` is a static restriction with the
mutation `allocend_v3i8.ll`), so no part is dropped silently.

## Rule 6

* Instance: `ubfree_global_array_stmt`, `UBFreeL` on `data/p3d-programs/F4/global_array.ll`
  (Vellvm `i32 50`; LLVM2Lean returns at every `LibOk` oracle).
* Mutation: `not_ubfree_constwrite_stmt`, `¬ UBFreeL` on `docs/hypotheses/ubfree/constwrite.ll`
  (UB \"store to read-only memory\" at `Orc.zero`, which is `LibOk`; `UBFreeF4Examples.cw_ub`,
  proved).
* Witnesses that the kept premises are needed (in F4, defined in LLVM2Lean, `Bad` in Vellvm):
  `AlignedRunL`: `align_bigglobal.ll` (`big_ret`), `D-0050.ll` (`inF4_d50`, `D0050.runL_d50`),
  `D-0053.ll` (`GlobalAlignF4.not_alignedOn4_d53` (BadAlign at the `load i8 @g, align 8`
  position; also `not_runF3On4_d53`, via the shared `badAlign_logG_global`)); `AllocEndVec`:
  `allocend_v3i8.ll` (`v3_ret`); `AccessInRange64`/`IntrRange64`: D-0045's `runL_d45`. Control:
  `allocend_structpad_ctl.ll` (struct tail padding is inside both blocks, `stp_ret`).
-/

namespace Equiv.Whole.UBFreeF4

open Equiv.Bridge (PtrMap)
open Equiv.Fragment (InF4)
open Equiv.Corr (CorrP)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos EvalTo ptrOf headAccess Reach)
open Equiv.Whole.GlueF4 (Reach4 withLogG logG BadIntrAccess headMemIntr intrAccesses)

set_option autoImplicit false

/-! ## (a) UB-freedom of LLVM2Lean's run, run-outcome form -/

/-- **LLVM2Lean's run of `m` has no UB** at any `LibOk` oracle: `startL`'s `main` and arguments,
then `runL`, never end in `.error (.ub why)`. -/
def UBFreeL (m : LLVM2Lean.IR.Module) (file : String) : Prop :=
  ∀ f args, startL m file = some (f, args) → ∀ o, LibOk m file o →
    ∀ evs why s, runL m f args o ≠ .ret evs (.error (.ub why), s)

/-! ## The split predicates

Each splits a `Bad` predicate of `RunHypF3`/`GlueF4` into the part LLVM2Lean rejects as UB and the
part it does not. They are read over F4's machine (`Reach4`, `withLogG`), as `RunF3On4` is. -/

/-- A vector type whose byte size is not a power of two (`<3 x i8>`, `<3 x i16>`): Vellvm's
`alloca` of it allocates and logs the store size, LLVM2Lean's the alloc size (rounded up to the
power of two), so LLVM2Lean's block is larger (D-0026). Every other F4 memory type has the same
size on both sides (`FragmentX.layoutPF`; globals are `padFree`; `malloc` sizes are bytes). -/
def vecPad : typ → Bool
  | TYPE_Vector n (TYPE_I sz) =>
      let b := n.toNat * (sz.toNat / 8)
      !(b > 0 && b &&& (b - 1) == 0)
  | _ => false

/-- **`AllocEndVec`** (static, decidable): no `alloca` of `p` has a `vecPad` type. Where it fails,
an access past Vellvm's allocation can be inside LLVM2Lean's (`allocend_v3i8.ll`). -/
def allocEndVec (p : Equiv.Fragment.Prog) : Bool :=
  (Equiv.Fragment.defs p).all fun d => (Equiv.FragX.blocksOf d).all fun b => b.blk_code.all fun
    | ((_, INSTR_Alloca t _), _) => !vecPad t
    | _ => true

/-- **LLVM2Lean's block alignment for the allocation `aid` at `x` may be `a`** (D-0009, D-0050,
D-0053). Vellvm logs `declAlign t anns`, which for an aggregate is its fields' (elements') largest
preferred alignment, while LLVM2Lean places the block at a larger alignment in two F4 cases:
* a **global** `g` without `align` (F4 has none, D-0002): `Global.blockAlign` is
  `Ty.globalAlign` of its type for a definition with an initialiser that is not `odr`
  (`Run.lean:55-58`): a struct at least 8 (`Ty.prefAlign`, `DataLayout.lean:150-153`), a type over
  128 bits 16 (`:160`); otherwise (`linkonce_odr`/`weak_odr`) its ABI alignment, which divides
  `globalAlign`. `AlignLCand` takes `globalAlign` whenever there is an initialiser, ignoring `odr`:
  a deliberate superset, so the residual is conservative;
* an **`alloca` without `align`** of `t`: `t.prefAlign` (`Func.lean:1377`), so a struct, or an
  array of structs, at least 8 (D-0050). The allocation is not traced to its instruction: any
  `alloca` of `q` without `align` whose Vellvm alignment is the logged one counts, so this side is
  an over-approximation (the residual premise is conservative, never too weak).
`malloc` (16 in LLVM2Lean, 8 in Vellvm, D-0039) needs no case: F4's accesses have `align ≤ 8`
(`FragmentX.alignOk`), which divides 8.

Why over-approximating is sound: a larger `AlignLCand` makes `BadAlignL` larger,
so the kept premise `AlignedRunL` is stronger and the proved part `AlignedProved` weaker. A
`BadAlignL` position where LLVM2Lean's real block alignment is in fact smaller than the candidate
is a misaligned access in LLVM2Lean, so it already falsifies `UBFreeL` once the prefix lock holds;
nothing is lost. The tie to LLVM2Lean's real alignment is proved below:
`blockAlign_eq_alignLCand_global` and `allocaAlign_eq_alignLCand`;
tracing the run's allocation `aid` to its instruction is part of the converse. -/
def AlignLCand (q : mcfg dtyp) (x : VPos) (aid : N) (le : Equiv.Whole.RunHypF3.LogE) (a : Nat) :
    Prop :=
  (∃ (g : global dtyp) (gv : dvalue) (gaddr : Z) (u : LLVM2Lean.IR.Ty),
      g ∈ q.m_globals ∧ Maps.lookup g.g_ident (globals x.st) = some gv ∧
      ptrOf gv = some (gaddr, aid) ∧ Equiv.Bridge.toTy? g.g_typ = some u ∧
      a = (if g.g_exp.isSome then u.globalAlign else u.abiAlign)) ∨
  (x.log aid = some le ∧
    ∃ (d : definition dtyp (cfg dtyp)) (b : block dtyp) (iid : instr_id) (t : dtyp)
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (u : LLVM2Lean.IR.Ty),
      d ∈ q.m_definitions ∧ b ∈ (df_instrs d).blks ∧ ((iid, INSTR_Alloca t anns), md) ∈ b.blk_code ∧
      Vellvm.Semantics.Attributes.explicit_alignment anns = none ∧
      le.align = Equiv.Whole.RunHypF3.declAlign t anns ∧
      Equiv.Bridge.toTy? t = some u ∧ a = u.prefAlign)

/-- **Tie, globals**: for a global related by `Corr`
(`GlobalRel`: not `odr`, no section) without `align` (F4, D-0002), LLVM2Lean's real block alignment
`Global.blockAlign` (`Run.lean:55-58`, the alignment `initModule` passes to `Op.alloc`,
`MemModel/Init.lean:82`) is exactly `AlignLCand`'s global case. -/
theorem blockAlign_eq_alignLCand_global (m : LLVM2Lean.IR.Module) (g : global dtyp)
    (gl : LLVM2Lean.IR.Global) (h : Equiv.Corr.GlobalRel m g gl)
    (hna : Vellvm.Utils.ListUtil.find_option ann_align g.g_annotations = none) :
    Equiv.Bridge.toTy? g.g_typ = some gl.ty ∧
      gl.blockAlign = (if g.g_exp.isSome then gl.ty.globalAlign else gl.ty.abiAlign) := by
  obtain ⟨_, ht, _, _, _, ⟨e, c, he, hc, _⟩, _, hal, _, _, _, _, hodr⟩ := h
  rw [hna] at hal
  refine ⟨Equiv.Bridge.toTy?_complete ht, ?_⟩
  simp [LLVM2Lean.IR.Global.blockAlign, hal, hc, hodr, he]

/-- **Tie, `alloca`s**: an `alloca` related by `Corr`
(`InstRel.alloca`) without `align` gets LLVM2Lean alignment `t.prefAlign`
(`Frontend/Elab/Func.lean:1377`, `align.getD t.prefAlign`, passed to `Mem.alloca`), which is
`AlignLCand`'s `alloca` case. With `align a`, both sides use `a` (`AlignRel`), so Vellvm's log is
LLVM2Lean's alignment and no `BadAlignL` position arises. `malloc` (16 in LLVM2Lean) needs no case:
F4's accesses have `k ≤ 8`, and `k ∣ 8 ∣ 16`. -/
theorem allocaAlign_eq_alignLCand (m : LLVM2Lean.IR.Module) (sc : Equiv.Corr.Scope)
    (x : Equiv.Corr.LocalId) (dt : dtyp) (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (t : LLVM2Lean.IR.Ty) (cw : Nat) (count : LLVM2Lean.IR.Opd) (a : Nat) (d : Bool)
    (h : Equiv.Corr.InstRel m sc (.IId x) (.INSTR_Alloca dt anns) md (.alloca t cw count a d))
    (hna : Vellvm.Semantics.Attributes.explicit_alignment anns = none) :
    Equiv.Bridge.toTy? dt = some t ∧ a = t.prefAlign := by
  cases h with
  | alloca ht _ _ hal =>
    refine ⟨Equiv.Bridge.toTy?_complete ht, ?_⟩
    unfold Equiv.Corr.AlignRel at hal
    unfold Vellvm.Semantics.Attributes.explicit_alignment at hna
    cases hf : Vellvm.Utils.ListUtil.find_option ann_align anns with
    | none => rw [hf] at hal; simpa using hal
    | some v => rw [hf] at hna; simp [Vellvm.Numeric.Rocqlib.option_map] at hna

/-- **`AlignedRunL`'s positions**: a `BadAlign` access (over `logG`)
whose access alignment `k` does not divide Vellvm's logged alignment, while `k` divides the offset
and an alignment LLVM2Lean may give the block (`AlignLCand`), so that LLVM2Lean's `alignsAt` can
hold and the access is defined there. Sources: a global over 128 bits (`align_bigglobal.ll`), a
small struct global (D-0053, `D-0053.ll`, `align_structglobal.ll` `{i32, i32}`), a struct `alloca` without `align` (D-0050,
`D-0050.ll`). -/
def BadAlignL (q : mcfg dtyp) (F : FTab) (x : VPos) : Prop :=
  ∃ t k du e v addr aid le a, headAccess x = some (t, k, du, e) ∧ EvalTo F (some du) e x.st v ∧
    ptrOf v = some (addr, aid) ∧ logG q x aid = some le ∧
    ¬ (k.toNat ∣ le.align.toNat) ∧ (k.toNat : Int) ∣ addr.toInt - le.base.toInt ∧
    AlignLCand q x aid le a ∧ k.toNat ∣ a

/-- **`BadIntrRange`**: `BadIntrAccess`'s `[0, 2^64)` disjunct (D-0045 for the intrinsics). -/
def BadIntrRange (F : FTab) (x : VPos) : Prop :=
  ∃ (i : LLVM2Lean.IR.Intrinsic) (args : List (dtyp × exp dtyp)) (a : dtyp × exp dtyp) (w : Bool)
      (tl : dtyp) (el : exp dtyp) (lv : dvalue) (lb : dvalue_base) (v : dvalue) (addr : Z) (aid : N),
    headMemIntr x = some (i, args) ∧ (a, w) ∈ intrAccesses i args ∧ args[2]? = some (tl, el) ∧
    EvalTo F (some tl) el x.st lv ∧
    dvalue_to_dvalue_base lv = Vellvm.Semantics.EOU.raise_ret lb ∧
    0 < (dvalue_base_int_unsigned lb).toInt ∧
    EvalTo F (some a.1) a.2 x.st v ∧ ptrOf v = some (addr, aid) ∧
    ¬ (0 ≤ addr.toInt ∧ addr.toInt + (dvalue_base_int_unsigned lb).toInt ≤ 2 ^ 64)

/-! ## The premises that stay (over F4's machine) -/

/-- D-0045 for `load`/`store`: LLVM2Lean wraps, so it is not UB there. -/
def AccessInRange64 (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4 p F x → ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG (Equiv.Corr.lower p) x)

/-- D-0045 for the memory intrinsics. -/
def IntrRange64 (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4 p F x → ¬ BadIntrRange F x

/-- D-0026 for a vector `alloca` (store size below alloc size): defined in LLVM2Lean. -/
def AllocEndVec (p : Equiv.Fragment.Prog) : Prop := allocEndVec p = true

/-- D-0009/D-0050/D-0053 where LLVM2Lean's block is more aligned than Vellvm's log: defined in
LLVM2Lean (`BadAlignL`). -/
def AlignedRunL (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4 p F x → ¬ BadAlignL (Equiv.Corr.lower p) F x

/-- D-0007: an out-of-object flagged `gep` is poison, not UB, in LLVM2Lean. -/
def InboundsInObject4 (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4 p F x → ¬ Equiv.Whole.RunHypF3.BadInbounds F (withLogG (Equiv.Corr.lower p) x)

/-- `MemBound` (the `alloca`s): `oom`, not UB, in LLVM2Lean. -/
def MemBound4 (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4 p F x → ¬ Equiv.Whole.RunHypF3.BadBound F (withLogG (Equiv.Corr.lower p) x)

/-! ## Full conjunct = proved part ∧ residual

Each split conjunct is the conjunction of the part the lemmas prove from `UBFreeL` and the residual
premise, so dropping the residual from `RunHypF4` is visible and sound. The proved part is read as
the `Bad` predicate *minus* the residual's positions, which is exactly the remainder. These
decompositions are logic only and are proved here; the lemmas in (b) are statements. -/

/-- `AccessInRange` read over F4's machine (`RunF3On4`'s `BadAccess` disjunct). -/
def AccessInRange4 (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4 p F x → ¬ Equiv.Whole.RunHypF3.BadAccess F (withLogG (Equiv.Corr.lower p) x)

/-- `AccessInRange`'s proved part: no `BadAllocEnd` (from `UBFreeL`, `AllocEndVec`,
`AccessInRange64`). -/
def AllocEndOk4 (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4 p F x → ¬ Equiv.Whole.RunHypF3.BadAllocEnd F (withLogG (Equiv.Corr.lower p) x)

/-- `AlignedRun` read over F4's machine (`RunF3On4`'s `BadAlign` disjunct). -/
def AlignedRun4 (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4 p F x → ¬ Equiv.Whole.RunHypF3.BadAlign F (withLogG (Equiv.Corr.lower p) x)

/-- `AlignedRun`'s proved part: no `BadAlign` position outside `BadAlignL`. -/
def AlignedProved (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4 p F x →
    ¬ (Equiv.Whole.RunHypF3.BadAlign F (withLogG (Equiv.Corr.lower p) x) ∧
      ¬ BadAlignL (Equiv.Corr.lower p) F x)

/-- `IntrAccessOk`'s proved part: no `BadIntrAccess` position outside `BadIntrRange` (the
constant-write and allocation-end disjuncts). -/
def IntrRestOk (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4 p F x →
    ¬ (BadIntrAccess (Equiv.Corr.lower p) F x ∧ ¬ BadIntrRange F x)

/-- `BadAlignL` is a `BadAlign` position (the residual is part of the conjunct). -/
theorem badAlign_of_badAlignL {q : mcfg dtyp} {F : FTab} {x : VPos} (h : BadAlignL q F x) :
    Equiv.Whole.RunHypF3.BadAlign F (withLogG q x) := by
  obtain ⟨t, k, du, e, v, addr, aid, le, _a, h1, h2, h3, h4, h5, _⟩ := h
  exact ⟨t, k, du, e, v, addr, aid, le, h1, h2, h3, h4, fun h => h5 h.1⟩

/-- `BadIntrRange` is a `BadIntrAccess` position. -/
theorem badIntrAccess_of_range {q : mcfg dtyp} {F : FTab} {x : VPos} (h : BadIntrRange F x) :
    BadIntrAccess q F x := by
  obtain ⟨i, args, a, w, tl, el, lv, lb, v, addr, aid, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨i, args, a, w, tl, el, lv, lb, v, addr, aid, h1, h2, h3, h4, h5, h6, h7, h8, .inl h9⟩

/-- **`AccessInRange` = `AccessInRange64` ∧ `AllocEndOk4`** (D-0045 residual). -/
theorem accessInRange4_iff (p : Equiv.Fragment.Prog) :
    AccessInRange4 p ↔ AccessInRange64 p ∧ AllocEndOk4 p :=
  ⟨fun h => ⟨fun F x hx hb => h F x hx (.inl hb), fun F x hx hb => h F x hx (.inr hb)⟩,
   fun ⟨h1, h2⟩ F x hx hb => hb.elim (h1 F x hx) (h2 F x hx)⟩

/-- **`AlignedRun` = `AlignedProved` ∧ `AlignedRunL`** (D-0009/D-0050/D-0053 residual). -/
theorem alignedRun4_iff (p : Equiv.Fragment.Prog) :
    AlignedRun4 p ↔ AlignedProved p ∧ AlignedRunL p :=
  ⟨fun h => ⟨fun F x hx hb => h F x hx hb.1,
      fun F x hx hb => h F x hx (badAlign_of_badAlignL hb)⟩,
   fun ⟨h1, h2⟩ F x hx hb => h1 F x hx ⟨hb, h2 F x hx⟩⟩

/-- **`IntrAccessOk` = `IntrRange64` ∧ `IntrRestOk`** (D-0045 residual for the intrinsics). -/
theorem intrAccessOk_iff (p : Equiv.Fragment.Prog) :
    GlueF4.IntrAccessOk p ↔ IntrRange64 p ∧ IntrRestOk p :=
  ⟨fun h => ⟨fun F x hx hb => h F x hx (badIntrAccess_of_range hb),
      fun F x hx hb => h F x hx hb.1⟩,
   fun ⟨h1, h2⟩ F x hx hb => h2 F x hx ⟨hb, h1 F x hx⟩⟩

/-- **`RunF3On4` = its four `RunHypF3.Bad` disjuncts**: `AccessInRange`
and `AlignedRun` are discharged where they follow (with their residuals above), `InboundsInObject`
(D-0007) and `MemBound` stay premises. -/
theorem runF3On4_iff (p : Equiv.Fragment.Prog) :
    GlueF4.RunF3On4 p ↔ AccessInRange4 p ∧ InboundsInObject4 p ∧ AlignedRun4 p ∧ MemBound4 p :=
  ⟨fun h => ⟨fun F x hx hb => h F x hx (.inl hb), fun F x hx hb => h F x hx (.inr (.inl hb)),
      fun F x hx hb => h F x hx (.inr (.inr (.inl hb))),
      fun F x hx hb => h F x hx (.inr (.inr (.inr hb)))⟩,
   fun ⟨h1, h2, h3, h4⟩ F x hx hb =>
     hb.elim (h1 F x hx) fun hb => hb.elim (h2 F x hx) fun hb => hb.elim (h3 F x hx) (h4 F x hx)⟩

/-! **`AllocEndOk4`'s residual is static** (D-0026): `AllocEndVec` is not a position predicate, so
the decomposition is the implication the lemma states (`accessAllocEnd_of_ubfree_stmt`), with the
mutation `allocend_v3i8.ll` showing it is needed; `AllocEndVec` restricts programs, never positions
`UBFreeL` already excludes. -/

/-- The premises every lemma below may use besides `UBFreeL`: the setting of `equiv_F4`. -/
def Setting (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String) : Prop :=
  InF4 p ∧ Equiv.Corr.scalarParamsD p = true ∧ CorrP p m ∧ FileOk file ∧ GlueF3.ArgcFileOk m file

/-- The premises that stay, together. -/
def Kept (p : Equiv.Fragment.Prog) : Prop :=
  InboundsInObject4 p ∧ MemBound4 p ∧ GlueF4.MallocBound p ∧ AccessInRange64 p ∧ IntrRange64 p ∧
    AllocEndVec p ∧ AlignedRunL p

/-! ## (b) One lemma per conjunct (statements) -/

/-- **AccessInRange, allocation-end part** (D-0026): no `BadAllocEnd` over `logG`, given
`AllocEndVec` and `AccessInRange64` (an access that wraps can land in another block). -/
def accessAllocEnd_of_ubfree_stmt : Prop :=
  ∀ p m file, Setting p m file → UBFreeL m file → Kept p → AllocEndOk4 p

/-- **AlignedRun's proved part** (D-0009): every `BadAlign` position over `logG` is a `BadAlignL`
one (`BadAlign → BadAlignL ∨ ¬ UB-free`). With `alignedRun4_iff` and
`AlignedRunL`, `AlignedRun4` follows. -/
def alignedRun_of_ubfree_stmt : Prop :=
  ∀ p m file, Setting p m file → UBFreeL m file → Kept p → AlignedProved p

/-- **NoConstWrite** (D-0008). -/
def noConstWrite_of_ubfree_stmt : Prop :=
  ∀ p m file, Setting p m file → UBFreeL m file → Kept p → GlueF4.NoConstWrite p

/-- **IntrAccessOk's proved part** (constant-write and allocation-end disjuncts), given
`AllocEndVec` and `IntrRange64` (a wrapped range can land in another block). With
`intrAccessOk_iff`, `IntrAccessOk` follows. -/
def intrAccessOk_of_ubfree_stmt : Prop :=
  ∀ p m file, Setting p m file → UBFreeL m file → Kept p → IntrRestOk p

/-- **FreeOk** (D-0042's run-time forms). -/
def freeOk_of_ubfree_stmt : Prop :=
  ∀ p m file, Setting p m file → UBFreeL m file → Kept p → GlueF4.FreeOk p

/-- **PutsDefined** (D-0049). -/
def putsDefined_of_ubfree_stmt : Prop :=
  ∀ p m file, Setting p m file → UBFreeL m file → Kept p → GlueF4.PutsDefined p

/-- `RunF3On4` from its four parts (to be proved with the lemmas: `RunHypF3.Bad` is
`BadAccess ∨ BadInbounds ∨ BadAlign ∨ BadBound`). -/
def runF3On4_of_ubfree_stmt : Prop :=
  ∀ p m file, Setting p m file → UBFreeL m file → Kept p → GlueF4.RunF3On4 p

/-- `RunHypF4` from `UBFreeL` and the kept premises: the six lemmas together. -/
def runHypF4_of_ubfree_stmt : Prop :=
  ∀ p m file, Setting p m file → UBFreeL m file → Kept p → GlueF4.RunHypF4 p

/-! ## (c) The corollary -/

/-- **`equiv_F4_of_ubfree`**: `equiv_F4` with the UB conjuncts of `RunHypF4` replaced by
`UBFreeL m file`. It follows from `runHypF4_of_ubfree_stmt` and `equiv_F4`. -/
def equiv_F4_of_ubfree_stmt : Prop :=
  ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
    InF4 p → Equiv.Corr.scalarParamsD p = true → CorrP p m → FileOk file →
    GlueF3.ArgcFileOk m file → UBFreeL m file → Kept p → E1ok ι p m file

/-- The corollary is `runHypF4_of_ubfree_stmt` composed with `equiv_F4` (proved: the reduction,
not the lemmas).
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F4_of_ubfree_of_runHyp (h : runHypF4_of_ubfree_stmt) : equiv_F4_of_ubfree_stmt :=
  fun ι p m file hp hi hc hf hav hu hk =>
    equiv_F4 ι p m file hp hi hc hf hav (h p m file ⟨hp, hi, hc, hf, hav⟩ hu hk)

end Equiv.Whole.UBFreeF4
