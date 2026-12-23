import Equiv.Whole.ReachTwoFrameF6
import Equiv.Whole.F6Examples
import Equiv.Whole.F6RunHypInstClauses
import Equiv.Whole.F6RunHypInstF4
import Equiv.Whole.NotBadPlaceInitGen

/-!
# `RunHypF6` for `g8_ret.ll` from per-position facts

`g8_ret.ll` (`fixtures/f6-badwild-footprint/`, `ReachTwoFrameF6.g8retP`) has two
frames: `@main` runs `%a = alloca i32`, `%x = ptrtoint ptr %a to i64`, `%p = call ptr @g(i64 %x)`,
`%y = ptrtoint ptr %p to i64`, `%c = icmp eq i64 %y, %x` and branches to two `ret` blocks; `@g`
runs `%p = inttoptr i64 %x to ptr` and `ret ptr %p`. This file reduces every clause of
`RunHypF6 g8retP` (F4's six clauses, the six F6 clauses and clause 7, `NoInboundsWild`) to a
per-position fact `G8Facts`:

* `G8Shape x`: the top frame's code is empty, a suffix `mainB0.blk_code.drop k` of `@main`'s entry
  block, or a suffix `gB0.blk_code.drop k` of `@g`'s block. This is exactly
  `ReachTwoFrameF6.g8ret_shape`, which discharges it at every `Reach6 g8retP` position.
* `G8State x`, the two state facts the clauses read:
  * at `@main`'s `alloca` (code `mainB0.blk_code`), Vellvm's keys are below some `B` with
    `1 ≤ B ≤ 2^20` (AddrAdmissible's `alloca` arm and F4's `BadBound`);
  * at the call of `@g` (code `mainB0.blk_code.drop 2`), `%x` is an `i64`. `BadPutsByte` reads
    any call whose callee evaluates to `puts`; `F` is not pinned at a `Reach6` position, so the
    clause is refuted through the argument: `%x` is an integer, not the pointer `puts` needs.

Results:
* `g8_heads`: the seven head shapes of a `G8Shape` position.
* Per-clause lemmas: `notBadPlace_g8`, `storeInRange_g8`, `not_badWild_g8`, `not_badDangling_g8`,
  `not_badPtrMix_g8`, `not_badInboundsWild_g8`, and F4's `not_bad_g8` (over `withLogG`),
  `not_badConstWrite_g8`, `not_badBoundMalloc_g8`, `not_badPutsByte_g8`, `not_badIntrAccess_g8`,
  `not_badFree_g8`. The call of `@g` is neither `malloc`, `free` nor a memory intrinsic (`hni_g`,
  `hint_g`), and accesses nothing.
* Run-independent: `noUnnamedAddrObs_g8` and `notBadPlaceInit_g8` (no global; `@g` and `@main`
  are below `lowBound`).
* `runHypF4At_g8ret_of`, `runHypF6_g8ret_of : (∀ F x, Reach6 g8retP F x → G8Facts x) →
  RunHypF6 g8retP`, and `runHypF6_g8ret_of_state`, whose only premise is `G8State` (the shape
  comes from `g8ret_shape`).

Standard axioms only.
-/

namespace Equiv.Whole.RunHypG8retF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.ReachTwoFrameF6
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4)
open Equiv.Whole.F6Mutations (pId)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE yId)
open Equiv.Whole.RunHypF3Ctl (not_badInbounds_of_head not_badBound_of_head not_badAlign_of_none
  not_badAccess_of_none headAccess_none_of_alloca)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The per-position facts -/

/-- **The code shape at a position of g8_ret** (discharged by `ReachTwoFrameF6.g8ret_shape`). -/
def G8Shape (x : VPos) : Prop :=
  x.top.code = [] ∨ (∃ k, x.top.code = mainB0.blk_code.drop k) ∨ ∃ k, x.top.code = gB0.blk_code.drop k

/-- **The state facts at a position of g8_ret**: at `@main`'s `alloca`, Vellvm's keys are below
some `B` with `1 ≤ B ≤ 2^20` (`2^20` so that the request fits F3's live-byte budget, `AllocOk`);
at the call of `@g`, `%x` is an `i64`. -/
def G8State (x : VPos) : Prop :=
  (x.top.code = mainB0.blk_code →
    ∃ B, 1 ≤ B ∧ B ≤ 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) ∧
  (x.top.code = mainB0.blk_code.drop 2 →
    ∃ i, Maps.lookup xId (locals x.st) = some (DVALUE_Base (DVALUE_I 64 i)))

/-- **What the run invariant must give at each reached position of g8_ret.** -/
def G8Facts (x : VPos) : Prop := G8Shape x ∧ G8State x

/-- `ReachTwoFrameF6.g8ret_shape` discharges `G8Shape`. -/
theorem g8Shape_of_reach {F : FTab} {x : VPos} (h : Reach6 g8retP F x) : G8Shape x :=
  g8ret_shape h

/-! ## The head instructions -/

set_option maxRecDepth 10000 in
/-- **The seven head shapes of a `G8Shape` position**: empty code; `@main`'s `alloca` (the
whole entry block), `%x = ptrtoint`, the call of `@g` (at `drop 2`), `%y = ptrtoint`, `%c = icmp`;
`@g`'s `inttoptr`. -/
theorem g8_heads {x : VPos} (h : G8Shape x) :
    x.top.code = [] ∨
    (∃ m c, x.top.code = ((IId aId, INSTR_Alloca i32 [al4]), m) :: c ∧ x.top.code = mainB0.blk_code) ∨
    (∃ m c, x.top.code =
      ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), m) :: c) ∨
    (∃ md c, x.top.code = callG md :: c ∧ x.top.code = mainB0.blk_code.drop 2) ∨
    (∃ m c, x.top.code =
      ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE pId) i64)), m) :: c) ∨
    (∃ m c, x.top.code = ((IId cId, INSTR_Op (OP_ICmp false .Eq i64 (locE yId) (locE xId))), m) :: c) ∨
    (∃ m c, x.top.code =
      ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), m) :: c) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨mdI, mdT, hg, -⟩, m1, m2, mdC, m4, m5, -, hm⟩ := g8_facts
  rcases h with h0 | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact .inl h0
  · have hk' := hk
    rw [hm] at hk
    rcases k with _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hk
    · exact .inr (.inl ⟨_, _, hk, by simpa using hk'⟩)
    · exact .inr (.inr (.inl ⟨_, _, hk⟩))
    · exact .inr (.inr (.inr (.inl ⟨_, _, hk, hk'⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, hk⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hk⟩)))))
    · exact .inl (by rw [hk]; simp)
  · rw [hg] at hk
    rcases k with _ | k <;> simp only [List.drop] at hk
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, hk⟩)))))
    · exact .inl (by rw [hk]; simp)

/-- The call of `@g` is not `malloc`. -/
theorem headMalloc_callG {x : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (h : x.top.code = callG md :: c) : GlueF4.headMalloc x = none := by
  unfold GlueF4.headMalloc; rw [h]
  simp [GlueF4.isMallocExp, hni_g]

/-- The call of `@g` is not `free`. -/
theorem headFree_callG {x : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (h : x.top.code = callG md :: c) : GlueF4.headFree x = none := by
  unfold GlueF4.headFree; rw [h]
  simp [GlueF4.isFreeExp, hni_g]

/-- The call of `@g` is not a memory intrinsic. -/
theorem headMemIntr_callG {x : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (h : x.top.code = callG md :: c) : GlueF4.headMemIntr x = none := by
  unfold GlueF4.headMemIntr; rw [h]
  simp [Equiv.Corr.memIntr?, hint_g]

set_option maxRecDepth 10000 in
/-- **g8_ret accesses nothing**: no `load`, `store` or memory intrinsic at any `G8Shape` position. -/
theorem accessOps_g8 {x : VPos} (h : G8Shape x) : headAccessOps x = [] := by
  rcases g8_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩
  · unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl
  · unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl
  · unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl
  · have hi := headMemIntr_callG h
    unfold headAccessOps headAccess; rw [hi, h]; rfl
  · unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl
  · unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl
  · unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl

/-- A local bound to a value evaluates to it. -/
theorem evalTo_local {F : FTab} {x : VPos} {t : Option dtyp} {id : raw_id} {v : dvalue}
    (h : Maps.lookup id (locals x.st) = some v) : EvalTo F t (EXP_Ident (ID_Local id)) x.st v :=
  fun r _ k => VRun_atom r _ _ k _ _ h

/-! ## F6's clauses, per position -/

/-- **NoWildAccess, per position**: nothing is accessed. -/
theorem not_badWild_g8 {F : FTab} {x : VPos} (h : G8Shape x) : ¬ BadWild F x := by
  rintro ⟨o, a, ho, -⟩
  rw [accessOps_g8 h] at ho
  exact List.not_mem_nil ho

/-- **NoDanglingObs, per position**: nothing is accessed. -/
theorem not_badDangling_g8 {F : FTab} {x : VPos} (h : G8Shape x) : ¬ BadDangling F x := by
  rintro ⟨o, v, c, aid, ho, -⟩
  rw [accessOps_g8 h] at ho
  exact List.not_mem_nil ho

set_option maxRecDepth 10000 in
/-- **StoreInRange, per position**: no `store`, and both `ptrtoint`s are to `i64`. -/
theorem storeInRange_g8 {F : FTab} {x : VPos} (h : G8Shape x) :
    ¬ BadStoreRange F x ∧ ¬ BadPtrIntRange F x := by
  constructor
  · rintro ⟨id, t, ev, pa, anns, md, c', v, a, hc, -⟩
    rcases g8_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
      (rw [h] at hc; simp at hc)
  · rintro ⟨id, t, e, sz, md, c', a, hc, hsz, -⟩
    rcases g8_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
      rw [h] at hc
    all_goals first
      | (simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at hc; done)
      | (simp at hc; done)
      | skip
    all_goals
      simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Op.injEq, exp.OP_Conversion.injEq,
        dtyp.DTYPE_Base.injEq, dtyp_base.DTYPE_I.injEq] at hc
      obtain ⟨⟨⟨-, -, -, -, rfl⟩, -⟩, -⟩ := hc
      revert hsz; decide

set_option maxRecDepth 10000 in
/-- **NoPtrMix, per position**: no `load`. -/
theorem not_badPtrMix_g8 {F : FTab} {x : VPos} (h : G8Shape x) : ¬ BadPtrMix F x := by
  apply F6Examples.not_badPtrMix_of_onePtrBytes
  rintro bs ⟨id, t, du, e, anns, md, cc, b, o, hc, -⟩
  rcases g8_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
    (rw [h] at hc; simp at hc)

set_option maxRecDepth 10000 in
/-- **NoInboundsWild (clause 7), per position**: no `getelementptr`. -/
theorem not_badInboundsWild_g8 {F : FTab} {x : VPos} (h : G8Shape x) : ¬ BadInboundsWild F x := by
  rintro ⟨id, fl, t, du, e, idxs, md, c', a, vs, steps, hc, -⟩
  rcases g8_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
    (rw [h] at hc; simp at hc)

/-- `g8retP`'s `lowBound` is small. -/
theorem lowBound_g8 : Equiv.Ops.MemInvInitF4.lowBound (lower g8retP) < 100 := by
  rw [lower_g8ret]; decide +kernel

set_option maxRecDepth 10000 in
/-- **AddrAdmissible's `alloca` arm, per position**: at `@main`'s `alloca`, keys below `B` with
`1 ≤ B < 2^40` give LLVM2Lean's acceptance of Vellvm's next address; the call of `@g` is not
`malloc`. -/
theorem notBadPlace_g8 {F : FTab} {x : VPos} (h : G8Shape x)
    (hK : x.top.code = mainB0.blk_code →
      ∃ B, 1 ≤ B ∧ B < 2 ^ 40 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) :
    ¬ BadPlace F x := by
  rintro (⟨id, t, anns, md, c', n, tl, al, hc, hn, htl, hal, hbad⟩ | ⟨t, e, v, vb, hm, -⟩)
  · rcases g8_heads h with h | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩
    all_goals try (rw [h] at hc; simp at hc; done)
    obtain ⟨B, hB1, hB2, hKB⟩ := hK hk
    rw [h] at hc
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at hc
    obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := hc
    have hn1 : n = 1 := hn
    subst hn1
    have e1 : allocaAlignL i32 [al4] = some 4 := by decide +kernel
    rw [e1] at hal; cases hal
    have e2 : Equiv.Bridge.toTy? i32 = some (.int 32) := rfl
    rw [e2] at htl; cases htl
    have e3 : (declAlign i32 [al4]).toNat = 4 := by decide +kernel
    rw [e3] at hbad
    rcases hbad with h | h
    · exact h (by decide +kernel)
    · exact h (F6RunHypInstClauses.placeOk_next 4 (.inl rfl) hB1 hB2 hKB _ (by decide))
  · rcases g8_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩
    · unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm
    · unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm
    · unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm
    · rw [headMalloc_callG h] at hm; cases hm
    · unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm
    · unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm
    · unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm

set_option maxRecDepth 100000 in
/-- **NoUnnamedAddrObs for `g8_ret.ll`**: no `unnamed_addr` global or definition. -/
theorem noUnnamedAddrObs_g8 : NoUnnamedAddrObs g8retP :=
  F6Examples.noUnnamedAddrObs_of_none _ (by rw [lower_g8ret]; decide +kernel)
    (by rw [lower_g8ret]; decide +kernel)

set_option maxRecDepth 100000 in
/-- **AddrAdmissible's initialisation arm on `g8_ret.ll`** (no run invariant needed): no global,
and the addresses of `@g` and `@main` are below `lowBound`. As `RunHypG7rtF6.notBadPlaceInit_g7`,
over two definitions, by `NotBadPlaceInitGen.notBadPlaceInit_gen`. -/
theorem notBadPlaceInit_g8 (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower g8retP) F s0 a) : ¬ BadPlaceInit (lower g8retP) s0 :=
  Equiv.Whole.NotBadPlaceInitGen.notBadPlaceInit_gen modF4_g8ret (by rw [lower_g8ret]; decide +kernel)
    (by rw [lower_g8ret]; decide +kernel) _ mainDf rfl
    (by rw [lower_g8ret, g8_facts.1]; simp)
    g8_facts.2.2.2.2.2.2.2.1
    (by have := lowBound_g8; unfold argvLow; omega)
    (Equiv.Whole.NotBadPlaceInitGen.globalsSized_nil (by rw [lower_g8ret, g8_facts.2.1])) F s0 a hP

/-! ## F4's clauses (`RunHypF4At`), per position -/

/-- An `alloca` of at most 8 bytes at alignment 4 or 8, under keys below `B ≤ 2^20`, is within
F3's budget (`AllocOk`). As `RunHypG7rtF6.allocOk_g7`. -/
theorem allocOk_g8 {σ : state} {B : Nat} (hB : 1 ≤ B) (hB' : B ≤ 2 ^ 20)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ) B) (al req : Nat) (hal : al = 4 ∨ al = 8)
    (hreq : req ≤ 8) : AllocOk (vlive σ) req al (nextAddr σ al) := by
  have hv : vlive σ < B := Equiv.Ops.MemInvInitF4.vlive_lt hB hK
  have hn := Equiv.Ops.MemInvInitF4.nextKey_le hB hK (N.ofNat al)
  have hal' : (N.ofNat al).toNat = al := by rcases hal with rfl | rfl <;> rfl
  rw [hal'] at hn
  change 0 < nextAddr σ al ∧ nextAddr σ al ≤ B + al at hn
  unfold AllocOk BV Equiv.Ops.PlaceOk.B
  rcases hal with rfl | rfl <;> omega

set_option maxRecDepth 10000 in
/-- **F4's clause 1 (`RunHypF3.Bad` over `withLogG`), per position**: no access and no
`getelementptr`; the `alloca` of 4 bytes is within the budget. -/
theorem not_bad_g8 {F : FTab} {x : VPos} (hx : G8Facts x) :
    ¬ Bad F (GlueF4.withLogG (lower g8retP) x) := by
  have hy : (GlueF4.withLogG (lower g8retP) x).top = x.top := rfl
  have hys : (GlueF4.withLogG (lower g8retP) x).st = x.st := rfl
  obtain ⟨hS, hK, -⟩ := hx
  generalize GlueF4.withLogG (lower g8retP) x = y at hy hys ⊢
  have hyc : y.top.code = x.top.code := by rw [hy]
  have hop : ∀ {i : VInstrT} {c : code dtyp}, y.top.code = i :: c → headAccess y = none →
      (∀ id fl t du e idxs, i.1 ≠ (IId id, INSTR_Op (OP_GetElementPtr fl t (du, e) idxs))) →
      (∀ id t anns, i.1 ≠ (IId id, INSTR_Alloca t anns)) → ¬ Bad F y :=
    fun hc hA hg hal => F6RunHypInstF4.not_bad_of (not_badAccess_of_none hA)
      (not_badInbounds_of_head hc hg) (not_badAlign_of_none hA) (not_badBound_of_head hc hal)
  rcases g8_heads hS with h | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
    rw [← hyc] at h
  · exact F6RunHypInstF4.not_bad_nil h
  · -- `%a = alloca i32, align 4`
    obtain ⟨B, hB1, hB2, hKB⟩ := hK (hyc ▸ hk)
    have hA := headAccess_none_of_alloca h
    refine F6RunHypInstF4.not_bad_of (not_badAccess_of_none hA)
      (not_badInbounds_of_head h (by intro _ _ _ _ _ _ h; cases h)) (not_badAlign_of_none hA) ?_
    rintro ⟨id, t, anns, md, c', n, h', hn, hno⟩
    rw [h] at h'
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at h'
    obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := h'
    have hn1 : n = 1 := hn
    subst hn1
    have e3 : (declAlign i32 [al4]).toNat = 4 := by decide +kernel
    have e4 : (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by
      decide +kernel
    rw [e3, e4, hys] at hno
    exact hno (allocOk_g8 hB1 hB2 hKB 4 4 (.inl rfl) (by decide))
  all_goals
    exact hop h (by unfold headAccess; rw [h]) (by intro _ _ _ _ _ _ h; cases h)
      (by intro _ _ _ h; cases h)

/-- **F4's clause 2 (`BadConstWrite`)**: no global. -/
theorem not_badConstWrite_g8 (F : FTab) (x : VPos) : ¬ GlueF4.BadConstWrite (lower g8retP) F x := by
  rintro ⟨t, du, e, v, gv, addr, gaddr, aid, g, -, -, -, hg, -⟩
  rw [lower_g8ret, g8_facts.2.1] at hg
  simp at hg

set_option maxRecDepth 10000 in
/-- **F4's clause 3 (`BadBoundMalloc`)**: the only call is of `@g`, which is not `malloc`. -/
theorem not_badBoundMalloc_g8 {F : FTab} {x : VPos} (hx : G8Facts x) : ¬ GlueF4.BadBoundMalloc F x := by
  rintro ⟨t, e, v, vb, hm, -⟩
  rcases g8_heads hx.1 with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩
  · unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm
  · unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm
  · unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm
  · rw [headMalloc_callG h] at hm; cases hm
  · unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm
  · unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm
  · unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm

set_option maxRecDepth 10000 in
/-- **F4's clause 4 (`BadPutsByte`)**: the only call passes `%x`, an `i64`, where `puts` would need
a pointer. -/
theorem not_badPutsByte_g8 {F : FTab} {x : VPos} (hx : G8Facts x) : ¬ GlueF4.BadPutsByte F x := by
  rintro ⟨iid, dt, f, t, e, pa, anns, obs, md, c', fv, sp, j, d, hc, -, -, hev, -⟩
  rcases g8_heads hx.1 with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩
  all_goals try (rw [h] at hc; simp at hc; done)
  rw [h] at hc
  cases hc
  obtain ⟨i, hi⟩ := hx.2.2 hk
  have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hi)
  cases this

set_option maxRecDepth 10000 in
/-- **F4's clause 5 (`BadIntrAccess`)**: the only call is of `@g`, not a memory intrinsic. -/
theorem not_badIntrAccess_g8 {F : FTab} {x : VPos} (hx : G8Facts x) :
    ¬ GlueF4.BadIntrAccess (lower g8retP) F x := by
  rintro ⟨i, args, a, w, tl, el, lv, lb, v, addr, aid, hm, -⟩
  rcases g8_heads hx.1 with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩
  · unfold GlueF4.headMemIntr at hm; rw [h] at hm; cases hm
  · unfold GlueF4.headMemIntr at hm; rw [h] at hm; cases hm
  · unfold GlueF4.headMemIntr at hm; rw [h] at hm; cases hm
  · rw [headMemIntr_callG h] at hm; cases hm
  · unfold GlueF4.headMemIntr at hm; rw [h] at hm; cases hm
  · unfold GlueF4.headMemIntr at hm; rw [h] at hm; cases hm
  · unfold GlueF4.headMemIntr at hm; rw [h] at hm; cases hm

set_option maxRecDepth 10000 in
/-- **F4's clause 6 (`BadFree`)**: the only call is of `@g`, not `free`. -/
theorem not_badFree_g8 {F : FTab} {x : VPos} (hx : G8Facts x) : ¬ GlueF4.BadFree F x := by
  rintro ⟨t, e, v, addr, hm, -⟩
  rcases g8_heads hx.1 with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩
  · unfold GlueF4.headFree at hm; rw [h] at hm; cases hm
  · unfold GlueF4.headFree at hm; rw [h] at hm; cases hm
  · unfold GlueF4.headFree at hm; rw [h] at hm; cases hm
  · rw [headFree_callG h] at hm; cases hm
  · unfold GlueF4.headFree at hm; rw [h] at hm; cases hm
  · unfold GlueF4.headFree at hm; rw [h] at hm; cases hm
  · unfold GlueF4.headFree at hm; rw [h] at hm; cases hm

/-! ## Assembly -/

/-- **`RunHypF4At (Reach6 g8retP)` from `G8Facts`** at every reached position: F4's six clauses. -/
theorem runHypF4At_g8ret_of (hI : ∀ F x, Reach6 g8retP F x → G8Facts x) :
    FnF4.RunHypF4At (Equiv.Corr.lower g8retP) (Reach6 g8retP) :=
  ⟨fun F x hR => not_bad_g8 (hI F x hR), fun F x _ => not_badConstWrite_g8 F x,
    fun F x hR => not_badBoundMalloc_g8 (hI F x hR), fun F x hR => not_badPutsByte_g8 (hI F x hR),
    fun F x hR => not_badIntrAccess_g8 (hI F x hR), fun F x hR => not_badFree_g8 (hI F x hR)⟩

/-- **`RunHypF6 g8retP` from the per-position facts**: all eight conjuncts (F4's part, F6's six
clauses and clause 7, `NoInboundsWild`). `NoUnnamedAddrObs` and AddrAdmissible's initialisation arm
need no run fact. -/
theorem runHypF6_g8ret_of (hI : ∀ F x, Reach6 g8retP F x → G8Facts x) : RunHypF6 g8retP :=
  ⟨runHypF4At_g8ret_of hI,
    ⟨fun F _ a s0 _ _ _ hP => notBadPlaceInit_g8 F s0 a hP,
      fun F x hR => notBadPlace_g8 (hI F x hR).1
        (fun hk => let ⟨B, h1, h2, h3⟩ := (hI F x hR).2.1 hk; ⟨B, h1, by omega, h3⟩)⟩,
    fun F x hR => storeInRange_g8 (hI F x hR).1,
    fun F x hR => not_badWild_g8 (hI F x hR).1,
    noUnnamedAddrObs_g8,
    fun F x hR => not_badDangling_g8 (hI F x hR).1,
    fun F x hR => not_badPtrMix_g8 (hI F x hR).1,
    fun F x hR => not_badInboundsWild_g8 (hI F x hR).1⟩

/-- **`RunHypF6 g8retP` from the state facts alone**: the shape is `ReachTwoFrameF6.g8ret_shape`. -/
theorem runHypF6_g8ret_of_state (hS : ∀ F x, Reach6 g8retP F x → G8State x) : RunHypF6 g8retP :=
  runHypF6_g8ret_of fun F x hR => ⟨g8Shape_of_reach hR, hS F x hR⟩

end Equiv.Whole.RunHypG8retF6
