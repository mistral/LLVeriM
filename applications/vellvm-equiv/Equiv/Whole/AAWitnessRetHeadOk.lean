import Equiv.Whole.AAWitnessRetHeadOkInit
import Equiv.Whole.GlueF6FullRet1
import Equiv.Whole.F6RunHypInstClauses
import Equiv.Whole.FnF4AggI64RunHypStore
import Equiv.Whole.RunHypF3frExamples

/-!
# `HeadOkAA` at each head of `witness_ret`

Part (1) is `AAWitnessRetRunHyp.RunHypF6XWitnessRetStmt`, through the template
`RunHypTplF6AA.runHypF6X_AA_of_tpl` at `wrL`. This file gives `HeadOkAA` at each index `k` of
`witness_retB0.blk_code` from per-index facts `WRHeadFacts k x`:

* `k = 0, 1` (`%p`/`%q = malloc(i64 8)`, `headOk_malloc`): Vellvm's keys are below some `B` with
  `1 ≤ B < 2^20`. Then Vellvm's address `nk8` is either `8 mod 16`, so `BadPlaceAA`'s relocation arm
  asks for `RelocOk` (fresh bytes, far below the relocation capacity), or `0 mod 16`, so it asks for
  `PlaceOk` at alignment 16 (`placeOk_malloc8`). `BadBoundMalloc` follows from the same key bound
  (`allocOk_kb`).
* `k = 2..5` (the `store`s and `load`s of `i32` through `%p`/`%q`, `headOk_store`/`headOk_load`):
  the pointer operand is a `Slot4` allocation pointer. It is in `[0, 2^64)` with 4 bytes, its
  allocation is live, and it is logged at its base with at least 4 bytes and an alignment divisible
  by 4. The stored values are integer literals, so no pointer leaf is stored. `i32` is
  pointer-free, so no `BadPtrMix`.
* `k = 6` (`add`, `headOk_add`): every clause holds outright.
* `k = 7, 8` (`free(%q)`/`free(%p)`, `headOk_free`): the argument is a live heap start of its own
  allocation (`LiveFree`).
* `k ≥ 9`: empty code (`GlueF6FullRet1.headOk_nil`).

Each fact is a clause of the run invariant table that `AAWitnessRetTplFacts` exports
(`WRJ`, `reach_wrJ`). `runHypF6X_witness_ret_of` takes the table and its reach lemma as
premises. The `hInit` half is `AAWitnessRetHeadOkInit.notBadPlaceInit_wr`.

No `sorry`. Standard axioms only.
-/

namespace Equiv.Whole.AAWitnessRetHeadOk
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations
open Equiv.Whole.AARelocWitnessF6More Equiv.Whole.AAWitnessRetNoObs Equiv.Whole.RunHypTplF6
open Equiv.Whole.RunHypTplF6AA (HeadOkAA)
open Equiv.Whole.F6OracleAA (BadPlaceAA)
open Equiv.Whole.RunHypF3Ctl (not_badInbounds_of_head not_badBound_of_head not_badAlign_of_none
  not_badAccess_of_none)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## Facts per index -/

/-- Vellvm's keys are below some `B` with `1 ≤ B < 2^20`. -/
def KB (x : VPos) : Prop :=
  ∃ B, 1 ≤ B ∧ B < 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B

/-- **A 4-byte access through `%y` that every clause allows**: `%y` is `(a, some [aid])`, the bytes
are in `[0, 2^64)`, `aid` is live, and `x.log`'s entry for `aid` starts at `a`, has at least 4 bytes
and an alignment divisible by 4. -/
def Slot4 (y : raw_id) (x : VPos) : Prop :=
  ∃ (a : Z) (aid : N) (le : LogE),
    Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
    0 ≤ a.toInt ∧ a.toInt + 4 ≤ 2 ^ 64 ∧ VLiveAid x.st.1 aid ∧
    x.log aid = some le ∧ le.base = a ∧ 4 ≤ le.size.toNat ∧ 4 ∣ le.align.toNat

/-- `%y` is a live heap start of its own allocation. -/
def LiveFree (y : raw_id) (x : VPos) : Prop :=
  ∃ (a : Z) (aid : N),
    Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
    GlueF4.LiveHeapStart x.st.1 a aid

/-- **What `HeadOkAA` needs at index `k` of `witness_retB0.blk_code`**: keys below `B < 2^20` at
the `malloc`s (`k = 0, 1`); `%p` (`k = 2, 4`) and `%q` (`k = 3, 5`) are `Slot4` at the `store`s and
`load`s; `%q` (`k = 7`) and `%p` (`k = 8`) are live heap starts at the `free`s. -/
def WRHeadFacts (k : Nat) (x : VPos) : Prop :=
  (k ≤ 1 → KB x) ∧ (k = 2 ∨ k = 4 → Slot4 pId x) ∧ (k = 3 ∨ k = 5 → Slot4 qId x) ∧
    (k = 7 → LiveFree qId x) ∧ (k = 8 → LiveFree pId x)

/-! ## Generic lemmas -/

theorem evalTo_local {F : FTab} {x : VPos} {t : Option dtyp} {id : raw_id} {v : dvalue}
    (h : Maps.lookup id (locals x.st) = some v) : EvalTo F t (EXP_Ident (ID_Local id)) x.st v :=
  fun r _ k => VRun_atom r _ _ k _ _ h

theorem wr_globals : (lower witness_retP).m_globals = [] := by
  rw [lower_witness_ret]; decide +kernel

/-- An allocation of at most 8 bytes at alignment 8, under keys below `B < 2^20`, is within the
budget (as `RunHypG7wFactsF6.allocOk_kb`). -/
theorem allocOk_kb {σ : state} {B : Nat} (hB : 1 ≤ B) (hB' : B < 2 ^ 20)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ) B) (req : Nat) (hreq : req ≤ 8) :
    AllocOk (vlive σ) req 8 (nextAddr σ 8) := by
  have hv : vlive σ < B := Equiv.Ops.MemInvInitF4.vlive_lt hB hK
  have hn := Equiv.Ops.MemInvInitF4.nextKey_le hB hK 8
  change 0 < nextAddr σ 8 ∧ nextAddr σ 8 ≤ B + 8 at hn
  unfold AllocOk BV Equiv.Ops.PlaceOk.B
  omega

/-- Vellvm's `malloc(8)` address, if `0 mod 16`, passes `PlaceOk` at alignment 16 (as
`RunHypG7wAddrF6.placeOk_malloc8`). -/
theorem placeOk_malloc8 {st : FusedS} {B : Nat} (hB : 1 ≤ B) (hBl : B < 2 ^ 40)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV st.1) B) (h16 : (16 : Int) ∣ (nk8 st).toInt)
    (size : Nat) (hs : size ≤ 8) :
    PlaceOk st.1 size mallocAlignL (nextAddr st.1 GlueF4.mallocAlign.toNat) := by
  have e : nextAddr st.1 GlueF4.mallocAlign.toNat = (nk8 st).toInt := rfl
  have e2 : mallocAlignL = 16 := rfl
  rw [e, e2]
  have hn := Equiv.Ops.MemInvInitF4.nextKey_le hB hK 8
  have h8 : (8 : N).toNat = 8 := rfl
  rw [h8] at hn
  change 0 < (nk8 st).toInt ∧ (nk8 st).toInt ≤ B + 8 at hn
  have htop : LLVM2Lean.IR.Mem.layout.top = 2 ^ 47 := by decide
  obtain ⟨hpos, hle⟩ := hn
  refine ⟨by omega, ⟨by omega, by omega, by rw [htop]; omega⟩, ?_, by unfold argvLow; omega, ?_⟩
  · intro j _ hl
    have hf := Equiv.Ops.AllocaAux.next_key_fresh (Equiv.Ops.memV st.1) 8 j
    unfold VLiveAt vmem read_byte_raw_mem at hl
    change (Vellvm.Utils.IntMaps.IM.find (Z.ofInt ((nk8 st).toInt + j)) (Equiv.Ops.memV st.1)).isSome at hl
    rw [hf] at hl
    exact absurd hl (by simp)
  · intro h; rw [h] at h16; omega

/-- Vellvm's `malloc(8)` address, if `8 mod 16`, passes `RelocOk`: the bytes are fresh and the
block is far below the relocation capacity. -/
theorem relocOk_malloc8 {st : FusedS} {B : Nat} (hB : 1 ≤ B) (hBl : B < 2 ^ 40)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV st.1) B)
    (h8 : nextAddr st.1 GlueF4.mallocAlign.toNat % 16 = 8) (size : Nat) (hs : size ≤ 8) :
    Equiv.Whole.RelF6.Reloc.RelocOk st.1 size (nextAddr st.1 GlueF4.mallocAlign.toNat) := by
  have e : nextAddr st.1 GlueF4.mallocAlign.toNat = (nk8 st).toInt := rfl
  rw [e] at h8 ⊢
  have hn := Equiv.Ops.MemInvInitF4.nextKey_le hB hK 8
  have h8' : (8 : N).toNat = 8 := rfl
  rw [h8'] at hn
  change 0 < (nk8 st).toInt ∧ (nk8 st).toInt ≤ B + 8 at hn
  obtain ⟨hpos, hle⟩ := hn
  refine ⟨by omega, h8, ?_, ?_⟩
  · intro j _ hl
    have hf := Equiv.Ops.AllocaAux.next_key_fresh (Equiv.Ops.memV st.1) 8 j
    unfold VLiveAt vmem read_byte_raw_mem at hl
    change (Vellvm.Utils.IntMaps.IM.find (Z.ofInt ((nk8 st).toInt + j)) (Equiv.Ops.memV st.1)).isSome at hl
    rw [hf] at hl
    exact absurd hl (by simp)
  · rw [Equiv.Whole.RelF6.Reloc.relocK_eq]; omega

/-! ## The heads -/

section Heads
variable {F : FTab} {x : VPos}

theorem hl8 : EvalTo F (some (DTYPE_Base (DTYPE_I 64))) c8 x.st
    (DVALUE_Base (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 8))) := by
  intro T O r _ k
  exact VRun_atom r _ _ k _ _ (FnF4AggI64RunHypPuts.atom_dec8 _)

theorem headMalloc_malloc8 {y : raw_id} {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = mallocI8 y m :: c) :
    GlueF4.headMalloc x = some (DTYPE_Base (DTYPE_I 64), c8) := by
  simp only [GlueF4.headMalloc, hc]; rw [if_pos (by decide +kernel)]

set_option maxRecDepth 10000 in
/-- **`HeadOkAA` at `%y = malloc(i64 8)`** under keys below `B < 2^20`. -/
theorem headOk_malloc {y : raw_id} {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = mallocI8 y m :: c)
    (hU : Maps.lookup (Name (string% "malloc")) (globals x.st) = none) (hK : KB x) :
    HeadOkAA (lower witness_retP) F x := by
  obtain ⟨B, hB1, hB2, hKB⟩ := hK
  have hM := headMalloc_malloc8 hc
  refine HeadOkAA.ofMalloc hc hU ?_ ?_
  · rintro (⟨id, t, anns, md, c', n, tl, al, h, -⟩ | ⟨t, e, v, vb, hm, hev, hvb, hbad⟩)
    · rw [hc] at h; cases h
    · rw [hM] at hm
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev hl8
      simp only [dvalue_to_dvalue_base] at hvb
      cases hvb
      rw [FnF4AggI64RunHypStore.req8] at hbad
      split at hbad
      · rename_i h8
        exact hbad (relocOk_malloc8 hB1 (by omega) hKB h8 8 (Nat.le_refl _))
      · rename_i h8
        have hd8 : (8 : Int) ∣ (nk8 x.st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
        have e : nextAddr x.st.1 GlueF4.mallocAlign.toNat = (nk8 x.st).toInt := rfl
        rw [e] at h8
        exact hbad (placeOk_malloc8 hB1 (by omega) hKB (by omega) 8 (Nat.le_refl _))
  · rintro ⟨t, e, v, vb, hm, hev, hvb, hnot⟩
    rw [hM] at hm
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev hl8
    simp only [dvalue_to_dvalue_base] at hvb
    cases hvb
    simp only [FnF4AggI64RunHypStore.req8, FnF4AggI64RunHypStore.mallocAlign8] at hnot
    exact hnot (allocOk_kb hB1 hB2 hKB 8 (Nat.le_refl _))

/-- **`HeadOkAA` at `free(ptr %y)`** when `%y` is a live heap start of its own allocation. -/
theorem headOk_free {n : int_ast} {y : raw_id} {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = freeI n y m :: c)
    (hU : Maps.lookup (Name (string% "free")) (globals x.st) = none) (hL : LiveFree y x) :
    HeadOkAA (lower witness_retP) F x := by
  obtain ⟨a, aid, hy, hl⟩ := hL
  refine HeadOkAA.ofFree hc hU ?_
  rintro ⟨t, e, v, addr, hh, hev, ⟨a', rfl, rfl⟩, -, hn⟩
  simp only [GlueF4.headFree, hc, isFree_freeE, ite_true, Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hy)
  exact hn ⟨aid, rfl, hl⟩

/-- No global of `witness_ret` is `unnamed_addr`, nor is `@main`. -/
theorem wr_unnamed : ¬ BadUnnamedObs (lower witness_retP) F x :=
  F6Examples.not_badUnnamedObs_of_none _ (by rw [wr_globals]; decide)
    (by rw [lower_witness_ret]; decide +kernel) F x

theorem wr_constWrite : ¬ GlueF4.BadConstWrite (lower witness_retP) F x := by
  rintro ⟨t, du, e, v, gv, addr, gaddr, aid, g, -, -, -, hg, -⟩
  rw [wr_globals] at hg; cases hg

/-- `Slot4` of the address operand of an `i32`, `align 4` access: neither a bad access nor
misaligned over `withLogG`. -/
theorem acc_ok4 {q : mcfg dtyp} {y : raw_id}
    (hA : headAccess (GlueF4.withLogG q x) = some (i32, accAlign i32 [al4], ptrT, EXP_Ident (ID_Local y)))
    (hS : Slot4 y x) :
    ¬ BadAccess F (GlueF4.withLogG q x) ∧ ¬ BadAlign F (GlueF4.withLogG q x) := by
  obtain ⟨a, aid, le, hy, h0, h1, -, hle, hb, hs, ha⟩ := hS
  have hev : EvalTo F (some ptrT) (EXP_Ident (ID_Local y)) (GlueF4.withLogG q x).st
      (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) := evalTo_local hy
  have hlg : (GlueF4.withLogG q x).log aid = some le := by
    show (x.log aid).or _ = _; rw [hle]; rfl
  have hacc : (accAlign i32 [al4]).toNat = 4 := by decide +kernel
  refine ⟨?_, ?_⟩
  · rintro (⟨t', k, du', e', v, a', aid', hh, he, hp, hn⟩ |
      ⟨t', k, du', e', v, a', aid', le', hh, he, hp, hle', hn⟩)
    · rw [hA] at hh; cases hh
      cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev he
      cases hp
      rw [ss32] at hn
      exact hn ⟨h0, by push_cast; omega⟩
    · rw [hA] at hh; cases hh
      cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev he
      cases hp
      rw [hlg] at hle'; cases hle'
      rw [ss32] at hn
      subst hb
      simp only [inAlloc, Int.sub_self, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hn
      omega
  · rintro ⟨t', k, du', e', v, a', aid', le', hh, he, hp, hle', hn⟩
    rw [hA] at hh; cases hh
    cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev he
    cases hp
    rw [hlg] at hle'; cases hle'
    rw [hacc] at hn
    exact hn ⟨ha, by rw [hb]; simp⟩

/-- At an access through `%y` only, `Slot4` gives no wild and no dangling access. -/
theorem wild_dangling_of_slot4 {y : raw_id}
    (hO : headAccessOps x = [(ptrT, EXP_Ident (ID_Local y))]) (hS : Slot4 y x) :
    ¬ BadWild F x ∧ ¬ BadDangling F x := by
  obtain ⟨a, aid, le, hy, -, -, hlive, -⟩ := hS
  have hev : EvalTo F (some ptrT) (EXP_Ident (ID_Local y)) x.st
      (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) := evalTo_local hy
  refine ⟨?_, ?_⟩
  · rintro ⟨o, p, ho, he, hw⟩
    rw [hO, List.mem_singleton] at ho; subst ho
    have := Equiv.Whole.RunHypF3Reach.EvalTo.det he hev
    simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
    subst this; cases hw
  · rintro ⟨o, v, c, aid', ho, he, hp, hnl⟩
    rw [hO, List.mem_singleton] at ho; subst ho
    rw [Equiv.Whole.RunHypF3Reach.EvalTo.det he hev] at hp
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact hnl hlive

/-- An integer literal of `i32` evaluates to a value with no pointer leaf. -/
theorem int_lit_noPtr {v : exp dtyp} (hv : v = c40 ∨ v = c2) {w : dvalue}
    (hev : EvalTo F (some i32) v x.st w) : ptrLeaves w = [] := by
  rcases hv with rfl | rfl
  · obtain ⟨w0, hw0, hp⟩ : ∃ w0, atomVal (locals x.st) (some i32) c40 = some w0 ∧ ptrLeaves w0 = [] :=
      ⟨_, rfl, rfl⟩
    have h0 : EvalTo F (some i32) c40 x.st w0 := fun r _ k => VRun_atom r _ _ k _ _ hw0
    rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev h0]; exact hp
  · obtain ⟨w0, hw0, hp⟩ : ∃ w0, atomVal (locals x.st) (some i32) c2 = some w0 ∧ ptrLeaves w0 = [] :=
      ⟨_, rfl, rfl⟩
    have h0 : EvalTo F (some i32) c2 x.st w0 := fun r _ k => VRun_atom r _ _ k _ _ hw0
    rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev h0]; exact hp

/-- **`HeadOkAA` at `store i32 v, ptr %y, align 4`** with `v` a literal and `%y` `Slot4`. -/
theorem headOk_store {q : mcfg dtyp} {n : int_ast} {v : exp dtyp} {y : raw_id} {m : List (metadata dtyp)}
    {c : code dtyp} (hc : x.top.code = storeI n v y m :: c) (hv : v = c40 ∨ v = c2)
    (hq : q.m_globals = []) (hS : Slot4 y x) (hun : ¬ BadUnnamedObs q F x) : HeadOkAA q F x := by
  have hcw : (GlueF4.withLogG q x).top.code = storeI n v y m :: c := hc
  have hA : headAccess (GlueF4.withLogG q x) =
      some (i32, accAlign i32 [al4], ptrT, EXP_Ident (ID_Local y)) := by
    unfold headAccess; rw [hcw]
  have hO : headAccessOps x = [(ptrT, EXP_Ident (ID_Local y))] := by
    unfold headAccessOps headAccess GlueF4.headMemIntr; rw [hc]; rfl
  obtain ⟨hAcc, hAl⟩ := acc_ok4 (F := F) hA hS
  obtain ⟨hW, hD⟩ := wild_dangling_of_slot4 (F := F) hO hS
  refine HeadOkAA.ofNoCall (fun i c' h => by rw [hc] at h; injection h with h; subst h; rfl)
    ?_ ?_ ?_ ?_ ?_ hW hun hD ?_ ?_
  · rintro (h | h | h | h)
    · exact hAcc h
    · exact not_badInbounds_of_head hcw (by intro _ _ _ _ _ _ h; cases h) h
    · exact hAl h
    · exact not_badBound_of_head hcw (by intro _ _ _ h; cases h) h
  · rintro ⟨t, du, e, v', gv, addr, gaddr, aid, g, -, -, -, hg, -⟩
    rw [hq] at hg; cases hg
  · rintro (⟨id, t, anns, md, c', n', tl, al, h, -⟩ | ⟨t, e, v', vb, hm, -⟩)
    · rw [hc] at h; cases h
    · unfold GlueF4.headMalloc at hm; rw [hc] at hm; cases hm
  · rintro ⟨id, t, ev, pa, anns, md, c', w, a, h, hev, hav, -⟩
    rw [hc] at h
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Store.injEq] at h
    obtain ⟨⟨⟨-, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := h
    rw [int_lit_noPtr hv hev] at hav
    exact List.not_mem_nil hav
  · rintro ⟨id, t, e, sz, md, c', a, h, -⟩
    rw [hc] at h; cases h
  · apply F6Examples.not_badPtrMix_of_onePtrBytes
    rintro bs ⟨id, t, du, e, anns, md, cc, b, o, h, -⟩
    rw [hc] at h; cases h
  · rintro ⟨id, fl, t, du, e, idxs, md, c', a, vs, steps, h, -⟩
    rw [hc] at h; cases h

/-- **`HeadOkAA` at `%d = load i32, ptr %y, align 4`** with `%y` `Slot4`. -/
theorem headOk_load {q : mcfg dtyp} {d y : raw_id} {m : List (metadata dtyp)}
    {c : code dtyp} (hc : x.top.code = loadI d y m :: c) (hS : Slot4 y x) (hun : ¬ BadUnnamedObs q F x) : HeadOkAA q F x := by
  have hcw : (GlueF4.withLogG q x).top.code = loadI d y m :: c := hc
  have hA : headAccess (GlueF4.withLogG q x) =
      some (i32, accAlign i32 [al4], ptrT, EXP_Ident (ID_Local y)) := by
    unfold headAccess; rw [hcw]
  have hO : headAccessOps x = [(ptrT, EXP_Ident (ID_Local y))] := by
    unfold headAccessOps headAccess GlueF4.headMemIntr; rw [hc]; rfl
  obtain ⟨hAcc, hAl⟩ := acc_ok4 (F := F) hA hS
  obtain ⟨hW, hD⟩ := wild_dangling_of_slot4 (F := F) hO hS
  refine HeadOkAA.ofNoCall (fun i c' h => by rw [hc] at h; injection h with h; subst h; rfl)
    ?_ ?_ ?_ ?_ ?_ hW hun hD
    (not_badPtrMix_of_ptrFree F x d i32 ptrT _ [al4] m c hc (by decide +kernel)) ?_
  · rintro (h | h | h | h)
    · exact hAcc h
    · exact not_badInbounds_of_head hcw (by intro _ _ _ _ _ _ h; cases h) h
    · exact hAl h
    · exact not_badBound_of_head hcw (by intro _ _ _ h; cases h) h
  · rintro ⟨t, du, e, v', gv, addr, gaddr, aid, g, h, -⟩
    unfold GlueF4.headStore at h; rw [hc] at h; cases h
  · rintro (⟨id, t, anns, md, c', n', tl, al, h, -⟩ | ⟨t, e, v', vb, hm, -⟩)
    · rw [hc] at h; cases h
    · unfold GlueF4.headMalloc at hm; rw [hc] at hm; cases hm
  · rintro ⟨id, t, ev, pa, anns, md, c', w, a, h, -⟩
    rw [hc] at h; cases h
  · rintro ⟨id, t, e, sz, md, c', a, h, -⟩
    rw [hc] at h; cases h
  · rintro ⟨id, fl, t, du, e, idxs, md, c', a, vs, steps, h, -⟩
    rw [hc] at h; cases h

/-- **`HeadOkAA` at `%s = add i32 %a, %b`**: every clause holds outright. -/
theorem headOk_add {q : mcfg dtyp} {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = addI m :: c) (hun : ¬ BadUnnamedObs q F x) : HeadOkAA q F x := by
  have hcw : (GlueF4.withLogG q x).top.code = addI m :: c := hc
  have hA : headAccess (GlueF4.withLogG q x) = none := by unfold headAccess; rw [hcw]
  have hO : headAccessOps x = [] := by
    unfold headAccessOps headAccess GlueF4.headMemIntr; rw [hc]; rfl
  refine HeadOkAA.ofNoCall (fun i c' h => by rw [hc] at h; injection h with h; subst h; rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ hun ?_ ?_ ?_
  · rintro (h | h | h | h)
    · exact not_badAccess_of_none hA h
    · exact not_badInbounds_of_head hcw (by intro _ _ _ _ _ _ h; cases h) h
    · exact not_badAlign_of_none hA h
    · exact not_badBound_of_head hcw (by intro _ _ _ h; cases h) h
  · rintro ⟨t, du, e, v', gv, addr, gaddr, aid, g, h, -⟩
    unfold GlueF4.headStore at h; rw [hc] at h; cases h
  · rintro (⟨id, t, anns, md, c', n', tl, al, h, -⟩ | ⟨t, e, v', vb, hm, -⟩)
    · rw [hc] at h; cases h
    · unfold GlueF4.headMalloc at hm; rw [hc] at hm; cases hm
  · rintro ⟨id, t, ev, pa, anns, md, c', w, a, h, -⟩
    rw [hc] at h; cases h
  · rintro ⟨id, t, e, sz, md, c', a, h, -⟩
    rw [hc] at h; cases h
  · rintro ⟨o, p, ho, -⟩
    rw [hO] at ho; cases ho
  · rintro ⟨o, v, c', aid, ho, -⟩
    rw [hO] at ho; cases ho
  · apply F6Examples.not_badPtrMix_of_onePtrBytes
    rintro bs ⟨id, t, du, e, anns, md, cc, b, o, h, -⟩
    rw [hc] at h; cases h
  · rintro ⟨id, fl, t, du, e, idxs, md, c', a, vs, steps, h, -⟩
    rw [hc] at h; cases h

end Heads

/-! ## Assembly -/

set_option maxRecDepth 100000 in
/-- **`HeadOkAA` at every reached position of `witness_ret`, from the per-index facts.** -/
theorem headOk_wr {F : FTab} {x : VPos} {k : Nat} (hR : Reach6 witness_retP F x)
    (hk : x.top.code = witness_retB0.blk_code.drop k) (hW : WRHeadFacts k x) :
    HeadOkAA (lower witness_retP) F x := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, hcode⟩ := wr_code
  rw [hcode] at hk
  have hUm := wr_unbound hR (Name (string% "malloc")) (by decide +kernel)
  have hUf := wr_unbound hR (Name (string% "free")) (by decide +kernel)
  have hun : ¬ BadUnnamedObs (lower witness_retP) F x := wr_unnamed
  obtain ⟨hK, hP, hQ, hF7, hF8⟩ := hW
  match k, hk, hK, hP, hQ, hF7, hF8 with
  | 0, hk, hK, _, _, _, _ => exact headOk_malloc hk hUm (hK (by decide))
  | 1, hk, hK, _, _, _, _ => exact headOk_malloc hk hUm (hK (by decide))
  | 2, hk, _, hP, _, _, _ => exact headOk_store hk (.inl rfl) wr_globals (hP (.inl rfl)) hun
  | 3, hk, _, _, hQ, _, _ => exact headOk_store hk (.inr rfl) wr_globals (hQ (.inl rfl)) hun
  | 4, hk, _, hP, _, _, _ => exact headOk_load hk (hP (.inr rfl)) hun
  | 5, hk, _, _, hQ, _, _ => exact headOk_load hk (hQ (.inr rfl)) hun
  | 6, hk, _, _, _, _, _ => exact headOk_add hk hun
  | 7, hk, _, _, _, hF7, _ => exact headOk_free hk hUf (hF7 rfl)
  | 8, hk, _, _, _, _, hF8 => exact headOk_free hk hUf (hF8 rfl)
  | k + 9, hk, _, _, _, _, _ =>
      exact HeadOkAA.ofHeadOk (GlueF6FullRet1.headOk_nil (by rw [hk]; simp))

/-- **(1) from a run invariant table**: `RunHypF6XWitnessRetStmt` from a table `WRJ` on `wrL` that
holds at every reached position (`reach_wrJ`) and gives `WRHeadFacts` at each index. The
`AAWitnessRetTplFacts` exports `WRJ` and `reach_wrJ`. -/
theorem runHypF6X_witness_ret_of (WRJ : block dtyp → Nat → VPos → Prop)
    (reach_wrJ : ∀ F x, Reach6 witness_retP F x → TInv wrL WRJ x)
    (hJ : ∀ F x k, Reach6 witness_retP F x → x.top.code = witness_retB0.blk_code.drop k →
      WRJ witness_retB0 k x → WRHeadFacts k x) :
    AAWitnessRetRunHyp.RunHypF6XWitnessRetStmt :=
  RunHypTplF6AA.runHypF6X_AA_of_tpl wrL WRJ reach_wrJ
    (fun F x b k hR hb _ hc hI => by
      have hb : b ∈ [witness_retB0] := hb
      rw [List.mem_singleton] at hb; subst hb
      exact headOk_wr hR hc (hJ F x k hR hc hI))
    AAWitnessRetHeadOkInit.notBadPlaceInit_wr

end Equiv.Whole.AAWitnessRetHeadOk
