import Equiv.Whole.RunHypF6G7wStatic
import Equiv.Whole.F6RunHypInstF4
import Equiv.Whole.FnF4AggI64RunHypStore
import Equiv.Whole.BadLogGlobalsExamples

/-!
# `RunHypF6` on `g7w_memcpy.ll`: the run-dependent conjuncts from per-position facts

`RunHypF6G7wStatic.runHypF6_g7w_of` gives `RunHypF6 g7wP` from its run-dependent conjuncts. This
file proves all of them except `AddrAdmissible` from `G7wFacts x` at every
`Reach6 g7wP` position, as `RunHypG7rtF6.G7Facts` does for `g7_roundtrip.ll`. `G7wFacts` is the
obligation list for the run invariant (the multi-block straight-line template):

* `Slot8 x a aid`: an 8-byte access at `a` into allocation `aid` is in `[0, 2^64)`, `aid` is live, and
  `logG`'s entry for `aid` starts at `a`, has at least 8 bytes and an alignment divisible by 8.
* Per position, over the entry block's suffix `g7wB0.blk_code.drop k` or empty code:
  * the access table (`g7w_accessOps`): `%s` at the `store` (`k = 4`) and as the first `memcpy`'s
    source (`k = 5`); `@gd` as its destination (`k = 5`) and the second `memcpy`'s source (`k = 7`);
    `%h` as the second `memcpy`'s destination (`k = 7`) and at the `load` (`k = 8`);
  * `bad3_g7w`: `BadAccess`/`BadAlign`/`BadBound` over `withLogG` (keys below `B < 2^20` at the
    `alloca`s, `Slot8` at the `store` and the `load`);
  * `not_badBoundMalloc_g7w`: keys below `B < 2^20` at the `malloc` (`k = 6`);
  * `not_badIntrAccess_g7w`: `Slot8` of both operands of both `memcpy`s (`AccOk8`);
  * `not_badStoreRange_g7w`: `%p`'s address in `[0, 2^64)` at the `store`;
  * `not_badWild_g7w`, `not_badDangling_g7w`: every accessed operand is a `Slot8` pointer;
  * `not_badPtrMix_g7w`: at the `load` (`k = 8`), `%h`'s 8 bytes are one pointer's bytes in order.
* `runHypF6_g7w_facts`: `RunHypF6 g7wP` from `G7wFacts` at every reached position and
  `AddrAdmissible g7wP`.

Standard axioms only.
-/

namespace Equiv.Whole.RunHypG7wFactsF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.MemIntrReachedF6 Equiv.Whole.RunHypF6G7wStatic
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId sId c8)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE i1 memcpyS yId qId)
open Equiv.Whole.LdstReachedF6 (aId)
open Equiv.Whole.RunHypF3Ctl (not_badInbounds_of_head not_badBound_of_head not_badAlign_of_none
  not_badAccess_of_none headAccess_none_of_alloca)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## Helpers -/

/-- A local bound to a value evaluates to it. -/
theorem evalTo_local {F : FTab} {x : VPos} {t : Option dtyp} {id : raw_id} {v : dvalue}
    (h : Maps.lookup id (locals x.st) = some v) : EvalTo F t (EXP_Ident (ID_Local id)) x.st v :=
  fun r _ k => VRun_atom r _ _ k _ _ h

/-- **An 8-byte access at `a` into the allocation `aid` that every clause allows**: the bytes are in
`[0, 2^64)`, `aid` is live in Vellvm's memory, and `logG`'s entry for `aid` starts at `a`, has at
least 8 bytes, and an alignment divisible by 8. -/
def Slot8 (x : VPos) (a : Z) (aid : N) : Prop :=
  0 ≤ a.toInt ∧ a.toInt + 8 ≤ 2 ^ 64 ∧ VLiveAid x.st.1 aid ∧
    ∃ le, GlueF4.logG (lower g7wP) x aid = some le ∧ le.base = a ∧ 8 ≤ le.size.toNat ∧
      8 ∣ le.align.toNat

theorem memIntr_memcpy : Equiv.Corr.memIntr? memcpyS = some .memcpy := by decide +kernel
theorem memIntr_malloc : Equiv.Corr.memIntr? (string% "malloc") = none := by decide +kernel

/-- `Slot8` gives `BadIntrAccess`'s `AccOk8` (no global of `g7wP` is `constant`). -/
theorem accOk8_of_slot8 {x : VPos} {w : Bool} {a : Z} {aid : N} (h : Slot8 x a aid) :
    FnF4AggI64RunHypPuts.AccOk8 (lower g7wP) x w a aid := by
  obtain ⟨h0, h1, -, le, hle, hb, hs, -⟩ := h
  refine ⟨h0, h1, ⟨le, hle, hb, hs⟩, fun _ g hg hc => ?_⟩
  rw [lower_g7w] at hg
  rw [g7w_globals_nonconst g hg] at hc
  cases hc

/-- **A `load`/`store` of `ptr`, `align 8`, through a `Slot8` pointer** is neither a bad access nor
misaligned over `withLogG`. -/
theorem acc_ok8 {F : FTab} {x : VPos} {du : dtyp} {e : exp dtyp} {a : Z} {aid : N}
    (hA : headAccess (GlueF4.withLogG (lower g7wP) x) = some (ptrT, accAlign ptrT [al8], du, e))
    (hev : EvalTo F (some du) e x.st (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hS : Slot8 x a aid) :
    ¬ BadAccess F (GlueF4.withLogG (lower g7wP) x) ∧ ¬ BadAlign F (GlueF4.withLogG (lower g7wP) x) := by
  obtain ⟨h0, h1, -, le, hle, hb, hs, ha⟩ := hS
  have hss8 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT).toNat = 8 := by
    decide +kernel
  have hacc : (accAlign ptrT [al8]).toNat = 8 := by decide +kernel
  refine ⟨?_, ?_⟩
  · rintro (⟨t', k, du', e', v, a', aid', hh, he, hp, hn⟩ |
      ⟨t', k, du', e', v, a', aid', le', hh, he, hp, hle', hn⟩)
    · rw [hA] at hh; cases hh
      cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev he
      cases hp
      rw [hss8] at hn
      exact hn ⟨h0, by push_cast; omega⟩
    · rw [hA] at hh; cases hh
      cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev he
      cases hp
      change GlueF4.logG (lower g7wP) x aid = some le' at hle'
      rw [hle] at hle'; cases hle'
      rw [hss8] at hn
      subst hb
      simp only [inAlloc, Int.sub_self, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hn
      omega
  · rintro ⟨t', k, du', e', v, a', aid', le', hh, he, hp, hle', hn⟩
    rw [hA] at hh; cases hh
    cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev he
    cases hp
    change GlueF4.logG (lower g7wP) x aid = some le' at hle'
    rw [hle] at hle'; cases hle'
    rw [hacc] at hn
    exact hn ⟨ha, by rw [hb]; simp⟩

/-- **An `alloca` of at most 8 bytes at alignment 4 or 8, under keys below `B < 2^20`, is within the
budget.** -/
theorem allocOk_kb {σ : state} {B : Nat} (hB : 1 ≤ B) (hB' : B < 2 ^ 20)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ) B) (al req : Nat) (hal : al = 4 ∨ al = 8)
    (hreq : req ≤ 8) : AllocOk (vlive σ) req al (nextAddr σ al) := by
  have hv : vlive σ < B := Equiv.Ops.MemInvInitF4.vlive_lt hB hK
  have hn := Equiv.Ops.MemInvInitF4.nextKey_le hB hK (N.ofNat al)
  have hal' : (N.ofNat al).toNat = al := by rcases hal with rfl | rfl <;> rfl
  rw [hal'] at hn
  change 0 < nextAddr σ al ∧ nextAddr σ al ≤ B + al at hn
  unfold AllocOk BV Equiv.Ops.PlaceOk.B
  rcases hal with rfl | rfl <;> omega

/-! ## The access table -/

section access

set_option maxRecDepth 10000 in
/-- **The access table of `g7w_memcpy.ll`**: in the entry block, the accessed pointer operands are
`%s` (the `store`, `k = 4`, and the first `memcpy`'s source, `k = 5`), `@gd` (the first `memcpy`'s
destination, `k = 5`, and the second's source, `k = 7`) and `%h` (the second `memcpy`'s
destination, `k = 7`, and the `load`, `k = 8`). -/
theorem g7w_accessOps {x : VPos} {k : Nat} (hcode : x.top.code = g7wB0.blk_code.drop k) :
    ∀ o ∈ headAccessOps x, ((k = 4 ∨ k = 5) ∧ o = (ptrT, locE sId)) ∨
      ((k = 5 ∨ k = 7) ∧ o = (ptrT, EXP_Ident (ID_Global gdId))) ∨
      ((k = 7 ∨ k = 8) ∧ o = (ptrT, locE hId)) := by
  intro o ho
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hblk⟩ := g7w_code
  rw [hblk] at hcode
  unfold headAccessOps headAccess GlueF4.headMemIntr at ho
  rw [hcode] at ho
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp [List.drop, memIntr_memcpy, memIntr_malloc, GlueF4.intrAccesses] at ho
  all_goals first
    | (subst ho; simp)
    | (rcases ho with rfl | rfl <;> simp)

/-- An empty block accesses nothing. -/
theorem accessOps_nil {x : VPos} (hcode : x.top.code = []) : headAccessOps x = [] := by
  unfold headAccessOps headAccess GlueF4.headMemIntr
  rw [hcode]; rfl

/-- **Every accessed operand is a `Slot8` pointer**, from the three pointers' facts. -/
theorem opSlot_g7w {F : FTab} {x : VPos} {k : Nat} (hcode : x.top.code = g7wB0.blk_code.drop k)
    (hS : k = 4 ∨ k = 5 → ∃ a aid, Maps.lookup sId (locals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ Slot8 x a aid)
    (hG : k = 5 ∨ k = 7 → ∃ a aid, Maps.lookup gdId (globals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ Slot8 x a aid)
    (hH : k = 7 ∨ k = 8 → ∃ a aid, Maps.lookup hId (locals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ Slot8 x a aid) :
    ∀ o ∈ headAccessOps x, ∃ a aid,
      EvalTo F (some o.1) o.2 x.st (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ Slot8 x a aid := by
  intro o ho
  rcases g7w_accessOps hcode o ho with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩
  · obtain ⟨a, aid, hl, hs⟩ := hS hk
    exact ⟨a, aid, evalTo_local hl, hs⟩
  · obtain ⟨a, aid, hl, hs⟩ := hG hk
    exact ⟨a, aid, BadLogGlobalsExamples.evalTo_global hl, hs⟩
  · obtain ⟨a, aid, hl, hs⟩ := hH hk
    exact ⟨a, aid, evalTo_local hl, hs⟩

/-- **NoWildAccess from `Slot8` operands.** -/
theorem not_badWild_of {F : FTab} {x : VPos}
    (h : ∀ o ∈ headAccessOps x, ∃ a aid,
      EvalTo F (some o.1) o.2 x.st (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ Slot8 x a aid) :
    ¬ BadWild F x := by
  rintro ⟨o, p, ho, hev, hw⟩
  obtain ⟨a, aid, hev', -⟩ := h o ho
  have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev hev'
  simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
  subst this; cases hw

/-- **NoDanglingObs from `Slot8` operands.** -/
theorem not_badDangling_of {F : FTab} {x : VPos}
    (h : ∀ o ∈ headAccessOps x, ∃ a aid,
      EvalTo F (some o.1) o.2 x.st (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ Slot8 x a aid) :
    ¬ BadDangling F x := by
  rintro ⟨o, v, c, aid', ho, hev, hp, hnl⟩
  obtain ⟨a, aid, hev', -, -, hlive, -⟩ := h o ho
  rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev hev'] at hp
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨-, rfl⟩ := hp
  exact hnl hlive

/-- `Slot8` operands hold vacuously at an empty block. -/
theorem opSlot_nil {F : FTab} {x : VPos} (hcode : x.top.code = []) :
    ∀ o ∈ headAccessOps x, ∃ a aid,
      EvalTo F (some o.1) o.2 x.st (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ Slot8 x a aid := by
  intro o ho
  rw [accessOps_nil hcode] at ho
  exact absurd ho (List.not_mem_nil)

end access

/-! ## `Bad` over `withLogG` -/

set_option maxRecDepth 10000 in
/-- **`BadAccess`, `BadAlign` and `BadBound` over `withLogG`, per position**: keys below `B < 2^20`
at the two `alloca`s, and `Slot8` of `%s` at the `store` (`k = 4`) and of `%h` at the `load`
(`k = 8`). -/
theorem bad3_g7w {F : FTab} {x : VPos} {k : Nat} (hcode : x.top.code = g7wB0.blk_code.drop k)
    (hK : k ≤ 1 → ∃ B, 1 ≤ B ∧ B < 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B)
    (hS : k = 4 → ∃ a aid, Maps.lookup sId (locals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ Slot8 x a aid)
    (hH : k = 8 → ∃ a aid, Maps.lookup hId (locals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ Slot8 x a aid) :
    ¬ BadAccess F (GlueF4.withLogG (lower g7wP) x) ∧ ¬ BadAlign F (GlueF4.withLogG (lower g7wP) x) ∧
      ¬ BadBound F (GlueF4.withLogG (lower g7wP) x) := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hblk⟩ := g7w_code
  rw [hblk] at hcode
  have hy : (GlueF4.withLogG (lower g7wP) x).top.code = x.top.code := rfl
  have hys : (GlueF4.withLogG (lower g7wP) x).st = x.st := rfl
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp only [List.drop] at hcode <;> rw [← hy] at hcode
  · -- `k = 0`: `%a = alloca i32, align 4`
    have hA := headAccess_none_of_alloca hcode
    refine ⟨not_badAccess_of_none hA, not_badAlign_of_none hA, ?_⟩
    rintro ⟨id, t, anns, md, c, n, h', hn, hno⟩
    rw [hcode] at h'
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at h'
    obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := h'
    have hn1 : n = 1 := hn
    subst hn1
    have e3 : (declAlign i32 [al4]).toNat = 4 := by decide +kernel
    have e4 : (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by
      decide +kernel
    rw [e3, e4, hys] at hno
    obtain ⟨B, hB1, hB2, hKB⟩ := hK (by omega)
    exact hno (allocOk_kb hB1 hB2 hKB 4 4 (.inl rfl) (by decide))
  · -- `k = 1`: `%s = alloca ptr, align 8`
    have hA := headAccess_none_of_alloca hcode
    refine ⟨not_badAccess_of_none hA, not_badAlign_of_none hA, ?_⟩
    rintro ⟨id, t, anns, md, c, n, h', hn, hno⟩
    rw [hcode] at h'
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at h'
    obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := h'
    have hn1 : n = 1 := hn
    subst hn1
    have e3 : (declAlign ptrT [al8]).toNat = 8 := by decide +kernel
    have e4 : (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT).toNat = 8 := by
      decide +kernel
    rw [e3, e4, hys] at hno
    obtain ⟨B, hB1, hB2, hKB⟩ := hK (by omega)
    exact hno (allocOk_kb hB1 hB2 hKB 8 8 (.inr rfl) (by decide))
  · have hA : headAccess (GlueF4.withLogG (lower g7wP) x) = none := by unfold headAccess; rw [hcode]
    exact ⟨not_badAccess_of_none hA, not_badAlign_of_none hA,
      not_badBound_of_head hcode (by intro _ _ _ h; cases h)⟩
  · have hA : headAccess (GlueF4.withLogG (lower g7wP) x) = none := by unfold headAccess; rw [hcode]
    exact ⟨not_badAccess_of_none hA, not_badAlign_of_none hA,
      not_badBound_of_head hcode (by intro _ _ _ h; cases h)⟩
  · -- `k = 4`: `store ptr %p, ptr %s, align 8`
    obtain ⟨a, aid, hl, hs⟩ := hS rfl
    have hA : headAccess (GlueF4.withLogG (lower g7wP) x) =
        some (ptrT, accAlign ptrT [al8], ptrT, locE sId) := by unfold headAccess; rw [hcode]
    obtain ⟨h1, h2⟩ := acc_ok8 (F := F) hA (evalTo_local hl) hs
    exact ⟨h1, h2, not_badBound_of_head hcode (by intro _ _ _ h; cases h)⟩
  · have hA : headAccess (GlueF4.withLogG (lower g7wP) x) = none := by unfold headAccess; rw [hcode]
    exact ⟨not_badAccess_of_none hA, not_badAlign_of_none hA,
      not_badBound_of_head hcode (by intro _ _ _ h; cases h)⟩
  · have hA : headAccess (GlueF4.withLogG (lower g7wP) x) = none := by unfold headAccess; rw [hcode]
    exact ⟨not_badAccess_of_none hA, not_badAlign_of_none hA,
      not_badBound_of_head hcode (by intro _ _ _ h; cases h)⟩
  · have hA : headAccess (GlueF4.withLogG (lower g7wP) x) = none := by unfold headAccess; rw [hcode]
    exact ⟨not_badAccess_of_none hA, not_badAlign_of_none hA,
      not_badBound_of_head hcode (by intro _ _ _ h; cases h)⟩
  · -- `k = 8`: `%q = load ptr, ptr %h, align 8`
    obtain ⟨a, aid, hl, hs⟩ := hH rfl
    have hA : headAccess (GlueF4.withLogG (lower g7wP) x) =
        some (ptrT, accAlign ptrT [al8], ptrT, locE hId) := by unfold headAccess; rw [hcode]
    obtain ⟨h1, h2⟩ := acc_ok8 (F := F) hA (evalTo_local hl) hs
    exact ⟨h1, h2, not_badBound_of_head hcode (by intro _ _ _ h; cases h)⟩
  · have hA : headAccess (GlueF4.withLogG (lower g7wP) x) = none := by unfold headAccess; rw [hcode]
    exact ⟨not_badAccess_of_none hA, not_badAlign_of_none hA,
      not_badBound_of_head hcode (by intro _ _ _ h; cases h)⟩
  · have hA : headAccess (GlueF4.withLogG (lower g7wP) x) = none := by unfold headAccess; rw [hcode]
    exact ⟨not_badAccess_of_none hA, not_badAlign_of_none hA,
      not_badBound_of_head hcode (by intro _ _ _ h; cases h)⟩
  · have hA : headAccess (GlueF4.withLogG (lower g7wP) x) = none := by unfold headAccess; rw [hcode]
    refine ⟨not_badAccess_of_none hA, not_badAlign_of_none hA, ?_⟩
    rintro ⟨id, t, anns, md, c, n, h', -⟩
    rw [hcode] at h'; cases h'
  · have hA : headAccess (GlueF4.withLogG (lower g7wP) x) = none := by unfold headAccess; rw [hcode]
    refine ⟨not_badAccess_of_none hA, not_badAlign_of_none hA, ?_⟩
    rintro ⟨id, t, anns, md, c, n, h', -⟩
    rw [hcode] at h'; cases h'

/-- **`BadAccess`, `BadAlign` and `BadBound` at an empty block.** -/
theorem bad3_nil {F : FTab} {x : VPos} (hcode : x.top.code = []) :
    ¬ BadAccess F (GlueF4.withLogG (lower g7wP) x) ∧ ¬ BadAlign F (GlueF4.withLogG (lower g7wP) x) ∧
      ¬ BadBound F (GlueF4.withLogG (lower g7wP) x) := by
  have hc : (GlueF4.withLogG (lower g7wP) x).top.code = [] := hcode
  have hA : headAccess (GlueF4.withLogG (lower g7wP) x) = none := by unfold headAccess; rw [hc]
  refine ⟨not_badAccess_of_none hA, not_badAlign_of_none hA, ?_⟩
  rintro ⟨id, t, anns, md, c, n, h', -⟩
  rw [hc] at h'; cases h'

/-! ## `BadBoundMalloc` -/

set_option maxRecDepth 10000 in
/-- **`BadBoundMalloc`, per position**: at the `malloc(i64 8)` (`k = 6`), keys below `B < 2^20`. -/
theorem not_badBoundMalloc_g7w {F : FTab} {x : VPos} {k : Nat}
    (hcode : x.top.code = g7wB0.blk_code.drop k)
    (hK : k = 6 → ∃ B, 1 ≤ B ∧ B < 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) :
    ¬ GlueF4.BadBoundMalloc F x := by
  rintro ⟨t, e, v, vb, hh, hev, hvb, hnot⟩
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hblk⟩ := g7w_code
  rw [hblk] at hcode
  unfold GlueF4.headMalloc at hh
  rw [hcode] at hh
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp [List.drop] at hh
  -- `k = 6`
  obtain ⟨-, rfl, rfl⟩ := hh
  have hl8 : EvalTo F (some i64) c8 x.st
      (DVALUE_Base (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 8))) := by
    intro T O r _ k
    exact VRun_atom r _ _ k _ _ (FnF4AggI64RunHypPuts.atom_dec8 _)
  cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev hl8
  simp only [dvalue_to_dvalue_base] at hvb
  cases hvb
  simp only [FnF4AggI64RunHypStore.req8, FnF4AggI64RunHypStore.mallocAlign8] at hnot
  obtain ⟨B, hB1, hB2, hKB⟩ := hK rfl
  exact hnot (allocOk_kb hB1 hB2 hKB 8 8 (.inr rfl) (Nat.le_refl _))

/-- **`BadBoundMalloc` at an empty block.** -/
theorem not_badBoundMalloc_nil {F : FTab} {x : VPos} (hcode : x.top.code = []) :
    ¬ GlueF4.BadBoundMalloc F x := by
  rintro ⟨t, e, v, vb, hh, -⟩
  unfold GlueF4.headMalloc at hh
  rw [hcode] at hh; cases hh

/-! ## `BadIntrAccess` -/

set_option maxRecDepth 10000 in
/-- **`BadIntrAccess`, per position**: at the two `memcpy(…, i64 8)`s (`k = 5, 7`), both operands
are `Slot8` pointers (`opSlot_g7w`), so each 8-byte access is `AccOk8`. -/
theorem not_badIntrAccess_g7w {F : FTab} {x : VPos} {k : Nat}
    (hcode : x.top.code = g7wB0.blk_code.drop k)
    (hO : ∀ o ∈ headAccessOps x, ∃ a aid,
      EvalTo F (some o.1) o.2 x.st (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ Slot8 x a aid) :
    ¬ GlueF4.BadIntrAccess (lower g7wP) F x := by
  rintro ⟨i, args, a, w, tl, el, lv, lb, v, addr, aid, hh, hmem, h2, hev, hlb, -, hv, hptr, hd⟩
  have hao : a ∈ headAccessOps x := by
    unfold headAccessOps
    rw [hh]
    exact List.mem_append_right _ (List.mem_map.2 ⟨(a, w), hmem, rfl⟩)
  obtain ⟨a', aid', hev', hs⟩ := hO a hao
  cases Equiv.Whole.RunHypF3Reach.EvalTo.det hv hev'
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hptr
  obtain ⟨rfl, rfl⟩ := hptr
  -- the length operand is `i64 8` at both `memcpy`s
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hblk⟩ := g7w_code
  rw [hblk] at hcode
  have hc2 : el = c8 ∧ tl = i64 := by
    unfold GlueF4.headMemIntr at hh
    rw [hcode] at hh
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      simp [List.drop, memIntr_memcpy, memIntr_malloc] at hh
    all_goals
      obtain ⟨-, rfl⟩ := hh
      simp at h2
      exact ⟨h2.2.symm, h2.1.symm⟩
  obtain ⟨rfl, rfl⟩ := hc2
  have hl8 : EvalTo F (some i64) c8 x.st
      (DVALUE_Base (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 8))) := by
    intro T O r _ k
    exact VRun_atom r _ _ k _ _ (FnF4AggI64RunHypPuts.atom_dec8 _)
  cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev hl8
  simp only [dvalue_to_dvalue_base] at hlb
  cases hlb
  rw [FnF4AggI64RunHypPuts.len8_unsigned] at hd
  exact FnF4AggI64RunHypPuts.not_bad_of_accOk8 (accOk8_of_slot8 hs) hd

/-- **`BadIntrAccess` at an empty block.** -/
theorem not_badIntrAccess_nil {F : FTab} {x : VPos} (hcode : x.top.code = []) :
    ¬ GlueF4.BadIntrAccess (lower g7wP) F x := by
  rintro ⟨i, args, a, w, tl, el, lv, lb, v, addr, aid, hh, -⟩
  unfold GlueF4.headMemIntr at hh
  rw [hcode] at hh; cases hh

/-! ## `BadStoreRange` -/

set_option maxRecDepth 10000 in
/-- **`BadStoreRange`, per position**: the stored pointer `%p` (`k = 4`) is in `[0, 2^64)`. -/
theorem not_badStoreRange_g7w {F : FTab} {x : VPos} {k : Nat}
    (hcode : x.top.code = g7wB0.blk_code.drop k)
    (hp : k = 4 → ∃ A pr, Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (A, pr))) ∧
      0 ≤ A.toInt ∧ A.toInt < 2 ^ 64) :
    ¬ BadStoreRange F x := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hblk⟩ := g7w_code
  rw [hblk] at hcode
  rintro ⟨id, t, ev, pa, anns, md, c, v, a, hc, hev, hav, hnr⟩
  rw [hc] at hcode
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp only [List.drop] at hcode
  all_goals first
    | (simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at hcode; done)
    | (simp at hcode; done)
    | skip
  simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Store.injEq] at hcode
  obtain ⟨⟨⟨-, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := hcode
  obtain ⟨A, pr, hl, h0, h1⟩ := hp rfl
  rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hl)] at hav
  simp only [ptrLeaves, List.mem_singleton] at hav
  subst hav
  exact hnr ⟨h0, h1⟩

/-- **`BadStoreRange` at an empty block.** -/
theorem not_badStoreRange_nil {F : FTab} {x : VPos} (hcode : x.top.code = []) :
    ¬ BadStoreRange F x := by
  rintro ⟨id, t, ev, pa, anns, md, c, v, a, hc, -⟩
  rw [hcode] at hc; cases hc

/-! ## `NoPtrMix` -/

set_option maxRecDepth 10000 in
/-- **NoPtrMix, per position**: at the `load` (`k = 8`), `%h`'s 8 bytes are one pointer's bytes in
order. -/
theorem not_badPtrMix_g7w {F : FTab} {x : VPos} {k : Nat} (hcode : x.top.code = g7wB0.blk_code.drop k)
    (hs : k = 8 → ∃ a aid pp ow, Maps.lookup hId (locals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
      ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (a.toInt + j)) =
        some (BYTE_Pointer pp (N.ofNat j), ow)) :
    ¬ BadPtrMix F x := by
  apply F6Examples.not_badPtrMix_of_onePtrBytes
  rintro bs ⟨id, t, du, e, anns, md, cc, b, o, hc, hev, ho, hbs⟩
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hblk⟩ := g7w_code
  rw [hblk, hc] at hcode
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp only [List.drop] at hcode
  all_goals first
    | (simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at hcode; done)
    | (simp at hcode; done)
    | skip
  simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Load.injEq] at hcode
  obtain ⟨⟨⟨-, rfl, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := hcode
  obtain ⟨as, aid, pp, ow, hl, h8⟩ := hs rfl
  have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hl)
  simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
  subst this
  simp only [ptrOffs, List.mem_singleton] at ho
  subst ho
  unfold Equiv.Ops.memV at h8
  unfold vmem at hbs
  have e8 : ∀ j : Nat, j < 8 → read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory
      (Z.ofInt (as.toInt + ((j : Nat) : Int))) = some (BYTE_Pointer pp (N.ofNat j), ow) := h8
  have b0 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 0)) =
      some (BYTE_Pointer pp (N.ofNat 0), ow) := e8 0 (by decide)
  have b1 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 1)) =
      some (BYTE_Pointer pp (N.ofNat 1), ow) := e8 1 (by decide)
  have b2 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 2)) =
      some (BYTE_Pointer pp (N.ofNat 2), ow) := e8 2 (by decide)
  have b3 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 3)) =
      some (BYTE_Pointer pp (N.ofNat 3), ow) := e8 3 (by decide)
  have b4 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 4)) =
      some (BYTE_Pointer pp (N.ofNat 4), ow) := e8 4 (by decide)
  have b5 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 5)) =
      some (BYTE_Pointer pp (N.ofNat 5), ow) := e8 5 (by decide)
  have b6 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 6)) =
      some (BYTE_Pointer pp (N.ofNat 6), ow) := e8 6 (by decide)
  have b7 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 7)) =
      some (BYTE_Pointer pp (N.ofNat 7), ow) := e8 7 (by decide)
  simp [List.range, List.range.loop] at hbs
  change List.mapM _ ([0, 1, 2, 3, 4, 5, 6, 7] : List Int) = some bs at hbs
  simp only [List.mapM_cons, List.mapM_nil, b0, b1, b2, b3, b4, b5, b6, b7, Option.map_some] at hbs
  simp at hbs
  subst hbs
  exact ⟨pp, rfl⟩

/-- **NoPtrMix at an empty block.** -/
theorem not_badPtrMix_nil {F : FTab} {x : VPos} (hcode : x.top.code = []) : ¬ BadPtrMix F x := by
  apply F6Examples.not_badPtrMix_of_onePtrBytes
  rintro bs ⟨id, t, du, e, anns, md, cc, b, o, hc, -⟩
  rw [hcode] at hc; cases hc

/-! ## Assembly -/

/-- **What the run invariant must give at each reached position of `g7w_memcpy.ll`**: either the
code is empty (blocks `yes`/`no`, or the entry block's terminator), or it is the entry block's suffix
after `k` instructions and:
* at the `alloca`s (`k ≤ 1`) and the `malloc` (`k = 6`), Vellvm's keys are below some `B` with
  `1 ≤ B < 2^20`;
* at the `store` (`k = 4`), `%p` is a pointer whose address is in `[0, 2^64)`;
* at the `store` and the first `memcpy` (`k = 4, 5`), `%s` is a `Slot8` allocation pointer;
* at the two `memcpy`s (`k = 5, 7`), `@gd` is a `Slot8` allocation pointer;
* at the second `memcpy` and the `load` (`k = 7, 8`), `%h` is a `Slot8` allocation pointer;
* at the `load` (`k = 8`), `%h`'s 8 bytes are one pointer's bytes in order. -/
def G7wFacts (x : VPos) : Prop :=
  x.top.code = [] ∨ ∃ k, x.top.code = g7wB0.blk_code.drop k ∧
    (k ≤ 1 ∨ k = 6 → ∃ B, 1 ≤ B ∧ B < 2 ^ 20 ∧
      Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) ∧
    (k = 4 → ∃ A pr, Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (A, pr))) ∧
      0 ≤ A.toInt ∧ A.toInt < 2 ^ 64) ∧
    (k = 4 ∨ k = 5 → ∃ a aid, Maps.lookup sId (locals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ Slot8 x a aid) ∧
    (k = 5 ∨ k = 7 → ∃ a aid, Maps.lookup gdId (globals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ Slot8 x a aid) ∧
    (k = 7 ∨ k = 8 → ∃ a aid, Maps.lookup hId (locals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ Slot8 x a aid) ∧
    (k = 8 → ∃ a aid pp ow, Maps.lookup hId (locals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
      ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (a.toInt + j)) =
        some (BYTE_Pointer pp (N.ofNat j), ow))

/-- **`Slot8` operands at every position with `G7wFacts`.** -/
theorem opSlot_of_facts {F : FTab} {x : VPos} (h : G7wFacts x) :
    ∀ o ∈ headAccessOps x, ∃ a aid,
      EvalTo F (some o.1) o.2 x.st (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ Slot8 x a aid := by
  rcases h with h0 | ⟨k, hc, -, -, hS, hG, hH, -⟩
  · exact opSlot_nil h0
  · exact opSlot_g7w hc hS hG hH

/-- **`RunHypF6 g7wP` from the per-position facts and `AddrAdmissible`.** Every run-dependent
hypothesis of `RunHypF6G7wStatic.runHypF6_g7w_of` other than `AddrAdmissible` is discharged by the
lemmas above. -/
theorem runHypF6_g7w_facts (hI : ∀ F x, Reach6 g7wP F x → G7wFacts x) (hA : AddrAdmissible g7wP) :
    RunHypF6 g7wP := by
  refine runHypF6_g7w_of (fun F x hR => ?_) (fun F x hR => ?_) (fun F x hR => ?_) hA
    (fun F x hR => ?_) (fun F x hR => ?_) (fun F x hR => ?_) (fun F x hR => ?_)
  · rcases hI F x hR with h0 | ⟨k, hc, hK, -, hS, -, hH, -⟩
    · exact bad3_nil h0
    · exact bad3_g7w hc (fun h => hK (.inl h)) (fun h => hS (.inl h)) (fun h => hH (.inr h))
  · rcases hI F x hR with h0 | ⟨k, hc, hK, -⟩
    · exact not_badBoundMalloc_nil h0
    · exact not_badBoundMalloc_g7w hc (fun h => hK (.inr h))
  · rcases hI F x hR with h0 | ⟨k, hc, -⟩
    · exact not_badIntrAccess_nil h0
    · exact not_badIntrAccess_g7w hc (opSlot_of_facts (hI F x hR))
  · rcases hI F x hR with h0 | ⟨k, hc, -, hp, -⟩
    · exact not_badStoreRange_nil h0
    · exact not_badStoreRange_g7w hc hp
  · exact not_badWild_of (opSlot_of_facts (hI F x hR))
  · exact not_badDangling_of (opSlot_of_facts (hI F x hR))
  · rcases hI F x hR with h0 | ⟨k, hc, -, -, -, -, -, hm⟩
    · exact not_badPtrMix_nil h0
    · exact not_badPtrMix_g7w hc hm

end Equiv.Whole.RunHypG7wFactsF6
