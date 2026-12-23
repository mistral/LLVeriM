import Equiv.Whole.LdstReachedF6
import Equiv.Whole.F6Examples
import Equiv.Whole.F6RunHypInstClauses
import Equiv.Whole.F6RunHypInstF4
import Equiv.Whole.NotBadPlaceInitGen

/-!
# `RunHypF6` for `g7_roundtrip.ll`: the clauses

`g7_roundtrip.ll` (`fixtures/f6-badwild-footprint/`, `LdstReachedF6.g7P`) is the
program behind `LdstReachedF6.g7_store_reached`: `%a`/`%s` allocas, `%x = ptrtoint %a`,
`%p = inttoptr %x`, `store ptr %p, ptr %s`, `%q = load ptr, ptr %s`, `ptrtoint %q`, `icmp`, `br` to
two `ret` blocks. This file collects `RunHypF6 g7P`'s clauses as they are proved. The run-invariant
clauses come from the multi-block straight-line template; the clauses here need no run analysis.

* `noUnnamedAddrObs_g7`: no global or definition of `g7P` is `unnamed_addr`
  (`F6Examples.noUnnamedAddrObs_of_none`).
* `notBadPlaceInit_g7`: AddrAdmissible's initialisation arm (no global; `@main` below `lowBound`).
* Per position, over the entry block's suffix `g7B0.blk_code.drop k` or empty code (blocks
  `yes`/`no`), each from the local facts the run invariant supplies there: `g7_accessOps` (the
  access table: only `%s`, at the `store` and the `load`), `not_badWild_g7`, `not_badDangling_g7`,
  `storeInRange_g7`, `not_badPtrMix_g7`, `notBadPlace_g7`, and their `_nil` forms.
* F4's clauses: `not_bad_g7` (`RunHypF3.Bad` over `withLogG`), `not_badConstWrite_g7`,
  `not_badBoundMalloc_g7`, `not_badPutsByte_g7`, `not_badIntrAccess_g7`, `not_badFree_g7`,
  together `runHypF4At_g7_of`: `RunHypF4At (Reach6 g7P)` from `G7Facts` alone.
* `runHypF6_g7_of`: `RunHypF6 g7P` from `G7Facts` at every reached position. `G7Facts` is the
  obligation list for the run-invariant template, and the only premise left.

Standard axioms only.
-/

namespace Equiv.Whole.RunHypG7rtF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.LdstReachedF6
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

set_option maxRecDepth 100000 in
/-- **NoUnnamedAddrObs for `g7_roundtrip.ll`**: `g7P` has no `unnamed_addr` global or definition. -/
theorem noUnnamedAddrObs_g7 : NoUnnamedAddrObs g7P :=
  F6Examples.noUnnamedAddrObs_of_none _ (by rw [lower_g7]; decide +kernel) (by rw [lower_g7]; decide +kernel)


/-! ## Per-position facts (for the run-invariant template)

Each fact below is stated at a position `x` whose code is a suffix of `@main`'s entry block
(`g7B0.blk_code.drop k`) or empty (blocks `yes`/`no` hold only a `ret`), with the local facts the
template's run invariant must supply at that position. -/

section access
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId sId)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE)

/-- `%y`. -/
abbrev yId : raw_id := Name (string% "y")
/-- `%c`. -/
abbrev cId : raw_id := Name (string% "c")

set_option maxRecDepth 10000 in
/-- **`@main`'s entry block** of `g7_roundtrip.ll`, all eight instructions. -/
theorem g7_code : ∃ m1 m2 m3 m4 m5 m6 m7 m8, g7B0.blk_code =
    [((IId aId, INSTR_Alloca i32 [al4]), m1),
    ((IId sId, INSTR_Alloca ptrT [al8]), m2),
    ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), m3),
    ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), m4),
    ((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, locE sId) [al8]), m5),
    ((IId qId, INSTR_Load ptrT (ptrT, locE sId) [al8]), m6),
    ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE qId) i64)), m7),
    ((IId cId, INSTR_Op (OP_ICmp false .Eq i64 (locE yId) (locE xId))), m8)] :=
  ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- A local bound to a value evaluates to it. -/
theorem evalTo_local {F : FTab} {x : VPos} {t : Option dtyp} {id : raw_id} {v : dvalue}
    (h : Maps.lookup id (locals x.st) = some v) : EvalTo F t (EXP_Ident (ID_Local id)) x.st v :=
  fun r _ k => VRun_atom r _ _ k _ _ h

/-- **The access table of `g7_roundtrip.ll`**: in the entry block, the only accessed pointer
operand is `%s`, at the `store` (`k = 4`) and the `load` (`k = 5`). -/
theorem g7_accessOps {x : VPos} {k : Nat} (hcode : x.top.code = g7B0.blk_code.drop k) :
    ∀ o ∈ headAccessOps x, (k = 4 ∨ k = 5) ∧ o = (ptrT, locE sId) := by
  intro o ho
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hblk⟩ := g7_code
  rw [hblk] at hcode
  unfold headAccessOps headAccess GlueF4.headMemIntr at ho
  rw [hcode] at ho
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp [List.drop] at ho
  all_goals (subst ho; simp)

/-- Blocks `yes`/`no` (empty code, only a `ret`) access nothing. -/
theorem accessOps_nil {x : VPos} (hcode : x.top.code = []) : headAccessOps x = [] := by
  unfold headAccessOps headAccess GlueF4.headMemIntr
  rw [hcode]; rfl

/-- **NoWildAccess, per position**: `%s` holds an allocation pointer. -/
theorem not_badWild_g7 {F : FTab} {x : VPos} {k : Nat} (hcode : x.top.code = g7B0.blk_code.drop k)
    {as : Z} {aid : N}
    (hs : 4 ≤ k → Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (as, some [aid])))) :
    ¬ BadWild F x := by
  rintro ⟨o, a, ho, hev, hw⟩
  obtain ⟨hk, rfl⟩ := g7_accessOps hcode o ho
  have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local (hs (by omega)))
  simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
  subst this; cases hw

/-- **NoWildAccess at an empty block.** -/
theorem not_badWild_nil {F : FTab} {x : VPos} (hcode : x.top.code = []) : ¬ BadWild F x := by
  rintro ⟨o, a, ho, -⟩
  rw [accessOps_nil hcode] at ho
  exact List.not_mem_nil ho

/-- **NoDanglingObs, per position**: `%s` holds a pointer whose allocation is live. -/
theorem not_badDangling_g7 {F : FTab} {x : VPos} {k : Nat} (hcode : x.top.code = g7B0.blk_code.drop k)
    {as : Z} {aid : N}
    (hs : 4 ≤ k → Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (as, some [aid])))
      ∧ VLiveAid x.st.1 aid) :
    ¬ BadDangling F x := by
  rintro ⟨o, v, c, aid', ho, hev, hp, hnl⟩
  obtain ⟨hk, rfl⟩ := g7_accessOps hcode o ho
  obtain ⟨hl, hlive⟩ := hs (by omega)
  rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hl)] at hp
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨-, rfl⟩ := hp
  exact hnl hlive

/-- **NoDanglingObs at an empty block.** -/
theorem not_badDangling_nil {F : FTab} {x : VPos} (hcode : x.top.code = []) : ¬ BadDangling F x := by
  rintro ⟨o, v, c, aid, ho, -⟩
  rw [accessOps_nil hcode] at ho
  exact List.not_mem_nil ho

set_option maxRecDepth 10000 in
/-- **StoreInRange, per position**: the stored pointer `%p` (`k = 4`) is in `[0, 2^64)`; both
`ptrtoint`s are to `i64`, so `BadPtrIntRange` never fires. -/
theorem storeInRange_g7 {F : FTab} {x : VPos} {k : Nat} (hcode : x.top.code = g7B0.blk_code.drop k)
    {A : Z} {pr : Option (List N)}
    (hp : k = 4 → Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (A, pr))) ∧
      0 ≤ A.toInt ∧ A.toInt < 2 ^ 64) :
    ¬ BadStoreRange F x ∧ ¬ BadPtrIntRange F x := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hblk⟩ := g7_code
  rw [hblk] at hcode
  constructor
  · rintro ⟨id, t, ev, pa, anns, md, c, v, a, hc, hev, hav, hnr⟩
    rw [hc] at hcode
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hcode
    all_goals first
      | (simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at hcode; done)
      | (simp at hcode; done)
      | skip
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Store.injEq] at hcode
    obtain ⟨⟨⟨-, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := hcode
    obtain ⟨hl, h0, h1⟩ := hp rfl
    rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hl)] at hav
    simp only [ptrLeaves, List.mem_singleton] at hav
    subst hav
    exact hnr ⟨h0, h1⟩
  · rintro ⟨id, t, e, sz, md, c, a, hc, hsz, -, -⟩
    rw [hc] at hcode
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hcode
    all_goals first
      | (simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at hcode; done)
      | (simp at hcode; done)
      | skip
    all_goals
      simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Op.injEq, exp.OP_Conversion.injEq,
        dtyp.DTYPE_Base.injEq, dtyp_base.DTYPE_I.injEq] at hcode
      obtain ⟨⟨⟨-, -, -, -, rfl⟩, -⟩, -⟩ := hcode
      revert hsz; decide

/-- **StoreInRange at an empty block.** -/
theorem storeInRange_nil {F : FTab} {x : VPos} (hcode : x.top.code = []) :
    ¬ BadStoreRange F x ∧ ¬ BadPtrIntRange F x := by
  constructor
  · rintro ⟨id, t, ev, pa, anns, md, c, v, a, hc, -⟩
    rw [hcode] at hc; cases hc
  · rintro ⟨id, t, e, sz, md, c, a, hc, -⟩
    rw [hcode] at hc; cases hc

set_option maxRecDepth 10000 in
/-- **NoPtrMix, per position**: at the `load` (`k = 5`), `%s`'s 8 bytes are one pointer's
bytes in order. -/
theorem not_badPtrMix_g7 {F : FTab} {x : VPos} {k : Nat} (hcode : x.top.code = g7B0.blk_code.drop k)
    (hs : k = 5 → ∃ as aid pp ow, Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (as, some [aid]))) ∧
      ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (as.toInt + j)) =
        some (BYTE_Pointer pp (N.ofNat j), ow)) :
    ¬ BadPtrMix F x := by
  apply F6Examples.not_badPtrMix_of_onePtrBytes
  rintro bs ⟨id, t, du, e, anns, md, cc, b, o, hc, hev, ho, hbs⟩
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hblk⟩ := g7_code
  rw [hblk, hc] at hcode
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hcode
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

/-- `g7P`'s `lowBound` is small. -/
theorem lowBound_g7 : Equiv.Ops.MemInvInitF4.lowBound (lower g7P) < 100 := by
  rw [lower_g7]; decide +kernel

set_option maxRecDepth 10000 in
/-- **AddrAdmissible's `alloca` arm, per position**: at the two `alloca`s (`k = 0, 1`), Vellvm's
memory has keys below a bound `B` with `1 ≤ B < 2^40` (from `KeysBelow (lowBound + …)` in the run
invariant); then LLVM2Lean accepts Vellvm's next address. No `malloc`. -/
theorem notBadPlace_g7 {F : FTab} {x : VPos} {k : Nat} (hcode : x.top.code = g7B0.blk_code.drop k)
    (hK : k ≤ 1 → ∃ B, 1 ≤ B ∧ B < 2 ^ 40 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) :
    ¬ BadPlace F x := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hblk⟩ := g7_code
  rw [hblk] at hcode
  rintro (⟨id, t, anns, md, c, n, tl, al, hc, hn, htl, hal, hbad⟩ | ⟨t, e, v, vb, hm, -⟩)
  · rw [hc] at hcode
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hcode
    all_goals first
      | (simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at hcode; done)
      | (simp at hcode; done)
      | skip
    · obtain ⟨B, hB1, hB2, hKB⟩ := hK (by omega)
      simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at hcode
      obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := hcode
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
    · obtain ⟨B, hB1, hB2, hKB⟩ := hK (by omega)
      simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at hcode
      obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := hcode
      have hn1 : n = 1 := hn
      subst hn1
      have e1 : allocaAlignL ptrT [al8] = some 8 := by decide +kernel
      rw [e1] at hal; cases hal
      have e2 : Equiv.Bridge.toTy? ptrT = some (.ptr 0) := rfl
      rw [e2] at htl; cases htl
      have e3 : (declAlign ptrT [al8]).toNat = 8 := by decide +kernel
      rw [e3] at hbad
      rcases hbad with h | h
      · exact h (by decide +kernel)
      · exact h (F6RunHypInstClauses.placeOk_next 8 (.inr rfl) hB1 hB2 hKB _ (by decide))
  · unfold GlueF4.headMalloc at hm
    rw [hcode] at hm
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [List.drop] at hm

/-- **AddrAdmissible's `alloca` arm at an empty block.** -/
theorem notBadPlace_nil {F : FTab} {x : VPos} (hcode : x.top.code = []) : ¬ BadPlace F x := by
  rintro (⟨id, t, anns, md, c, n, tl, al, hc, -⟩ | ⟨t, e, v, vb, hm, -⟩)
  · rw [hcode] at hc; cases hc
  · unfold GlueF4.headMalloc at hm
    rw [hcode] at hm; cases hm

end access

set_option maxRecDepth 100000 in
/-- **AddrAdmissible's initialisation arm on `g7_roundtrip.ll`** (no run invariant needed): no
global, and `@main`'s address is below `lowBound`. By `NotBadPlaceInitGen.notBadPlaceInit_gen`. -/
theorem notBadPlaceInit_g7 (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower g7P) F s0 a) : ¬ BadPlaceInit (lower g7P) s0 :=
  Equiv.Whole.NotBadPlaceInitGen.notBadPlaceInit_gen modF4_g7 (by rw [lower_g7]; decide +kernel)
    (by rw [lower_g7]; decide +kernel) _ g7Df rfl
    (by rw [lower_g7, g7_facts.1]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold g7Df g7V; rfl)
    (by have := lowBound_g7; unfold argvLow; omega)
    (Equiv.Whole.NotBadPlaceInitGen.globalsSized_nil (by rw [lower_g7, g7_facts.2.1])) F s0 a hP

section assemble
open Equiv.Whole.F6Mutations (pId qId sId)
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE)
open Equiv.Whole.RunHypF3Ctl (not_badInbounds_of_head not_badBound_of_head not_badAlign_of_none
  not_badAccess_of_none headAccess_none_of_alloca)

/-- **What the run invariant must give at each reached position of `g7_roundtrip.ll`**: either
the code is empty (blocks `yes`/`no`, or the entry block's terminator), or it is the entry
block's suffix after `k` instructions and:
* at the `alloca`s (`k ≤ 1`), Vellvm's keys are below some `B` with `1 ≤ B ≤ 2^20` (`2^20`, not
  `2^40`, so that the request fits F3's live-byte budget `BV = 2^21`, `AllocOk`);
* at the `store` (`k = 4`), `%p` is a pointer whose address is in `[0, 2^64)`;
* from the `store` on (`4 ≤ k`), `%s` is an allocation pointer `(as, some [aid])` of a live id,
  whose log entry is the `alloca`'s own `⟨as, 1 * Store_size ptr, declAlign ptr [align 8]⟩`, with
  `[as, as + 8) ⊆ [0, 2^64)` (F4's `RunHypF3.Bad` at the `store`/`load` through `%s`);
* at the `load` (`k = 5`), `%s`'s 8 bytes are one pointer's bytes in order.
F4's clauses added two things over the F6 clauses' list: the bound `B ≤ 2^20` (was
`B < 2^40`) and, from the `store` on, `%s`'s log entry with its range. Both are what
`F6RunHypInst.reach_inv` supplies for `sir_store_ok.ll` (keys below `lowBound + keyB k`; `Slot`). -/
def G7Facts (x : VPos) : Prop :=
  x.top.code = [] ∨ ∃ k, x.top.code = g7B0.blk_code.drop k ∧
    (k ≤ 1 → ∃ B, 1 ≤ B ∧ B ≤ 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) ∧
    (k = 4 → ∃ A pr, Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (A, pr))) ∧
      0 ≤ A.toInt ∧ A.toInt < 2 ^ 64) ∧
    (4 ≤ k → ∃ as aid, Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (as, some [aid]))) ∧
      VLiveAid x.st.1 aid ∧
      x.log aid = some ⟨as, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT, declAlign ptrT [al8]⟩ ∧
      0 ≤ as.toInt ∧ as.toInt + 8 ≤ 2 ^ 64) ∧
    (k = 5 → ∃ as aid pp ow, Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (as, some [aid]))) ∧
      ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (as.toInt + j)) =
        some (BYTE_Pointer pp (N.ofNat j), ow))

/-! ## F4's clauses (`RunHypF4At`), per position

F4's six run-hypothesis clauses at a position satisfying `G7Facts`, as
`F6RunHypInstF4` for `sir_store_ok.ll`:
* **`RunHypF3.Bad`** over `withLogG` (no global, so `logG` is `x.log`, `logG_g7`):
  * `BadAccess`/`BadAlign` at the `store`/`load` through `%s` (`k = 4, 5`): the address is `%s`'s
    base, its log entry is the `alloca`'s own 8-byte entry, so the access is at offset 0 of an
    allocation of exactly its size, aligned (`F6RunHypInstF4.access_ok_so`);
  * `BadBound` at the two `alloca`s (`k = 0, 1`): keys below `B ≤ 2^20` bound Vellvm's live bytes
    and its next address, so a 4- or 8-byte request is `AllocOk`;
  * `BadInbounds`: no `getelementptr`.
* **`BadConstWrite`**: no global.
* **`BadBoundMalloc`**, **`BadPutsByte`**, **`BadIntrAccess`**, **`BadFree`**: no `call`. -/

/-- `g7_roundtrip.ll` has no global, so the global overlay of the log adds nothing. -/
theorem logG_g7 (x : VPos) (aid : N) : GlueF4.logG (lower g7P) x aid = x.log aid := by
  unfold GlueF4.logG GlueF4.globalLogE
  rw [lower_g7, g7_facts.2.1]
  simp

/-- An `alloca` of at most 8 bytes at alignment 4 or 8, under keys below `B ≤ 2^20`, is within
F3's budget (`AllocOk`). -/
theorem allocOk_g7 {σ : state} {B : Nat} (hB : 1 ≤ B) (hB' : B ≤ 2 ^ 20)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ) B) (al req : Nat) (hal : al = 4 ∨ al = 8)
    (hreq : req ≤ 8) : AllocOk (vlive σ) req al (nextAddr σ al) := by
  have hv : vlive σ < B := Equiv.Ops.MemInvInitF4.vlive_lt hB hK
  have hn := Equiv.Ops.MemInvInitF4.nextKey_le hB hK (N.ofNat al)
  have hal' : (N.ofNat al).toNat = al := by rcases hal with rfl | rfl <;> rfl
  rw [hal'] at hn
  change 0 < nextAddr σ al ∧ nextAddr σ al ≤ B + al at hn
  unfold AllocOk BV Equiv.Ops.PlaceOk.B
  rcases hal with rfl | rfl <;> omega

/-- The access through `%s` (`store ptr …, ptr %s` or `load ptr, ptr %s`) is in range and aligned. -/
theorem access_s_ok {F : FTab} {y : VPos} {as : Z} {aid : N}
    (hA : headAccess y = some (ptrT, accAlign ptrT [al8], ptrT, locE sId))
    (hl : Maps.lookup sId (locals y.st) = some (DVALUE_Base (DVALUE_Pointer (as, some [aid]))))
    (hlog : y.log aid = some ⟨as, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT,
      declAlign ptrT [al8]⟩)
    (h0 : 0 ≤ as.toInt) (hhi : as.toInt + 8 ≤ 2 ^ 64) :
    ¬ BadAccess F y ∧ ¬ BadAlign F y := by
  have hss8 : ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT).toNat : Int) = 8 := by
    decide +kernel
  exact F6RunHypInstF4.access_ok_so (F := F) (al := al8) hA (evalTo_local hl) hlog h0
    (by rw [hss8]; exact hhi) (by decide +kernel)

set_option maxRecDepth 10000 in
/-- **F4's clause 1 (`RunHypF3.Bad` over `withLogG`), per position.** -/
theorem not_bad_g7 {F : FTab} {x : VPos} (hx : G7Facts x) :
    ¬ Bad F (GlueF4.withLogG (lower g7P) x) := by
  have hyl : ∀ aid, (GlueF4.withLogG (lower g7P) x).log aid = x.log aid := logG_g7 x
  have hy : (GlueF4.withLogG (lower g7P) x).top = x.top := rfl
  have hys : (GlueF4.withLogG (lower g7P) x).st = x.st := rfl
  generalize GlueF4.withLogG (lower g7P) x = y at hyl hy hys ⊢
  have hyc : y.top.code = x.top.code := by rw [hy]
  rcases hx with h0 | ⟨k, hcode, hK, -, hs, -⟩
  · exact F6RunHypInstF4.not_bad_nil (hyc.trans h0)
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hblk⟩ := g7_code
  rw [hblk, ← hyc] at hcode
  have hop : ∀ {i : VInstrT} {c : code dtyp}, y.top.code = i :: c → headAccess y = none →
      (∀ id fl t du e idxs, i.1 ≠ (IId id, INSTR_Op (OP_GetElementPtr fl t (du, e) idxs))) →
      (∀ id t anns, i.1 ≠ (IId id, INSTR_Alloca t anns)) → ¬ Bad F y :=
    fun hc hA hg hal => F6RunHypInstF4.not_bad_of (not_badAccess_of_none hA)
      (not_badInbounds_of_head hc hg) (not_badAlign_of_none hA) (not_badBound_of_head hc hal)
  have hs' : ∀ {i : VInstrT} {c : code dtyp}, y.top.code = i :: c →
      headAccess y = some (ptrT, accAlign ptrT [al8], ptrT, locE sId) → 4 ≤ k →
      (∀ id fl t du e idxs, i.1 ≠ (IId id, INSTR_Op (OP_GetElementPtr fl t (du, e) idxs))) →
      (∀ id t anns, i.1 ≠ (IId id, INSTR_Alloca t anns)) → ¬ Bad F y := by
    intro i c hc hA hk hg hal
    obtain ⟨as, aid, hl, -, hlog, h0, hhi⟩ := hs hk
    obtain ⟨hA', hL⟩ := access_s_ok (F := F) hA (by rw [hys]; exact hl) (by rw [hyl]; exact hlog) h0 hhi
    exact F6RunHypInstF4.not_bad_of hA' (not_badInbounds_of_head hc hg) hL (not_badBound_of_head hc hal)
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hcode
  · -- `k = 0`: `%a = alloca i32, align 4`
    obtain ⟨B, hB1, hB2, hKB⟩ := hK (by omega)
    have hA := headAccess_none_of_alloca hcode
    refine F6RunHypInstF4.not_bad_of (not_badAccess_of_none hA)
      (not_badInbounds_of_head hcode (by intro _ _ _ _ _ _ h; cases h)) (not_badAlign_of_none hA) ?_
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
    exact hno (allocOk_g7 hB1 hB2 hKB 4 4 (.inl rfl) (by decide))
  · -- `k = 1`: `%s = alloca ptr, align 8`
    obtain ⟨B, hB1, hB2, hKB⟩ := hK (by omega)
    have hA := headAccess_none_of_alloca hcode
    refine F6RunHypInstF4.not_bad_of (not_badAccess_of_none hA)
      (not_badInbounds_of_head hcode (by intro _ _ _ _ _ _ h; cases h)) (not_badAlign_of_none hA) ?_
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
    exact hno (allocOk_g7 hB1 hB2 hKB 8 8 (.inr rfl) (by decide))
  · -- `k = 2`: `%x = ptrtoint`
    exact hop hcode (by unfold headAccess; rw [hcode]) (by intro _ _ _ _ _ _ h; cases h)
      (by intro _ _ _ h; cases h)
  · -- `k = 3`: `%p = inttoptr`
    exact hop hcode (by unfold headAccess; rw [hcode]) (by intro _ _ _ _ _ _ h; cases h)
      (by intro _ _ _ h; cases h)
  · -- `k = 4`: `store ptr %p, ptr %s, align 8`
    exact hs' hcode (by unfold headAccess; rw [hcode]) (by omega) (by intro _ _ _ _ _ _ h; cases h)
      (by intro _ _ _ h; cases h)
  · -- `k = 5`: `%q = load ptr, ptr %s, align 8`
    exact hs' hcode (by unfold headAccess; rw [hcode]) (by omega) (by intro _ _ _ _ _ _ h; cases h)
      (by intro _ _ _ h; cases h)
  · -- `k = 6`: `%y = ptrtoint`
    exact hop hcode (by unfold headAccess; rw [hcode]) (by intro _ _ _ _ _ _ h; cases h)
      (by intro _ _ _ h; cases h)
  · -- `k = 7`: `%c = icmp`
    exact hop hcode (by unfold headAccess; rw [hcode]) (by intro _ _ _ _ _ _ h; cases h)
      (by intro _ _ _ h; cases h)
  · -- `k ≥ 8`: only the terminator is left
    exact F6RunHypInstF4.not_bad_nil (by rw [hcode]; simp)

/-- The code at a `G7Facts` position: the entry block's suffix `drop k`, or empty. -/
theorem g7_code_of {x : VPos} (hx : G7Facts x) :
    x.top.code = [] ∨ ∃ k, x.top.code = g7B0.blk_code.drop k := by
  rcases hx with h | ⟨k, h, -⟩
  · exact .inl h
  · exact .inr ⟨k, h⟩

/-- **F4's clause 2 (`BadConstWrite`)**: no global. -/
theorem not_badConstWrite_g7 (F : FTab) (x : VPos) : ¬ GlueF4.BadConstWrite (lower g7P) F x := by
  rintro ⟨t, du, e, v, gv, addr, gaddr, aid, g, -, -, -, hg, -⟩
  rw [lower_g7, g7_facts.2.1] at hg
  simp at hg

set_option maxRecDepth 10000 in
/-- **F4's clause 3 (`BadBoundMalloc`)**: no `call`, so no `malloc`. -/
theorem not_badBoundMalloc_g7 {F : FTab} {x : VPos} (hx : G7Facts x) : ¬ GlueF4.BadBoundMalloc F x := by
  rintro ⟨t, e, v, vb, hm, -⟩
  unfold GlueF4.headMalloc at hm
  rcases g7_code_of hx with h0 | ⟨k, hcode⟩
  · rw [h0] at hm; cases hm
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hblk⟩ := g7_code
  rw [hblk] at hcode
  rw [hcode] at hm
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [List.drop] at hm

set_option maxRecDepth 10000 in
/-- **F4's clause 4 (`BadPutsByte`)**: no `call`, so no `puts`. -/
theorem not_badPutsByte_g7 {F : FTab} {x : VPos} (hx : G7Facts x) : ¬ GlueF4.BadPutsByte F x := by
  rintro ⟨iid, dt, f, t, e, pa, anns, obs, md, c, fv, sp, j, d, hc, -⟩
  rcases g7_code_of hx with h0 | ⟨k, hcode⟩
  · rw [h0] at hc; cases hc
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hblk⟩ := g7_code
  rw [hblk] at hcode
  rw [hcode] at hc
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [List.drop] at hc

set_option maxRecDepth 10000 in
/-- **F4's clause 5 (`BadIntrAccess`)**: no `call`, so no memory intrinsic. -/
theorem not_badIntrAccess_g7 {F : FTab} {x : VPos} (hx : G7Facts x) :
    ¬ GlueF4.BadIntrAccess (lower g7P) F x := by
  rintro ⟨i, args, a, w, tl, el, lv, lb, v, addr, aid, hm, -⟩
  unfold GlueF4.headMemIntr at hm
  rcases g7_code_of hx with h0 | ⟨k, hcode⟩
  · rw [h0] at hm; cases hm
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hblk⟩ := g7_code
  rw [hblk] at hcode
  rw [hcode] at hm
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [List.drop] at hm

set_option maxRecDepth 10000 in
/-- **F4's clause 6 (`BadFree`)**: no `call`, so no `free`. -/
theorem not_badFree_g7 {F : FTab} {x : VPos} (hx : G7Facts x) : ¬ GlueF4.BadFree F x := by
  rintro ⟨t, e, v, addr, hm, -⟩
  unfold GlueF4.headFree at hm
  rcases g7_code_of hx with h0 | ⟨k, hcode⟩
  · rw [h0] at hm; cases hm
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hblk⟩ := g7_code
  rw [hblk] at hcode
  rw [hcode] at hm
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [List.drop] at hm

/-- **`RunHypF4At (Reach6 g7P)` from `G7Facts`** at every reached position: F4's six clauses. -/
theorem runHypF4At_g7_of (hI : ∀ F x, Reach6 g7P F x → G7Facts x) :
    FnF4.RunHypF4At (Equiv.Corr.lower g7P) (Reach6 g7P) :=
  ⟨fun F x hR => not_bad_g7 (hI F x hR), fun F x _ => not_badConstWrite_g7 F x,
    fun F x hR => not_badBoundMalloc_g7 (hI F x hR), fun F x hR => not_badPutsByte_g7 (hI F x hR),
    fun F x hR => not_badIntrAccess_g7 (hI F x hR), fun F x hR => not_badFree_g7 (hI F x hR)⟩

set_option maxRecDepth 10000 in
/-- Clause 7 (`NoInboundsWild`, folded into `RunHypF6`), per position: `g7_roundtrip.ll`
has no `getelementptr`, so no `inbounds` gep off a wildcard base. Head-static. -/
theorem not_badInboundsWild_g7 {F : FTab} {x : VPos} (hx : G7Facts x) : ¬ BadInboundsWild F x := by
  rintro ⟨id, fl, t, du, e, idxs, md, c', a, vs, steps, h', -⟩
  rcases hx with h0 | ⟨k, hc, -⟩
  · rw [h0] at h'; cases h'
  · obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hblk⟩ := g7_code
    rw [hc, hblk] at h'
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [List.drop] at h'

/-- **`RunHypF6 g7P` from the per-position facts.** F4's part is `runHypF4At_g7_of`; every F6
clause is discharged by the lemmas above; `NoUnnamedAddrObs` and AddrAdmissible's initialisation arm
need no run fact. -/
theorem runHypF6_g7_of
    (hI : ∀ F x, Reach6 g7P F x → G7Facts x) :
    RunHypF6 g7P := by
  refine ⟨runHypF4At_g7_of hI, ⟨fun F _ a s0 _ _ _ hP => notBadPlaceInit_g7 F s0 a hP, fun F x hR => ?_⟩,
    fun F x hR => ?_, fun F x hR => ?_, noUnnamedAddrObs_g7, fun F x hR => ?_, fun F x hR => ?_,
    fun F x hR => not_badInboundsWild_g7 (hI F x hR)⟩
  · rcases hI F x hR with h0 | ⟨k, hc, hK, -, -, -⟩
    · exact notBadPlace_nil h0
    · exact notBadPlace_g7 hc (fun hk => let ⟨B, h1, h2, h3⟩ := hK hk; ⟨B, h1, by omega, h3⟩)
  · rcases hI F x hR with h0 | ⟨k, hc, -, hp, -, -⟩
    · exact storeInRange_nil h0
    · by_cases hk : k = 4
      · obtain ⟨A, pr, hp'⟩ := hp hk
        exact storeInRange_g7 hc (fun _ => hp')
      · exact storeInRange_g7 (A := 0) (pr := none) hc (fun h => absurd h hk)
  · rcases hI F x hR with h0 | ⟨k, hc, -, -, hs, -⟩
    · exact not_badWild_nil h0
    · by_cases hk : 4 ≤ k
      · obtain ⟨as, aid, hs', -⟩ := hs hk
        exact not_badWild_g7 hc (fun _ => hs')
      · exact not_badWild_g7 (as := 0) (aid := 0) hc (fun h => absurd h hk)
  · rcases hI F x hR with h0 | ⟨k, hc, -, -, hs, -⟩
    · exact not_badDangling_nil h0
    · by_cases hk : 4 ≤ k
      · obtain ⟨as, aid, hl, hlv, -⟩ := hs hk
        exact not_badDangling_g7 hc (fun _ => ⟨hl, hlv⟩)
      · exact not_badDangling_g7 (as := 0) (aid := 0) hc (fun h => absurd h hk)
  · rcases hI F x hR with h0 | ⟨k, hc, -, -, -, hm⟩
    · exact not_badPtrMix_nil h0
    · exact not_badPtrMix_g7 hc hm

end assemble

end Equiv.Whole.RunHypG7rtF6
