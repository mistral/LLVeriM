import Equiv.Whole.MemIntrReachedF6
import Equiv.Whole.PrefixLockDefBmap
import Equiv.Whole.RunHypF3NoMem
import Equiv.Whole.RunHypF3Ctl
import Equiv.Whole.F6Examples
/-!
# `RunHypF6` on `g7w_memcpy.ll`: head shape and head-static conjuncts

`g7w_memcpy.ll` (`fixtures/f6-g7/`, the all-premise G7 probe, `MemIntrReachedF6.g7wP`)
is one block of eleven instructions, then a `br` to two `ret` blocks:

```
%a = alloca i32, align 4                ; %s = alloca ptr, align 8
%x = ptrtoint ptr %a to i64             ; %p = inttoptr i64 %x to ptr
store ptr %p, ptr %s, align 8
call void @llvm.memcpy(ptr @gd, ptr %s, i64 8, i1 false)
%h = call ptr @malloc(i64 8)
call void @llvm.memcpy(ptr %h, ptr @gd, i64 8, i1 false)
%q = load ptr, ptr %h, align 8          ; %y = ptrtoint ptr %q to i64
%c = icmp eq i64 %y, %x                 ; br i1 %c, label %yes, label %no
```

* **Head shape** (`g7w_head_code`): every `Reach6` position's code is `drop k` of the entry block's
  eleven instructions, `k ≤ 11` (`Reach4.codeSuffix` and `Reach4.defBmap`; the `yes`/`no` blocks have no
  instruction). This is the program's access table: the form the head-static clauses read.
* **Head-static conjuncts**, read off the head shape alone, at every `Reach6` position:
  * `RunHypF3.BadInbounds` (inside `Bad`, on `withLogG`): no `getelementptr`;
  * `BadConstWrite`: `@gd` is not `constant`;
  * `BadPutsByte`: the only one-argument call is `malloc(i64 8)`, and `i64 8` is not a pointer;
  * `BadFree`: no `free`;
  * `StoreInRange`'s `BadPtrIntRange`: both `ptrtoint`s are to `i64`;
  * `NoUnnamedAddrObs`: no `unnamed_addr` global or definition.
* `runHypF6_g7w_of` gives `RunHypF6 g7wP` from the **run-dependent** conjuncts, as hypotheses: `Bad`'s
  `BadAccess`/`BadAlign`/`BadBound`, `BadBoundMalloc`, `BadIntrAccess`, `AddrAdmissible`,
  `BadStoreRange`, `NoWildAccess`, `NoDanglingObs` and `NoPtrMix`. None of them is false on the probe;
  each needs a run invariant over `Reach6`. The critical one is `AddrAdmissible`'s `malloc` arm: `16 ∣`
  Vellvm's `malloc` address needs the exact entry memory (greatest key), not a `KeysBelow` bound.

Rule 6 for the head-static theorems: each one is a positive instance on a corpus program, and its
mutation is the existing `Bad*` witness on a sibling program, where the clause does fire:
`InboundsReach.gep_reach_bad` (`BadInbounds`), `F4NoConstWrite.not_noConstWrite_D0008_align4`
(`BadConstWrite`), `PutsF4Examples.poison_entry_bad` (`BadPutsByte`), `FreeF4Examples.dfree_entry_bad`
(`BadFree`), `F6Mutations.ptrint_wrap_reach_bad` (`BadPtrIntRange`), `F6Mutations.unnamed_reach_bad`
(`BadUnnamedObs`) and `F6NoInbExamples.wild_mut_bad` (`BadInboundsWild`).

Standard axioms only.
-/

namespace Equiv.Whole.RunHypF6G7wStatic
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.MemIntrReachedF6
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The blocks of `g7wDf` -/

/-- The `yes` and `no` blocks of `g7wDf`. -/
def g7wB1 : block dtyp := (blks (df_instrs g7wDf))[1]!
def g7wB2 : block dtyp := (blks (df_instrs g7wDf))[2]!

set_option maxRecDepth 10000 in
theorem g7w_blks : blks (df_instrs g7wDf) = [g7wB0, g7wB1, g7wB2] ∧ g7wB1.blk_code = [] ∧
    g7wB2.blk_code = [] := ⟨rfl, rfl, rfl⟩

theorem g7w_blocks : ∀ b ∈ blks (df_instrs g7wDf), b.blk_code = g7wB0.blk_code ∨ b.blk_code = [] := by
  intro b hb
  rw [g7w_blks.1] at hb
  rcases List.mem_cons.1 hb with rfl | hb
  · exact .inl rfl
  rcases List.mem_cons.1 hb with rfl | hb
  · exact .inr g7w_blks.2.1
  rcases List.mem_cons.1 hb with rfl | hb
  · exact .inr g7w_blks.2.2
  · cases hb

theorem g7w_len : g7wB0.blk_code.length = 11 := by decide +kernel

theorem g7w_head {F : FTab} {x : VPos} (h : Reach6 g7wP F x) :
    ∃ k, k ≤ 11 ∧ x.top.code = g7wB0.blk_code.drop k := by
  have h4 := reach4_of_reach6 h
  obtain ⟨d, hd, hbm⟩ := (PrefixLockDefBmap.Reach4.defBmap h4).1
  obtain ⟨b, pre, hb, hbc⟩ := (PrefixLockCodeSuffix.Reach4.codeSuffix h4).1
  rw [lower_g7w, g7w_facts.1, List.mem_singleton] at hd
  subst hd
  rw [hbm] at hb
  have hmem := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb
  have hdrop : x.top.code = b.blk_code.drop pre.length := by rw [hbc]; simp
  rcases g7w_blocks b hmem with he | he
  · refine ⟨pre.length, ?_, he ▸ hdrop⟩
    have := congrArg List.length hbc
    rw [he, g7w_len, List.length_append] at this; omega
  · refine ⟨11, Nat.le_refl _, ?_⟩
    rw [hdrop, he]; simp [List.drop_eq_nil_of_le, g7w_len]

section code
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId sId c8)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE i1 memcpyS yId qId)
open Equiv.Whole.LdstReachedF6 (aId)

abbrev hId : raw_id := Name (string% "h")
abbrev cId : raw_id := Name (string% "c")
abbrev mallocE : exp dtyp := EXP_Ident (ID_Global (Name (string% "malloc")))
/-- `%h = call ptr @malloc(i64 8)`. -/
abbrev mallocI : instr_id × instr dtyp := (IId hId, INSTR_Call (ptrT, mallocE) [((i64, c8), [])] [] [])
/-- `call void @llvm.memcpy.p0.p0.i64(ptr %h, ptr @gd, i64 8, i1 false)`. -/
abbrev cp2I : instr_id × instr dtyp :=
  (IVoid 2, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name memcpyS)))
    [((ptrT, locE hId), []), ((ptrT, EXP_Ident (ID_Global gdId)), []), ((i64, c8), []),
      ((i1, EXP_Bool false), [])] [] [])

set_option maxRecDepth 10000 in
theorem g7w_code : ∃ m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11, g7wB0.blk_code =
    [((IId aId, INSTR_Alloca i32 [al4]), m1),
     ((IId sId, INSTR_Alloca ptrT [al8]), m2),
     ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), m3),
     ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), m4),
     ((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, locE sId) [al8]), m5),
     (cpI, m6), (mallocI, m7), (cp2I, m8),
     ((IId qId, INSTR_Load ptrT (ptrT, locE hId) [al8]), m9),
     ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE qId) i64)), m10),
     ((IId cId, INSTR_Op (OP_ICmp false Vellvm.Syntax.LLVMAst.icmp.Eq i64 (locE yId) (locE xId))), m11)] :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩

/-- **Head shape**: every `Reach6` head of `g7w_memcpy.ll` is a suffix `drop k` of the entry block's
eleven instructions (the `yes`/`no` blocks have no instruction). -/
theorem g7w_head_code {F : FTab} {x : VPos} (h : Reach6 g7wP F x) :
    ∃ (m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 : List (metadata dtyp)) (k : Nat), k ≤ 11 ∧ x.top.code =
    List.drop k [((IId aId, INSTR_Alloca i32 [al4]), m1),
     ((IId sId, INSTR_Alloca ptrT [al8]), m2),
     ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), m3),
     ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), m4),
     ((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, locE sId) [al8]), m5),
     (cpI, m6), (mallocI, m7), (cp2I, m8),
     ((IId qId, INSTR_Load ptrT (ptrT, locE hId) [al8]), m9),
     ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE qId) i64)), m10),
     ((IId cId, INSTR_Op (OP_ICmp false Vellvm.Syntax.LLVMAst.icmp.Eq i64 (locE yId) (locE xId))), m11)] := by
  obtain ⟨k, hk, hc⟩ := g7w_head h
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hb⟩ := g7w_code
  exact ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, k, hk, hb ▸ hc⟩

theorem isFreeExp_malloc : GlueF4.isFreeExp mallocE = false := by decide +kernel

set_option maxRecDepth 10000 in
/-- No `free` call. -/
theorem not_badFree_g7w : ∀ F x, Reach6 g7wP F x → ¬ GlueF4.BadFree F x := by
  intro F x hR
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, k, hk, hcode⟩ := g7w_head_code hR
  rintro ⟨t, e, v, addr, hm, -⟩
  unfold GlueF4.headFree at hm
  rw [hcode] at hm
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp [List.drop, isFreeExp_malloc] at hm

set_option maxRecDepth 10000 in
/-- No `getelementptr` (read on F4's machine, `withLogG`, which keeps the code). -/
theorem not_badInbounds_g7w : ∀ F x, Reach6 g7wP F x →
    ¬ BadInbounds F (GlueF4.withLogG (lower g7wP) x) := by
  intro F x hR hb
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, k, hk, hcode⟩ := g7w_head_code hR
  obtain ⟨id, fl, t, du, e, idxs, md, c', h'⟩ := Equiv.Whole.RunHypF3.badInbounds_head hb
  change x.top.code = _ at h'
  rw [hcode] at h'
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [List.drop] at h'

set_option maxRecDepth 10000 in
/-- Clause 7 (`NoInboundsWild`, part of `RunHypF6`): no `getelementptr`, so no
`inbounds` gep off a wildcard base. Head-static, like `not_badInbounds_g7w`. -/
theorem noInboundsWild_g7w : NoInboundsWild g7wP := by
  intro F x hR hb
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, k, hk, hcode⟩ := g7w_head_code hR
  obtain ⟨id, fl, t, du, e, idxs, md, c', a, vs, steps, h', -⟩ := hb
  rw [hcode] at h'
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [List.drop] at h'

set_option maxRecDepth 10000 in
/-- The two `ptrtoint`s are to `i64`, so no wide `ptrtoint`. -/
theorem not_badPtrIntRange_g7w : ∀ F x, Reach6 g7wP F x → ¬ BadPtrIntRange F x := by
  intro F x hR
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, k, hk, hcode⟩ := g7w_head_code hR
  rintro ⟨id, t, e, sz, md, c, a, hc, hsz, -⟩
  rw [hcode] at hc
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp [List.drop] at hc
  all_goals (obtain ⟨⟨⟨-, -, -, rfl⟩, -⟩, -⟩ := hc; exact absurd hsz (by decide))

/-- `i64 8` evaluates to an integer, so not to a pointer. -/
theorem not_evalTo_c8_ptr {F : FTab} {s : FusedS} {sp : Vellvm.Semantics.Interfaces.Pointer.ptr} :
    ¬ EvalTo F (some i64) c8 s (DVALUE_Base (DVALUE_Pointer sp)) := by
  intro h
  obtain ⟨dv, hdv, hi⟩ : ∃ dv, atomVal (locals s) (some i64) c8 = some dv ∧
      (∃ b, dv = DVALUE_Base (DVALUE_I 64 b)) := ⟨_, rfl, _, rfl⟩
  have h' : EvalTo F (some i64) c8 s dv := fun r _ k => VRun_atom r _ _ k _ dv hdv
  obtain ⟨b, rfl⟩ := hi
  cases Equiv.Whole.RunHypF3Reach.EvalTo.det h h'

set_option maxRecDepth 10000 in
/-- The only one-argument call is `malloc(i64 8)`, whose argument is not a pointer: no `puts`. -/
theorem not_badPutsByte_g7w : ∀ F x, Reach6 g7wP F x → ¬ GlueF4.BadPutsByte F x := by
  intro F x hR
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, k, hk, hcode⟩ := g7w_head_code hR
  rintro ⟨iid, dt, f, t, e, pa, anns, obs, md, c, fv, sp, j, d, hc, -, -, he, -⟩
  rw [hcode] at hc
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [List.drop] at hc
  obtain ⟨⟨⟨-, -, ⟨⟨rfl, rfl⟩, -⟩, -⟩, -⟩, -⟩ := hc
  exact not_evalTo_c8_ptr he

/-- `@gd` is not `constant`. -/
theorem g7w_globals_nonconst : ∀ g ∈ g7wV.m_globals, g.g_constant = false := by
  have : g7wV.m_globals.all (fun g => !g.g_constant) = true := by decide +kernel
  intro g hg
  simpa using List.all_eq_true.1 this g hg

/-- No `constant` global, so no store into one. -/
theorem not_badConstWrite_g7w : ∀ F x, Reach6 g7wP F x →
    ¬ GlueF4.BadConstWrite (lower g7wP) F x := by
  rintro F x - ⟨t, du, e, v, gv, addr, gaddr, aid, g, -, -, -, hg, hc, -⟩
  rw [lower_g7w] at hg
  rw [g7w_globals_nonconst g hg] at hc
  cases hc

set_option maxRecDepth 100000 in
theorem noUnnamedAddrObs_g7w : NoUnnamedAddrObs g7wP :=
  F6Examples.noUnnamedAddrObs_of_none _ (by rw [lower_g7w]; decide +kernel)
    (by rw [lower_g7w]; decide +kernel)

/-- **`RunHypF6 g7wP` from its open conjuncts.** The head-static conjuncts are proved here
(`not_badInbounds_g7w`, `not_badConstWrite_g7w`, `not_badPutsByte_g7w`, `not_badFree_g7w`,
`not_badPtrIntRange_g7w`, `noUnnamedAddrObs_g7w`); the hypotheses are the run-dependent ones. -/
theorem runHypF6_g7w_of
    (hB : ∀ F x, Reach6 g7wP F x → ¬ BadAccess F (GlueF4.withLogG (lower g7wP) x) ∧
      ¬ BadAlign F (GlueF4.withLogG (lower g7wP) x) ∧ ¬ BadBound F (GlueF4.withLogG (lower g7wP) x))
    (hM : ∀ F x, Reach6 g7wP F x → ¬ GlueF4.BadBoundMalloc F x)
    (hI : ∀ F x, Reach6 g7wP F x → ¬ GlueF4.BadIntrAccess (lower g7wP) F x)
    (hA : AddrAdmissible g7wP)
    (hS : ∀ F x, Reach6 g7wP F x → ¬ BadStoreRange F x)
    (hW : NoWildAccess g7wP) (hD : NoDanglingObs g7wP) (hP : NoPtrMix g7wP) :
    RunHypF6 g7wP := by
  refine ⟨⟨?_, not_badConstWrite_g7w, hM, not_badPutsByte_g7w, hI, not_badFree_g7w⟩, hA,
    fun F x hR => ⟨hS F x hR, not_badPtrIntRange_g7w F x hR⟩, hW, noUnnamedAddrObs_g7w, hD, hP,
    noInboundsWild_g7w⟩
  intro F x hR hb
  obtain ⟨h1, h2, h3⟩ := hB F x hR
  rcases hb with hb | hb | hb | hb
  · exact h1 hb
  · exact not_badInbounds_g7w F x hR hb
  · exact h2 hb
  · exact h3 hb
end code
end Equiv.Whole.RunHypF6G7wStatic
