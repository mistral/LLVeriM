import Equiv.Whole.RunHypG8retF6
import Equiv.Whole.RunHypTplF6
import Equiv.Whole.RetValOk6VReached
import Equiv.Whole.ReachTwoFrameF6
import Equiv.Whole.F6TypingProof
import Equiv.Whole.ExamplesRunF5Call
import Equiv.Whole.WildPairsF6JumpReached

/-!
# `RunHypF6` for `g8_phi.ll`

`g8_phi.ll`
(`fixtures/f6-badwild-footprint/`) is a single-function G8 probe:

```
entry: %a = alloca i32, align 4   %x = ptrtoint ptr %a to i64   %p = inttoptr i64 %x to ptr
       br label %next
next:  %q = phi ptr [ %p, %entry ]   %y = ptrtoint ptr %q to i64   %c = icmp eq i64 %y, %x
       br i1 %c, label %yes, label %no
yes:   ret i32 7          no: ret i32 9
```

**Result.** `runHypF6_g8phi : RunHypF6 g8_phiP`, with no premise. Standard axioms only.

**Route.** Not the template table: the proof follows `RunHypG8phi2F6`, with the
callee-frame predicate `False`, since `@main` makes no call.
- `gp_frame`: through `ReachTwoFrameF6.twoFrame_reach`, every reached position is an `@main`
  position with no caller.
- `gp_heads`: so the head is one of six instructions (the φ runs inside the jump to `next`). Each
  syntactic clause follows per head: no access, no `store`, no `load`, no `getelementptr`, no call.
- `G8phiState`: the only state fact is the keys bound at `entry`'s `alloca`. It holds at `@main`'s
  entry (`keysBelow_of_vpre`, `keysBelow_va`), and no step lands on `entry`'s code again
  (`not_step_into_entry`: code lengths, and `main_succs` for the jumps).

`lowBound_gp` bounds `@main`'s entry keys. The template layout is not needed.

The program's facts (`g8_phiP`/`g8_phiV`/`g8_phiM`, `inF6_g8_phi`, `lower_g8_phi`, `modF4_g8p`, `gpDf`,
`gpB0`, `gpBn`, `phiQ`, `gp_facts`) are imported from `WildPairsF6JumpReached`,
whose copy of `g8_phi.ll` is byte-identical to the probe above.
-/

namespace Equiv.Whole.RunHypG8phiF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Numeric
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.RunHypTplF6
open Equiv.Whole.F6Mutations (pId qId)
open Equiv.Whole.F6PtrMixRun (locE yId)
open Equiv.Whole.ReachTwoFrameF6 (cId)
open Equiv.Sim.TermF5 (phiVals5)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP
set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Equiv.Whole.WildPairsF6JumpReached (g8_phiP g8_phiV g8_phiM inF6_g8_phi lower_g8_phi modF4_g8p
  entryId nextId gpDf gpB0 gpBn phiQ gp_facts)
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 alloca_step alloca_al)
open Equiv.Whole.RetValOk6VReached (aId i64T)

def gpBy : block dtyp := (blks (df_instrs gpDf))[2]!
def gpBo : block dtyp := (blks (df_instrs gpDf))[3]!

set_option maxRecDepth 10000 in
/-- `@main`'s four blocks; `next`'s code and terminator; `yes` and `no` are empty `ret` blocks. -/
theorem gp_blks : blks (df_instrs gpDf) = [gpB0, gpBn, gpBy, gpBo] ∧ gpBy.blk_code = [] ∧
    gpBo.blk_code = [] ∧
    (∃ mY mC, gpBn.blk_code =
      [((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE qId) i64T)), mY),
       ((IId cId, INSTR_Op (OP_ICmp false .Eq i64T (locE yId) (locE xId))), mC)]) ∧
    (∃ iid md dt b1 b2, gpBn.blk_term = ((iid, TERM_Br (dt, locE cId) b1 b2), md) ∧
      RM.find b1 (ocfg_map (blks (df_instrs gpDf))) = some gpBy ∧
      RM.find b2 (ocfg_map (blks (df_instrs gpDf))) = some gpBo) ∧
    (∃ iid t e md, gpBy.blk_term = ((iid, TERM_Ret (t, e)), md)) ∧
    (∃ iid t e md, gpBo.blk_term = ((iid, TERM_Ret (t, e)), md)) :=
  ⟨rfl, rfl, rfl, ⟨_, _, rfl⟩, ⟨_, _, _, _, _, rfl, rfl, rfl⟩, ⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩⟩

set_option maxRecDepth 10000 in
/-- No instruction of `g8_phi.ll` is a call. -/
theorem gp_noCall : ∀ b ∈ [gpB0, gpBn, gpBy, gpBo], ∀ i ∈ b.blk_code, isCall i = false := by
  intro b hb i hi
  obtain ⟨-, -, -, -, -, -, -, ⟨mdA, mdX, mdP, h0⟩, -⟩ := gp_facts
  obtain ⟨-, hy, ho, ⟨mY, mC, hn⟩, -⟩ := gp_blks
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · rw [h0] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · rw [hn] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · rw [hy] at hi; cases hi
  · rw [ho] at hi; cases hi

/-- `g8_phiP`'s `lowBound` is small. -/
theorem lowBound_gp : Equiv.Ops.MemInvInitF4.lowBound (lower g8_phiP) < 100 := by
  rw [lower_g8_phi]; decide +kernel


/-! ## Every reached position runs `@main`'s code

`g8_phi.ll` has one definition and no call, so `ReachTwoFrameF6.twoFrame_reach` applies with the
callee-frame predicate `False`: every reached position is `@main` alone. -/

open Equiv.Whole.ReachTwoFrameF6 (TwoFrameHyp TwoFrameInv InDef twoFrame_reach inDef_mem inDef_drop)

set_option maxRecDepth 10000 in
/-- `@main`'s code is call-free, so `twoFrame_reach`'s call case is vacuous. -/
theorem gp_hyp : TwoFrameHyp (lower g8_phiP) (InDef gpDf) (fun _ => False) where
  mDrop _ _ _ h hc := h.drop hc
  mJump _ _ _ h _ hb := h.jump hb
  gDrop _ _ _ h _ := h
  gJump _ _ _ h _ _ := h
  call fr id dt dfg args anns obs md c b0 va hM hc _ _ := by
    obtain ⟨b, hb, hi⟩ := inDef_mem hM hc
    rw [gp_blks.1] at hb
    have h := gp_noCall b hb _ hi
    simp [isCall] at h
  gNoCall _ _ _ h _ _ _ _ := h

theorem gp_entry (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hdf : df ∈ (lower g8_phiP).m_definitions) (_hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hb : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) :
    InDef gpDf (entryFrm df b0 va) := by
  rw [lower_g8_phi, gp_facts.1] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst hdf
  exact ReachTwoFrameF6.InDef.entry hb va

/-- **Every reached position of g8_phi is an `@main` position with no caller.** -/
theorem gp_frame {F : FTab} {x : VPos} (h : Reach6 g8_phiP F x) : x.callers = [] ∧ InDef gpDf x.top := by
  rcases twoFrame_reach gp_hyp gp_entry h with h | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
  · exact h
  · exact hG.elim

/-- **The code shape at g8_phi**: empty, or a suffix of `entry`'s or `next`'s code. -/
def G8phiShape (x : VPos) : Prop :=
  x.top.code = [] ∨ (∃ k, x.top.code = gpB0.blk_code.drop k) ∨ ∃ k, x.top.code = gpBn.blk_code.drop k

theorem main_shape {fr : VFrm} (hM : InDef gpDf fr) :
    fr.code = [] ∨ (∃ k, fr.code = gpB0.blk_code.drop k) ∨ ∃ k, fr.code = gpBn.blk_code.drop k := by
  obtain ⟨hbl, hy, ho, -⟩ := gp_blks
  obtain ⟨b, hb, k, hk⟩ := inDef_drop hM
  rw [hbl] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact .inr (.inl ⟨k, hk⟩)
  · exact .inr (.inr ⟨k, hk⟩)
  · exact .inl (by rw [hk, hy, List.drop_nil])
  · exact .inl (by rw [hk, ho, List.drop_nil])

theorem gp_shape {F : FTab} {x : VPos} (h : Reach6 g8_phiP F x) : G8phiShape x :=
  main_shape (gp_frame h).2

/-! ## The head instructions and the syntactic clauses -/

section clauses
open Equiv.Whole.RunHypF3Ctl (not_badInbounds_of_head not_badBound_of_head not_badAlign_of_none
  not_badAccess_of_none headAccess_none_of_alloca)

set_option maxRecDepth 10000 in
/-- **The six head shapes of a `G8phiShape` position**: empty code; `entry`'s `alloca` (the whole
`entry` code), `%x = ptrtoint`, `%p = inttoptr`; `next`'s `%y = ptrtoint` of the φ's `%q`,
`%c = icmp eq`. The φ is not an instruction: it runs inside the jump to `next`. -/
theorem gp_heads {x : VPos} (h : G8phiShape x) :
    x.top.code = [] ∨
    (∃ m c, x.top.code = ((IId aId, INSTR_Alloca i32 [al4]), m) :: c ∧ x.top.code = gpB0.blk_code) ∨
    (∃ m c, x.top.code =
      ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (EXP_Ident (ID_Local aId)) i64T)), m) :: c) ∨
    (∃ m c, x.top.code =
      ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64T (EXP_Ident (ID_Local xId)) ptrT)), m) :: c) ∨
    (∃ m c, x.top.code =
      ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE qId) i64T)), m) :: c) ∨
    (∃ m c, x.top.code = ((IId cId, INSTR_Op (OP_ICmp false .Eq i64T (locE yId) (locE xId))), m) :: c) := by
  obtain ⟨-, -, -, -, -, -, -, ⟨mdA, mdX, mdP, h0⟩, -⟩ := gp_facts
  obtain ⟨-, -, -, ⟨mY, mC, hn⟩, -⟩ := gp_blks
  rcases h with h0' | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact .inl h0'
  · have hk' := hk
    rw [h0] at hk
    rcases k with _ | _ | _ | k <;> simp only [List.drop] at hk
    · exact .inr (.inl ⟨_, _, hk, by simpa using hk'⟩)
    · exact .inr (.inr (.inl ⟨_, _, hk⟩))
    · exact .inr (.inr (.inr (.inl ⟨_, _, hk⟩)))
    · exact .inl (by rw [hk]; simp)
  · rw [hn] at hk
    rcases k with _ | _ | k <;> simp only [List.drop] at hk
    · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, hk⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨_, _, hk⟩))))
    · exact .inl (by rw [hk]; simp)

theorem accessOps_gp {x : VPos} (h : G8phiShape x) : headAccessOps x = [] := by
  rcases gp_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
    (unfold headAccessOps headAccess GlueF4.headMemIntr; rw [h]; rfl)

/-- **NoWildAccess, per position**: nothing is accessed. -/
theorem not_badWild_gp {F : FTab} {x : VPos} (h : G8phiShape x) : ¬ BadWild F x := by
  rintro ⟨o, a, ho, -⟩
  rw [accessOps_gp h] at ho
  exact List.not_mem_nil ho

/-- **NoDanglingObs, per position**: nothing is accessed. -/
theorem not_badDangling_gp {F : FTab} {x : VPos} (h : G8phiShape x) : ¬ BadDangling F x := by
  rintro ⟨o, v, c, aid, ho, -⟩
  rw [accessOps_gp h] at ho
  exact List.not_mem_nil ho

set_option maxRecDepth 10000 in
/-- **StoreInRange, per position**: no `store`, and both `ptrtoint`s are to `i64`. -/
theorem storeInRange_gp {F : FTab} {x : VPos} (h : G8phiShape x) :
    ¬ BadStoreRange F x ∧ ¬ BadPtrIntRange F x := by
  constructor
  · rintro ⟨id, t, ev, pa, anns, md, c', v, a, hc, -⟩
    rcases gp_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
      (rw [h] at hc; simp at hc)
  · rintro ⟨id, t, e, sz, md, c', a, hc, hsz, -⟩
    rcases gp_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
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
theorem not_badPtrMix_gp {F : FTab} {x : VPos} (h : G8phiShape x) : ¬ BadPtrMix F x := by
  apply F6Examples.not_badPtrMix_of_onePtrBytes
  rintro bs ⟨id, t, du, e, anns, md, cc, b, o, hc, -⟩
  rcases gp_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
    (rw [h] at hc; simp at hc)

set_option maxRecDepth 10000 in
/-- **NoInboundsWild (clause 7), per position**: no `getelementptr`. -/
theorem not_badInboundsWild_gp {F : FTab} {x : VPos} (h : G8phiShape x) : ¬ BadInboundsWild F x := by
  rintro ⟨id, fl, t, du, e, idxs, md, c', a, vs, steps, hc, -⟩
  rcases gp_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
    (rw [h] at hc; simp at hc)

set_option maxRecDepth 10000 in
/-- **AddrAdmissible's `alloca` arm, per position**: at `entry`'s `alloca`, keys below `B` with
`1 ≤ B < 2^40` give LLVM2Lean's acceptance of Vellvm's next address; there is no `malloc`. -/
theorem notBadPlace_gp {F : FTab} {x : VPos} (h : G8phiShape x)
    (hK : x.top.code = gpB0.blk_code →
      ∃ B, 1 ≤ B ∧ B < 2 ^ 40 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) :
    ¬ BadPlace F x := by
  rintro (⟨id, t, anns, md, c', n, tl, al, hc, hn, htl, hal, hbad⟩ | ⟨t, e, v, vb, hm, -⟩)
  · rcases gp_heads h with h | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩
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
  · rcases gp_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
      (unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm)

set_option maxRecDepth 100000 in
/-- **NoUnnamedAddrObs for `g8_phi.ll`**: no `unnamed_addr` global or definition. -/
theorem noUnnamedAddrObs_gp : NoUnnamedAddrObs g8_phiP :=
  F6Examples.noUnnamedAddrObs_of_none _ (by rw [lower_g8_phi]; decide +kernel)
    (by rw [lower_g8_phi]; decide +kernel)

set_option maxRecDepth 100000 in
/-- **AddrAdmissible's initialisation arm on `g8_phi.ll`** (no run invariant needed): no global,
and `@main`'s address is below `lowBound`. As `RunHypG8phi2F6.notBadPlaceInit_phi`. -/
theorem notBadPlaceInit_gp (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower g8_phiP) F s0 a) : ¬ BadPlaceInit (lower g8_phiP) s0 := by
  obtain ⟨hdf, hgl, -, -, -, -, hnM, -⟩ := gp_facts
  have hba : mcfg_block_addresses (lower g8_phiP) = [] := by rw [lower_g8_phi]; decide +kernel
  have hni : ∀ d ∈ (lower g8_phiP).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false := by
    rw [lower_g8_phi]; decide +kernel
  have hdecl : (lower g8_phiP).m_declarations = [] := by rw [lower_g8_phi]; decide +kernel
  have hglob : (lower g8_phiP).m_globals = [] := by rw [lower_g8_phi, hgl]
  have hdefs : (lower g8_phiP).m_definitions = [gpDf] := by rw [lower_g8_phi, hdf]
  have hE :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [g8_phiP] []) (lower g8_phiP)
      gpDf rfl hba modF4_g8p.nodup hni (by rw [hglob]; decide) (by rw [hglob]; decide)
      Equiv.Ops.GInitF4.iniOf (Equiv.Ops.GInitF4.ginit_iniOf modF4_g8p.globals modF4_g8p.ok)
      (by rw [hdefs]; simp) hnM
  obtain ⟨F1, fv1, s1, -, -, -, -, -, hV, -, -, -, -, -, -, hA, -⟩ := hE
  obtain rfl := GlueF4.vpre_det hV hP.1
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre modF4_g8p hba hV
  have hlb := lowBound_gp
  rintro (⟨pre, g, post, -, -, -, -, hg, -⟩ | ⟨f, fv, c, aid, hf, hl, hp, hbad⟩)
  · rw [hglob] at hg; simp at hg
  · rw [hdecl] at hf
    simp only [List.map_nil, List.not_mem_nil, or_false, List.mem_map] at hf
    obtain ⟨d, hd, rfl⟩ := hf
    have hm : (dc_name (df_prototype d), DTYPE_Base DTYPE_Pointer) ∈
        Equiv.Ops.MainEntryF4.declTab ((lower g8_phiP).m_declarations ++
          (lower g8_phiP).m_definitions.map df_prototype) ++
        Equiv.Ops.MainEntryF4.globTab (lower g8_phiP).m_globals := by
      have hi := hni d hd
      rw [hdecl, hglob]
      simp only [Equiv.Ops.MainEntryF4.declTab, Equiv.Ops.MainEntryF4.globTab, List.nil_append,
        List.map_nil, List.append_nil]
      exact List.mem_map.2 ⟨df_prototype d, List.mem_filter.2 ⟨List.mem_map_of_mem hd, by simp [hi]⟩, rfl⟩
    obtain ⟨c', aid', hl', hpos, -, -, how⟩ := hA.2.2.1 _ hm
    rw [hl'] at hl
    cases hl
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨mb, hmb⟩ := how 0 (by
      show 0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base DTYPE_Pointer)).toNat
      decide +kernel)
    have hlt := (hK _ _ hmb).2
    simp only [Z.toInt_ofInt] at hlt
    have htop : LLVM2Lean.IR.Mem.layout.top = 2 ^ 47 := by decide
    rcases hbad with h | h
    · unfold argvLow at h; omega
    · exact h ⟨by omega, Nat.mod_one _, by rw [htop]; omega⟩

/-- **The state fact at a position of g8_phi**: at `entry`'s `alloca` (code `gpB0.blk_code`),
Vellvm's keys are below some `B` with `1 ≤ B ≤ 2^20`. -/
def G8phiState (x : VPos) : Prop :=
  x.top.code = gpB0.blk_code →
    ∃ B, 1 ≤ B ∧ B ≤ 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B

set_option maxRecDepth 10000 in
/-- **F4's clause 1 (`RunHypF3.Bad` over `withLogG`), per position**: no access and no
`getelementptr`; the `alloca` of 4 bytes is within the budget. -/
theorem not_bad_gp {F : FTab} {x : VPos} (hS : G8phiShape x) (hK : G8phiState x) :
    ¬ Bad F (GlueF4.withLogG (lower g8_phiP) x) := by
  have hy : (GlueF4.withLogG (lower g8_phiP) x).top = x.top := rfl
  have hys : (GlueF4.withLogG (lower g8_phiP) x).st = x.st := rfl
  generalize GlueF4.withLogG (lower g8_phiP) x = y at hy hys ⊢
  have hyc : y.top.code = x.top.code := by rw [hy]
  have hop : ∀ {i : VInstrT} {c : code dtyp}, y.top.code = i :: c → headAccess y = none →
      (∀ id fl t du e idxs, i.1 ≠ (IId id, INSTR_Op (OP_GetElementPtr fl t (du, e) idxs))) →
      (∀ id t anns, i.1 ≠ (IId id, INSTR_Alloca t anns)) → ¬ Bad F y :=
    fun hc hA hg hal => F6RunHypInstF4.not_bad_of (not_badAccess_of_none hA)
      (not_badInbounds_of_head hc hg) (not_badAlign_of_none hA) (not_badBound_of_head hc hal)
  rcases gp_heads hS with h | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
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
    exact hno (RunHypG8retF6.allocOk_g8 hB1 hB2 hKB 4 4 (.inl rfl) (by decide))
  all_goals
    exact hop h (by unfold headAccess; rw [h]) (by intro _ _ _ _ _ _ h; cases h)
      (by intro _ _ _ h; cases h)

/-- **F4's clause 2 (`BadConstWrite`)**: no global. -/
theorem not_badConstWrite_gp (F : FTab) (x : VPos) : ¬ GlueF4.BadConstWrite (lower g8_phiP) F x := by
  rintro ⟨t, du, e, v, gv, addr, gaddr, aid, g, -, -, -, hg, -⟩
  rw [lower_g8_phi, gp_facts.2.1] at hg
  simp at hg

set_option maxRecDepth 10000 in
/-- **F4's clause 3 (`BadBoundMalloc`)**: no call. -/
theorem not_badBoundMalloc_gp {F : FTab} {x : VPos} (hS : G8phiShape x) : ¬ GlueF4.BadBoundMalloc F x := by
  rintro ⟨t, e, v, vb, hm, -⟩
  rcases gp_heads hS with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
    (unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm)

set_option maxRecDepth 100000 in
/-- **F4's clause 4 (`BadPutsByte`)**: there is no call (`putsDefined_of_defCalls`, vacuously). -/
theorem putsDefined_gp : GlueF4.PutsDefined g8_phiP :=
  ExamplesRunF5Call.putsDefined_of_defCalls (by rw [lower_g8_phi]; decide +kernel)

set_option maxRecDepth 10000 in
/-- **F4's clause 5 (`BadIntrAccess`)**: no call, so no memory intrinsic. -/
theorem not_badIntrAccess_gp {F : FTab} {x : VPos} (hS : G8phiShape x) :
    ¬ GlueF4.BadIntrAccess (lower g8_phiP) F x := by
  rintro ⟨i, args, a, w, tl, el, lv, lb, v, addr, aid, hm, -⟩
  rcases gp_heads hS with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
    (unfold GlueF4.headMemIntr at hm; rw [h] at hm; cases hm)

set_option maxRecDepth 10000 in
/-- **F4's clause 6 (`BadFree`)**: no call, so no `free`. -/
theorem not_badFree_gp {F : FTab} {x : VPos} (hS : G8phiShape x) : ¬ GlueF4.BadFree F x := by
  rintro ⟨t, e, v, addr, hm, -⟩
  rcases gp_heads hS with h | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ <;>
    (unfold GlueF4.headFree at hm; rw [h] at hm; cases hm)

/-- **`RunHypF4At (Reach6 g8_phiP)` from `G8phiState`**: F4's six clauses. -/
theorem runHypF4At_gp_of (hI : ∀ F x, Reach6 g8_phiP F x → G8phiState x) :
    FnF4.RunHypF4At (Equiv.Corr.lower g8_phiP) (Reach6 g8_phiP) :=
  ⟨fun F x hR => not_bad_gp (gp_shape hR) (hI F x hR), fun F x _ => not_badConstWrite_gp F x,
    fun _ _ hR => not_badBoundMalloc_gp (gp_shape hR),
    fun F x hR => putsDefined_gp F x (F6.reach4_of_reach6 hR),
    fun _ _ hR => not_badIntrAccess_gp (gp_shape hR), fun _ _ hR => not_badFree_gp (gp_shape hR)⟩

/-- **`RunHypF6 g8_phiP` from the state fact**: all eight conjuncts. -/
theorem runHypF6_g8phi_of_state (hI : ∀ F x, Reach6 g8_phiP F x → G8phiState x) : RunHypF6 g8_phiP :=
  ⟨runHypF4At_gp_of hI,
    ⟨fun F _ a s0 _ _ _ hP => notBadPlaceInit_gp F s0 a hP,
      fun F x hR => notBadPlace_gp (gp_shape hR)
        (fun hk => let ⟨B, h1, h2, h3⟩ := hI F x hR hk; ⟨B, h1, by omega, h3⟩)⟩,
    fun _ _ hR => storeInRange_gp (gp_shape hR),
    fun _ _ hR => not_badWild_gp (gp_shape hR),
    noUnnamedAddrObs_gp,
    fun _ _ hR => not_badDangling_gp (gp_shape hR),
    fun _ _ hR => not_badPtrMix_gp (gp_shape hR),
    fun _ _ hR => not_badInboundsWild_gp (gp_shape hR)⟩

end clauses

/-! ## `G8phiState` at every reached position -/

section state

set_option maxRecDepth 10000 in
theorem entry_len : gpB0.blk_code.length = 3 := by
  obtain ⟨-, -, -, -, -, -, -, ⟨mdA, mdX, mdP, h0⟩, -⟩ := gp_facts
  rw [h0]; rfl

set_option maxRecDepth 10000 in
/-- Every `@main` frame's code has length at most 3 (`entry` has 3 instructions, `next` 2). -/
theorem main_len_le {fr : VFrm} (hM : InDef gpDf fr) : fr.code.length ≤ 3 := by
  obtain ⟨-, -, -, -, -, -, -, ⟨mdA, mdX, mdP, h0⟩, -⟩ := gp_facts
  obtain ⟨-, -, -, ⟨mY, mC, hn⟩, -⟩ := gp_blks
  rcases main_shape hM with h | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [h]
  · simp
  · rw [List.length_drop, h0]; simp
  · rw [List.length_drop, hn]; simp; omega

set_option maxRecDepth 100000 in
/-- **No jump of `@main` targets `entry`**, and every terminator of `@main` is well-typed for
`F6Typing.jump_succ`. -/
theorem main_succs : ∀ b ∈ blks (df_instrs gpDf),
    Equiv.Corr.termOkD5 [] b.blk_term.1.2 = true ∧
      gpB0.blk_id ∉ Equiv.Corr.termSuccs b.blk_term.1.2 := by
  unfold gpB0 gpDf g8_phiV; decide +kernel

set_option maxRecDepth 10000 in
/-- **No step of g8_phi lands on `entry`'s code.** An instruction or library step shortens a code
of length at most 3; there is no call and no caller to return to; a jump never targets `entry`
(`main_succs`), and `next`, `yes` and `no` have other code. As
`RunHypG8phi2F6.not_step_into_entry`. -/
theorem not_step_into_entry {F : FTab} {x y : VPos} (hx : Reach6 g8_phiP F x)
    (h : VStep6 (lower g8_phiP) F x y) (hy : y.top.code = gpB0.blk_code) : False := by
  have hRy : Reach6 g8_phiP F y := Equiv.Whole.F6Mutations.Reach6.steps hx (.step h (.refl _))
  have hlen := main_len_le (gp_frame hx).2
  have hyl : y.top.code.length = 3 := by rw [hy, entry_len]
  obtain ⟨-, -, -, -, -, -, -, ⟨mdA, mdX, mdP, h0⟩, -⟩ := gp_facts
  obtain ⟨hbl, hyc, hoc, ⟨mY, mC, hn⟩, -⟩ := gp_blks
  obtain ⟨hs, -⟩ := h
  rcases hs with ⟨hv, -, -⟩ | ⟨hl, -⟩
  · cases hv with
    | instr fr i c cs s s' log log' hc _ _ _ =>
      have : (i :: c).length ≤ 3 := hc ▸ hlen
      have hcl : c.length = 3 := hyl
      simp at this; omega
    | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hi =>
      have hcs := (gp_frame hRy).1
      cases hcs
    | jump fr cs s s' s'' log tgt b hc ht hb _ =>
      have hcode : b.blk_code = gpB0.blk_code := hy
      obtain ⟨hmap, b', hb', -, hterm⟩ := (gp_frame hx).2
      change RM.find tgt fr.bmap = some b at hb
      rw [hmap] at hb
      have hbm := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb
      rw [Equiv.Whole.CallGlue.findBlock_ocfg_map] at hb
      have hid := (F6Typing.findBlock_spec hb).2
      obtain ⟨hok, hnot⟩ := main_succs b' hb'
      have hsucc := F6Typing.jump_succ (gl := []) (by have e : fr.term = b'.blk_term := hterm; rw [e]; exact hok) ht
      have e : fr.term = b'.blk_term := hterm
      rw [e] at hsucc
      rw [hbl] at hbm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm
      rcases hbm with rfl | rfl | rfl | rfl
      · exact hnot (hid ▸ hsucc)
      · rw [hn, h0] at hcode; simp at hcode
      · rw [hyc, h0] at hcode; simp at hcode
      · rw [hoc, h0] at hcode; simp at hcode
    | ret fr c cs s s2 s3 log v fm _ _ _ _ =>
      have hcs := (gp_frame hx).1
      cases hcs
  · cases hl with
    | intr fr i c cs s s' log log' n hc _ _ _ =>
      have : (i :: c).length ≤ 3 := hc ▸ hlen
      have hcl : c.length = 3 := hyl
      simp at this; omega
    | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc _ _ _ _ =>
      have : (i :: c).length ≤ 3 := hc ▸ hlen
      have hcl : c.length = 3 := hyl
      simp at this; omega

theorem state_steps {F : FTab} {x y : VPos} (hx : Reach6 g8_phiP F x) (hI : G8phiState x)
    (h : VSteps6 (lower g8_phiP) F x y) : G8phiState y := by
  induction h with
  | refl => exact hI
  | step h1 _ ih =>
    exact ih (Equiv.Whole.F6Mutations.Reach6.steps hx (.step h1 (.refl _)))
      (fun hy => (not_step_into_entry hx h1 hy).elim)

set_option maxRecDepth 100000 in
/-- **Every reached position of g8_phi satisfies `G8phiState`.** At `@main`'s entry, Vellvm's
keys are below `lowBound + 13 < 2^20` (`keysBelow_of_vpre`, then the varargs block,
`keysBelow_va`); after it, no step lands on `entry`'s code again (`not_step_into_entry`). -/
theorem reach_g8phiState {F : FTab} {x : VPos} (h : Reach6 g8_phiP F x) : G8phiState x := by
  obtain ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := h
  have hR0 : Reach6 g8_phiP F x0 := ⟨fv, a, s0, x0, ht, he, .refl _, h1, h2, h3, h4⟩
  refine state_steps hR0 ?_ hs
  obtain ⟨hdf, -, -, hfM, -, hargs, -⟩ := gp_facts
  obtain ⟨hV, -, -, ha⟩ := h4
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, hn, -, hb, hcomb, hA, hS, rfl⟩ := he
  rw [lower_g8_phi, hdf] at hdm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
  subst hdm
  rw [hfM] at hb; cases hb
  subst ha
  have e : combine_lists_varargs (df_args gpDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [e] at hcomb; cases hcomb
  have hba : mcfg_block_addresses (lower g8_phiP) = [] := by rw [lower_g8_phi]; decide +kernel
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre modF4_g8p hba hV
  have hlb := lowBound_gp
  have hK' := Equiv.Whole.F6Mutations.keysBelow_va
    (by unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _ hK hA hS
  exact fun _ => ⟨_, by omega, by omega, hK'⟩

/-- **`RunHypF6` for `g8_phi.ll`**, with no premise. -/
theorem runHypF6_g8phi : RunHypF6 g8_phiP :=
  runHypF6_g8phi_of_state fun _ _ h => reach_g8phiState h

end state

end Equiv.Whole.RunHypG8phiF6
