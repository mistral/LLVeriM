import Equiv.Whole.F6TypingLocalsFitProof
import Equiv.Whole.F6TypingLocalsFitCex

/-!
# The entry, jump and library pieces of `localsFit_of_pieces`

* `jumpStepFits : JumpStepFits`: the target of a jump is reachable (`reachIds_jump`), and each `φ`
  value fits its type: `PhiRunLeaf` gives its entry from the current block, which `phiEdgesOk`
  types, and `atom_fits` fits.
* `libStepFits : LibStepFits`: a library step's head is a `call` (`libCall_head`: `libIntr?` or
  `libIO?`); `LibResultLeaf` writes a value fitting the call's type, which is its local's type
  (`envTy_code`, under `Corr`'s `defsNodup`).
* `entryFits : EntryFits`: `@main`'s entry frame at `ArgsPin`'s arguments (`mainSigL`: no
  parameter, or `i32`, `ptr`).
-/

namespace Equiv.Whole.F6Typing

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Equiv.Sim.VInstr
open Equiv.Corr (CorrP)
open Equiv.Whole.RunHypF3 (FTab VInstrT VPos VFrm VCaller VStep EvalTo isCall)
open Equiv.Whole.F6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `assoc` finds an entry of its key. -/
theorem assoc_eq_mem {B : Type} (a : block_id) :
    ∀ (l : List (block_id × B)) (e : B), Vellvm.Utils.Assoc.assoc a l = some e → (a, e) ∈ l
  | [], _, h => by cases h
  | (a', e') :: l, e, h => by
    unfold Vellvm.Utils.Assoc.assoc at h
    split at h
    · rename_i hr
      cases h
      have : a = a' := by
        simp only [RelDec.rel_dec] at hr
        split at hr
        · assumption
        · cases hr
      subst this; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (assoc_eq_mem a l e h)

/-- **`JumpStepFits`.** -/
theorem jumpStepFits : JumpStepFits := by
  intro hPhi p m F x d tgt b s' s'' hc hp hty hR hT hcode hrun hb hphi
  have h4 := reach4_of_reach6 hR
  have hD : Equiv.Corr.f5frD? false (Equiv.Corr.lower p) = true :=
    Equiv.Corr.lower_F5 p (hp.elim Equiv.Fragment.InF4.inF5 id)
  obtain ⟨vs, hl, hvs⟩ := hPhi p m F x tgt b s' s'' hc hp hty hR ⟨d, hT⟩ hcode hrun hb hphi
  obtain ⟨hd, hbm, hlive, hcur, hE⟩ := hT
  obtain ⟨b', hb'f, hterm⟩ := (Equiv.Whole.UBFreeF4VecPadOnly.Reach4.defTerm h4).1.2
  rw [hbm, Equiv.Whole.CallGlue.findBlock_ocfg_map] at hb'f hb
  have hb'm := findBlock_spec hb'f
  have hok := termOkD5_of_f5frD hD hd hb'm.1
  rw [hterm] at hrun
  refine ⟨reachIds_jump hcur hb'f hok hrun, ?_⟩
  have hN := Equiv.Whole.F6TypingLocalsFitCex.corr_defsNodup hc.1 d hd
  have hsucc := jump_succ hok hrun
  have hsb : b' ∈ reachB (df_instrs d) := mem_reachB hcur hb'f
  have hbm' := (findBlock_spec hb).1
  have hdt : defTyOk (Equiv.Corr.lower p) d = true := by
    simp only [TyOkD, Bool.and_eq_true, List.all_eq_true] at hty
    simpa [hlive] using hty.1 d hd
  simp only [defTyOk, Bool.and_eq_true] at hdt
  have hpe := hdt.2
  simp only [phiEdgesOk, List.all_eq_true] at hpe
  have hpe' := hpe b' hsb tgt hsucc
  rw [hb] at hpe'
  simp only [List.all_eq_true] at hpe'
  have hbok := Equiv.Whole.InF5Facts.defOkD5_of_f5frD hD hd
  simp only [Equiv.Corr.defOkD5, Bool.and_eq_true, List.all_eq_true] at hbok
  have hblk := hbok.1.1.2 b hbm'
  simp only [Equiv.Corr.blockOkD5, Bool.and_eq_true, List.all_eq_true] at hblk
  intro y w t hlook hyt
  rw [hl] at hlook
  rcases Equiv.Whole.RelF3.lookup_addAll_cases y w vs _ hlook with hmem | hold
  · obtain ⟨fm, dt, args, mdp, e, s1, hphm, hassoc, htau⟩ := hvs y w hmem
    have hyt' := envTy_phi (q := Equiv.Corr.lower p) hN hbm' hphm
    rw [hyt'] at hyt; cases hyt
    have hpo := (hblk.1.1 _ hphm).1
    simp only [Equiv.Corr.phiOkD5, Bool.and_eq_true, List.all_eq_true] at hpo
    have hae := assoc_eq_mem _ _ _ hassoc
    have hop := hpe' _ hphm _ hae
    rw [hb'm.2] at hop
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_or] at hop
    exact atom_fits _ _ x (Equiv.Whole.UBFreeF4VecPadOnly.Reach4.globPtrs h4) _ hE _ e
      hpo.1.2 (hpo.2 _ hae) hop s1 w htau
  · exact hE y w t hold hyt

/-- The head of a library call step is a `call`. -/
theorem libCall_head {q : mcfg dtyp} {F : FTab} {x y : VPos}
    (hl : Equiv.Whole.GlueF4.LibCallStep F x y) (hlo : Equiv.Whole.GlueF4.LibHeadOK q x) :
    ∃ (id : instr_id) (dt : dtyp) (fe : exp dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
      (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)) (md : List (metadata dtyp))
      (c : code dtyp), x.top.code = ((id, INSTR_Call (dt, fe) args anns obs), md) :: c := by
  have key : ∀ (i : VInstrT) (c : code dtyp), x.top.code = i :: c →
      (Equiv.Whole.GlueF4.libIntr? i).isSome ∨ Equiv.Whole.GlueF4.libIO? q i = true →
      ∃ (id : instr_id) (dt : dtyp) (fe : exp dtyp)
        (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
        (obs : List (operand_bundle dtyp)) (md : List (metadata dtyp)) (c : code dtyp),
        x.top.code = ((id, INSTR_Call (dt, fe) args anns obs), md) :: c := by
    intro i c hc h
    obtain ⟨⟨id, ins⟩, md⟩ := i
    cases ins with
    | INSTR_Call fn args anns obs =>
      obtain ⟨dt, fe⟩ := fn
      exact ⟨id, dt, fe, args, anns, obs, md, c, hc⟩
    | _ => simp [Equiv.Whole.GlueF4.libIntr?, Equiv.Whole.GlueF4.libIO?] at h
  cases hl with
  | intr fr i c cs s s' log log' n hc hn _ _ =>
    exact key i c hc (.inl (by simp [hn]))
  | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc _ hn _ _ =>
    exact key i c hc (.inr (hlo i c hc hn))

/-- **`LibStepFits`.** -/
theorem libStepFits : LibStepFits := by
  intro hLib p m F x y d hc hp hty hR hT h6 hl hlo
  obtain ⟨id, dt, fe, args, anns, obs, md, c, hcode⟩ := libCall_head hl hlo
  obtain ⟨v, hv, hy⟩ := hLib p m F x y id dt fe args anns obs md c hc hp hty hR ⟨d, hT⟩ hcode h6 hl
  obtain ⟨hd, hbm, hlive, hcur, hE⟩ := hT
  rw [hy]
  cases id with
  | IVoid _ => exact hE
  | IId r =>
    change EnvFits _ (Maps.add r v (locals x.st))
    intro z w t hz ht
    by_cases hrz : r = z
    · subst hrz
      rw [Equiv.Sim.RMLaw.lookup_add_eq] at hz
      cases hz
      have hN := Equiv.Whole.F6TypingLocalsFitCex.corr_defsNodup hc.1 d hd
      obtain ⟨b, pre, hb, hbc⟩ :=
        (Equiv.Whole.PrefixLockCodeSuffix.Reach4.codeSuffix (reach4_of_reach6 hR)).1
      rw [hbm, Equiv.Whole.CallGlue.findBlock_ocfg_map] at hb
      have hi : ((instr_id.IId r, INSTR_Call (dt, fe) args anns obs), md) ∈ b.blk_code := by
        rw [hbc, hcode]; simp
      have hrt := envTy_code (q := Equiv.Corr.lower p) hN (findBlock_spec hb).1 hi rfl
      rw [hrt] at ht; cases ht
      exact hv
    · rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hrz] at hz
      exact hE z w t hz ht

/-- **`EntryFits`**: `@main` is live and its entry block is `init`; its signature is `mainSigL`'s
(`mainSig_of_proto`), so its locals are empty or `argc ↦ 1 : i32`, `argv ↦ pa : ptr`, at
`paramTys` (`paramTys_main`, `envTy_arg` under `corr_defsNodup`). -/
theorem entryFits : EntryFits := by
  intro p m F fv a s0 x0 hc hp hty he ha
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, hname, -, -, hcomb, -, -, rfl⟩ := he
  obtain ⟨pa, rfl⟩ := ha
  have hism : Equiv.Fragment.isMain (dc_name (df_prototype df)) = true := by
    rw [hname]; exact Equiv.Corr.name_main_iff.2 rfl
  obtain ⟨ws, hcw⟩ := hc.1
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hdf
  obtain ⟨w, fn, -, hf, hR, -⟩ := fn_of_def hcw hk
  have hmain := mainSig_of_proto hc.2 (hp.elim defX_of_F4 defX_of_F5)
  have hT := paramTys_main hcw hmain hk hf hR hism
  have hN := Equiv.Whole.F6TypingLocalsFitCex.corr_defsNodup hc.1 df hdf
  have hlen := hR.len
  have hsig := hmain _ fn hf (Equiv.Corr.name_main_iff.1 (hR.name ▸ hism))
  refine ⟨df, hdf, rfl, liveD_main _ hism, reachIds_init _ _, ?_⟩
  unfold Equiv.Corr.mainSigL at hsig; simp only [decide_eq_true_eq] at hsig
  rcases hsig with hty' | hty' <;> rw [hty'] at hlen hT
  · simp only [List.length_nil, List.length_eq_zero_iff] at hlen
    rw [hlen] at hcomb
    simp only [combine_lists_varargs, Equiv.Sim.VInstr.mainArgs] at hcomb
    cases hcomb
    intro y v t hl _
    cases hl
  · have hl2 : (df_args df).length = 2 := by simpa using hlen
    obtain ⟨x0, x1, hargs⟩ : ∃ x0 x1, df_args df = [x0, x1] := by
      match h : df_args df, hl2 with
      | [x0, x1], _ => exact ⟨x0, x1, rfl⟩
    rw [hargs] at hcomb hN
    simp only [combine_lists_varargs, Equiv.Sim.VInstr.mainArgs] at hcomb
    cases hcomb
    obtain ⟨t0, t1, hpt, h0, h1⟩ : ∃ t0 t1, paramTys (Equiv.Corr.lower p) (dc_name (df_prototype df)) = [t0, t1] ∧
        Equiv.Bridge.TyRel t0 (.int 32) ∧ Equiv.Bridge.TyRel t1 (.ptr 0) := by
      generalize paramTys (Equiv.Corr.lower p) (dc_name (df_prototype df)) = ps at hT
      rcases hT with _ | ⟨h0, hT⟩; rcases hT with _ | ⟨h1, hT⟩; rcases hT
      exact ⟨_, _, rfl, h0, h1⟩
    have he0 : envTy (tyEnv (Equiv.Corr.lower p) df) x0 = some t0 :=
      envTy_arg (q := Equiv.Corr.lower p) (hargs ▸ hN) (by rw [hargs, hpt]; simp)
    have he1 : envTy (tyEnv (Equiv.Corr.lower p) df) x1 = some t1 :=
      envTy_arg (q := Equiv.Corr.lower p) (hargs ▸ hN) (by rw [hargs, hpt]; simp)
    intro y v t hl ht
    change Maps.lookup y (Maps.add x0 _ (Maps.add x1 _ Maps.empty)) = some v at hl
    by_cases hy0 : x0 = y
    · subst hy0
      rw [Equiv.Sim.RMLaw.lookup_add_eq] at hl; cases hl
      rw [he0] at ht; cases ht
      generalize hI : LLVM2Lean.IR.Ty.int 32 = T at h0
      cases h0 <;> first | rfl | cases hI
    · rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hy0] at hl
      by_cases hy1 : x1 = y
      · subst hy1
        rw [Equiv.Sim.RMLaw.lookup_add_eq] at hl; cases hl
        rw [he1] at ht; cases ht
        cases h1; rfl
      · rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hy1] at hl
        cases hl
end Equiv.Whole.F6Typing
