import Equiv.Whole.ArgvSealedF6
import Equiv.Whole.F6MemTypingStep
import Equiv.Whole.UBFreeF4VecPadOnlyRet
import Equiv.Whole.UBFreeF4VecPadOnlyOther
import Equiv.Whole.KVPostCallPost
import Equiv.Whole.PrefixLockCodeSuffix
import Equiv.Whole.PrefixLockNoInvoke
import Equiv.Whole.WalkLibF4

/-!
# Helpers of `ArgvSealedStepF6.locals_term`

`locals_term` (a terminator step keeps `ArgvSealed`'s locals clause) needs, at F5's terminators and
φs (`termOkD5`, `phiOkD5`, whose operands are F5 atoms `atomD5`):
* `keepS_term5`: an F5 terminator keeps Vellvm's state (`UBFreeF4VecPadOnly.keepS_term` at F5, with
  `ArgvSealedF6.keepS_atom5` for `ret`'s operand);
* `term_inr5`: what an F5 terminator returns: `ret`'s operand value, or `NONE`
  (`UBFreeF4VecPadOnly.term_inr` at F5);
* `phis_read5`: reading F5 φs keeps the state and each value is an operand's value
  (`UBFreeF4VecPadOnly.phis_read` at F5);
* `SiteInv` (`siteInv_reach6`): every caller of a reached position is suspended right after a
  `call` instruction of its block, and its continuation is that instruction's `callPost`. This is
  `PrefixLockCodeSuffix.CodeSuffix` with `F6MemTypingRetIo.CallersPost` tied to the instruction, so
  that the instruction's `callOkD5` gives `callPost`'s attribute side conditions
  (`kvPost_of_site`, through `KVPostCallPost.kvPost_callPost`).
-/

namespace Equiv.Whole.ArgvSealedTermF6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr Vellvm.Semantics.EOU
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VFrm VCaller VInstrT RunsTo isCall VStep)
open Equiv.Whole.GlueF4 (LibCallStep)
open Equiv.Whole.F6 (Reach6 VStep6 VSteps6)
open Equiv.Whole.PrefixLockCodeSuffix (FrmSuffix frmSuffix_entry)

set_option autoImplicit false

/-! ## F5 terminators and φs -/

/-- **An F5 terminator keeps Vellvm's state** (`UBFreeF4VecPadOnly.keepS_term` at F5). -/
theorem keepS_term5 (ctx : CallE ~> CFGtop) (gl : List global_id)
    (t : (instr_id × terminator dtyp) × List (metadata dtyp))
    (ht : Equiv.Corr.termOkD5 gl t.1.2 = true) : RelF4.KeepS ctx (denote_terminator t) := by
  obtain ⟨⟨iid, tm⟩, md⟩ := t
  cases tm with
  | TERM_Ret te =>
    obtain ⟨dt, e⟩ := te
    simp only [Equiv.Corr.termOkD5, Equiv.Corr.tatomD5, Bool.and_eq_true] at ht
    simp only [denote_terminator, ITree.bind_eq, ITree.pure_eq]
    exact RelF4.KeepS.bind (ArgvSealedF6.keepS_atom5 ctx gl dt e ht.2) fun _ => RelF4.KeepS.ret ctx _
  | TERM_Ret_void => simp only [denote_terminator, ITree.pure_eq]; exact RelF4.KeepS.ret ctx _
  | TERM_Br te b1 b2 =>
    obtain ⟨dt, e⟩ := te
    simp only [Equiv.Corr.termOkD5, Equiv.Corr.termOkD, Bool.and_eq_true] at ht
    simp only [denote_terminator, ITree.bind_eq]
    refine RelF4.KeepS.bind (RelF4.KeepS.atom4 ctx gl dt e (RelF4.atomD4_of_atomD ht.2)) fun v => ?_
    split
    · split <;> exact RelF4.KeepS.ret ctx _
    · exact UBFreeF4VecPadOnly.keepS_raiseUB ctx _
    · exact UBFreeF4VecPadOnly.keepS_raise ctx _
  | TERM_Br_1 b => simp only [denote_terminator, ITree.pure_eq]; exact RelF4.KeepS.ret ctx _
  | TERM_Switch te dflt dests =>
    obtain ⟨dt, e⟩ := te
    simp only [Equiv.Corr.termOkD5, Equiv.Corr.termOkD, Equiv.Corr.intAtomD, Bool.and_eq_true] at ht
    simp only [denote_terminator, ITree.bind_eq]
    refine RelF4.KeepS.bind (RelF4.KeepS.atom4 ctx gl dt e (RelF4.atomD4_of_atomD ht.2)) fun v => ?_
    split
    · exact UBFreeF4VecPadOnly.keepS_raiseUB ctx _
    · exact RelF4.KeepS.bind (RelF4.KeepS.eou ctx _) fun _ => RelF4.KeepS.ret ctx _
  | TERM_Unreachable => simp only [denote_terminator]; exact UBFreeF4VecPadOnly.keepS_raiseUB ctx _
  | _ => simp [Equiv.Corr.termOkD5, Equiv.Corr.termOkD] at ht

/-- **What an F5 terminator returns** (`UBFreeF4VecPadOnly.term_inr` at F5): `ret` of an operand
returns its value, `ret void` returns `NONE`, and no other F5 terminator returns. -/
theorem term_inr5 {F : FTab} (t : (instr_id × terminator dtyp) × List (metadata dtyp))
    {s s' : FusedS} {v : dvalue} {gl : List global_id}
    (ht : Equiv.Corr.termOkD5 gl t.1.2 = true)
    (h : RunsTo F (denote_terminator t) s (.inr v) s') :
    (∃ dt e s1, t.1.2 = TERM_Ret (dt, e) ∧
      TauTo (VRun (mcfg_ctx F) (denote_exp' (some dt) e) s) (Ret (s1, v))) ∨
      v = Vellvm.Semantics.Denotation.NONE := by
  obtain ⟨⟨iid, tm⟩, md⟩ := t
  have h1 := Equiv.Whole.RunHypF3Reach.RunsTo.vrun h
  cases tm with
  | TERM_Ret te =>
    obtain ⟨dt, e⟩ := te
    simp only [denote_terminator, ITree.bind_eq, VRun_bind] at h1
    obtain ⟨⟨s1, a⟩, h2, h3⟩ := RelF4.tauTo_bind_ret_inv4 h1
    simp only [ITree.pure_eq, VRun_ret] at h3
    have := Equiv.Whole.RunHypF3.TauTo.ret_ret h3
    simp only [Prod.mk.injEq, Sum.inr.injEq] at this
    obtain ⟨-, rfl⟩ := this
    exact .inl ⟨dt, e, s1, rfl, h2⟩
  | TERM_Ret_void =>
    right
    simp only [denote_terminator, ITree.pure_eq, VRun_ret] at h1
    have := Equiv.Whole.RunHypF3.TauTo.ret_ret h1
    simp at this; exact this.2.symm
  | TERM_Br te b1 b2 =>
    exfalso
    obtain ⟨dt, e⟩ := te
    simp only [denote_terminator, ITree.bind_eq, VRun_bind] at h1
    obtain ⟨⟨s1, a⟩, -, h2⟩ := RelF4.tauTo_bind_ret_inv4 h1
    simp only at h2
    split at h2
    · split at h2 <;>
      · simp only [ITree.pure_eq, VRun_ret] at h2
        have := Equiv.Whole.RunHypF3.TauTo.ret_ret h2; simp at this
    · exact UBFreeF4VecPadOnly.noret_raiseUB _ _ _ _ h2
    · exact Equiv.Whole.RunHypF3Loop.VRun_EOU_noret _ (raise_error _) (fun _ h => by cases h) Ret s1 _
        (by rw [bind_ret_r]; exact h2)
  | TERM_Br_1 b =>
    exfalso
    simp only [denote_terminator, ITree.pure_eq, VRun_ret] at h1
    have := Equiv.Whole.RunHypF3.TauTo.ret_ret h1; simp at this
  | TERM_Switch te dflt dests =>
    exfalso
    obtain ⟨dt, e⟩ := te
    simp only [denote_terminator, ITree.bind_eq, VRun_bind] at h1
    obtain ⟨⟨s1, a⟩, -, h2⟩ := RelF4.tauTo_bind_ret_inv4 h1
    simp only at h2
    split at h2
    · exact UBFreeF4VecPadOnly.noret_raiseUB _ _ _ _ h2
    · rw [VRun_bind] at h2
      obtain ⟨⟨s2, b⟩, -, h3⟩ := RelF4.tauTo_bind_ret_inv4 h2
      simp only [ITree.pure_eq, VRun_ret] at h3
      have := Equiv.Whole.RunHypF3.TauTo.ret_ret h3; simp at this
  | TERM_Unreachable =>
    exfalso
    simp only [denote_terminator] at h1
    exact UBFreeF4VecPadOnly.noret_raiseUB _ _ _ _ h1
  | _ => simp [Equiv.Corr.termOkD5, Equiv.Corr.termOkD] at ht

/-- **Reading F5 φs keeps the state**, and each value read is an F5 operand's value at `s`
(`UBFreeF4VecPadOnly.phis_read` at F5). -/
theorem phis_read5 (ctx : CallE ~> CFGtop) (gl : List global_id) (f : block_id) :
    ∀ (ps : List ((local_id × phi dtyp) × List (metadata dtyp))),
    (∀ p ∈ ps, Equiv.Corr.phiOkD5 gl p.1.2 = true) →
    ∀ (s s1 : FusedS) (vs : List (local_id × dvalue)),
    TauTo (VRun ctx (Vellvm.Utils.ListUtil.map_monad (denote_phi f) ps) s) (Ret (s1, vs)) →
    s1 = s ∧ ∀ iv ∈ vs, ∃ p ∈ ps, ∃ dt e, Equiv.Corr.atomD5 gl e = true ∧
      (∃ k, (k, e) ∈ (match p.1.2 with | Phi _ _ args => args)) ∧
      TauTo (VRun ctx (denote_exp' (some dt) e) s) (Ret (s, iv.2))
  | [], _, s, s1, vs, h => by
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq, VRun_ret] at h
    cases Equiv.Whole.RunHypF3.TauTo.ret_ret h
    exact ⟨rfl, fun _ h => by cases h⟩
  | ((id, Phi tf dt args), md) :: ps, hok, s, s1, vs, h => by
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, VRun_bind] at h
    obtain ⟨⟨s2, iv⟩, h1, h2⟩ := RelF4.tauTo_bind_ret_inv4 h
    obtain ⟨⟨s3, vs'⟩, h3, h4⟩ := RelF4.tauTo_bind_ret_inv4 h2
    rw [VRun_ret] at h4
    cases Equiv.Whole.RunHypF3.TauTo.ret_ret h4
    have hp := hok _ (List.mem_cons_self ..)
    simp only [Equiv.Corr.phiOkD5, Bool.and_eq_true, List.all_eq_true] at hp
    simp only [denote_phi] at h1
    split at h1
    · rename_i e he
      have hA : Equiv.Corr.atomD5 gl e = true := by
        obtain ⟨k, hk⟩ := RelF3.assoc_mem f args e he
        exact hp.2 _ hk
      simp only [ITree.bind_eq, ITree.pure_eq, VRun_bind] at h1
      obtain ⟨⟨s4, v⟩, h5, h6⟩ := RelF4.tauTo_bind_ret_inv4 h1
      rw [VRun_ret] at h6
      have e6 := Equiv.Whole.RunHypF3.TauTo.ret_ret h6
      simp only [Prod.mk.injEq] at e6
      obtain ⟨rfl, rfl⟩ := e6
      have e4 := ArgvSealedF6.keepS_atom5 ctx gl dt e hA s s4 v h5
      subst e4
      obtain ⟨e3, ih⟩ := phis_read5 ctx gl f ps (fun p hp => hok p (List.mem_cons_of_mem _ hp)) s4 s3 vs' h3
      subst e3
      refine ⟨rfl, fun iv' hiv => ?_⟩
      rcases List.mem_cons.1 hiv with rfl | hiv
      · exact ⟨_, List.mem_cons_self .., dt, e, hA, RelF3.assoc_mem f args e he, h5⟩
      · obtain ⟨p, hp, r⟩ := ih iv' hiv
        exact ⟨p, List.mem_cons_of_mem _ hp, r⟩
    · exact (UBFreeF4VecPadOnly.noret_raise ctx _ s _ h1).elim

/-! ## Callers are suspended at their `call` instruction -/

/-- **A caller suspended at a `call`**: its code is the rest of its block after a `call`
instruction, and its continuation is that instruction's `callPost`. -/
def CallerSite (c : VCaller) : Prop :=
  ∃ (b : block dtyp) (pre : code dtyp) (id : instr_id) (dt : dtyp) (f : exp dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : List (metadata dtyp)),
    RM.find c.frm.cur c.frm.bmap = some b ∧
    b.blk_code = pre ++ ((id, INSTR_Call (dt, f) args anns obs), md) :: c.frm.code ∧
    c.kV = Equiv.Sim.Call.callPost id dt anns md

/-- **The site invariant**: the top frame's code is a suffix of its block, and every caller is
suspended at a `call` (`CallerSite`). -/
def SiteInv (x : VPos) : Prop := FrmSuffix x.top ∧ ∀ c ∈ x.callers, CallerSite c

theorem CallerSite.frm {c : VCaller} (h : CallerSite c) : FrmSuffix c.frm := by
  obtain ⟨b, pre, id, dt, f, args, anns, obs, md, hb, hbc, -⟩ := h
  exact ⟨b, pre ++ [((id, INSTR_Call (dt, f) args anns obs), md)], hb, by simp [hbc]⟩

/-- **One `VStep6`** keeps `SiteInv` (the call case through `CallPin`). -/
theorem siteInv_step {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep6 q F x y)
    (hx : SiteInv x) : SiteInv y := by
  obtain ⟨⟨hS, -, hP⟩ | ⟨hL, -⟩, -⟩ := h
  · cases hS with
    | instr fr i c cs s s' log log' hc => exact ⟨hx.1.tail hc, hx.2⟩
    | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hcall =>
      obtain ⟨id, dt', argsE, anns, obs, md, dvs, dfg', b0', hi, -, hb0, -, hy⟩ := hP i c hc hcall
      rw [hy]
      refine ⟨frmSuffix_entry hb0, ?_⟩
      intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · obtain ⟨b, pre, hb, hbc⟩ := hx.1
        refine ⟨b, pre, id, dt', EXP_Ident (ID_Global (dc_name (df_prototype dfg'))), argsE, anns, obs, md,
          hb, ?_, rfl⟩
        rw [hbc]
        show pre ++ fr.code = _
        rw [hc, hi]
      · exact hx.2 c' hc'
    | jump fr cs s s' s'' log tgt b _ _ hb _ => exact ⟨⟨b, [], hb, rfl⟩, hx.2⟩
    | ret fr c cs s s2 s3 log v fm =>
      exact ⟨(hx.2 c (List.mem_cons_self ..)).frm, fun c' hc' => hx.2 c' (List.mem_cons_of_mem _ hc')⟩
  · cases hL with
    | intr _ _ _ _ _ _ _ _ _ hc => exact ⟨hx.1.tail hc, hx.2⟩
    | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc => exact ⟨hx.1.tail hc, hx.2⟩

theorem siteInv_steps {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VSteps6 q F x y)
    (hx : SiteInv x) : SiteInv y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (siteInv_step h1 hx)

/-- **Every reached F6 position satisfies `SiteInv`.** -/
theorem siteInv_reach6 {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (hx : Reach6 p F x) :
    SiteInv x := by
  obtain ⟨fv, a, s0, x0, -, he, hs, -⟩ := hx
  refine siteInv_steps hs ?_
  obtain ⟨df, b0, _, _, _, _, _, _, _, _, hb0, _, _, _, rfl⟩ := he
  exact ⟨frmSuffix_entry hb0, fun _ hc => nomatch hc⟩

/-- **A reached caller's continuation binds at most the returned value**: `CallerSite` names the
`call`, whose `callOkD5` (`F6MemTyping.callOkD5_of_inF6'`) gives `callPost`'s side conditions
(no function or return attributes, no range metadata), so `KVPostCallPost.kvPost_callPost`
applies. -/
theorem kvPost_of_reach6 {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (hp : Equiv.Fragment.InF6 p)
    (hx : Reach6 p F x) {c : VCaller} (hc : c ∈ x.callers) : UBFreeF4VecPadOnly.KVPost F c := by
  obtain ⟨b, pre, id, dt, f, args, anns, obs, md, hb, hbc, hK⟩ := (siteInv_reach6 hx).2 c hc
  obtain ⟨d, hd, hbm⟩ := (PrefixLockDefBmap.Reach4.defBmap (F6.reach4_of_reach6 hx)).2 c hc
  have hvb := UBFreeF4VecPadOnly.blk_mem_of_find hb hbm
  have hi : ((id, INSTR_Call (dt, f) args anns obs), md) ∈ b.blk_code := by
    rw [hbc]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨hcok, hmdp⟩ := F6MemTyping.callOkD5_of_inF6' hp hd hvb hi ⟨_, _, _, _, rfl⟩
  obtain ⟨t', f', args', anns', obs', hsh⟩ := Equiv.Whole.InF5Facts.callOkD5_direct hcok
  cases hsh
  have hP := Equiv.Whole.InF5Facts.callOkD5_parts hcok
  have hanns : anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true := by
    have h := hP.annsOk
    rw [List.all_eq_true] at h ⊢
    intro a ha; have h1 := h a ha
    cases a <;> first | rfl | (simp at h1) | skip
    all_goals (rename_i t; cases t <;> first | rfl | exact h1)
  have hfa := Equiv.Sim.Call.ann_fun_attributes_tail anns hanns
  have hra : (ann_ret_attributes anns).isEmpty = true := by
    rw [Equiv.Sim.Call.ann_ret_attributes_tail anns hanns]; rfl
  have hmd := RelF4.LibInv.metadata_range_posOnly md hmdp
  obtain ⟨frm, kV, st⟩ := c
  simp only at hK
  subst hK
  exact KVPostCallPost.kvPost_callPost F frm st id _ anns md hfa hra hmd

/-! ## The terminator step -/

open Equiv.Whole.ArgvSealedF6 (ArgvSealed ArgvHolder ArgvBinding sealed_atom5)

/-- **`ArgvSealed`'s locals clause across a terminator step** (`ArgvSealedStepF6.locals_term`'s
body; `hAH` is `ArgvSealedStepF6.argvHolder_step`).
* `jump`: the terminator keeps the state (`keepS_term5`); the target's φs read F5 atoms at that
  state (`phis_read5`) that mention no `argv` binding (`phisArgvFree_of_argvUnused`), so
  `sealed_atom5` keeps `ArgvHolder` ids out of the written values; other locals are `x`'s.
* `ret`: the caller's continuation binds at most the returned value (`kvPost_of_reach6`) on the
  caller's locals (`locals_retSt`). The value is `ret`'s F5 operand (`term_inr5`), which mentions no
  `argv` binding (`termArgvFree_of_argvUnused`), so `sealed_atom5` applies; or `NONE`, with no id.
  The other frames are `x`'s callers. -/
theorem locals_term_core {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos}
    (hp : Equiv.Fragment.InF6 p) (hx : Reach6 p F x) (hS : ArgvSealed (Equiv.Corr.lower p) x)
    (hxy : VStep6 (Equiv.Corr.lower p) F x y) (hAH : ∀ k, ArgvHolder y k ↔ ArgvHolder x k)
    (hcode : x.top.code = []) :
    ∀ fs ∈ UBFreeF4VecPadOnly.frames y, ∀ (z : raw_id) (v : dvalue),
      Maps.lookup z (Equiv.Sim.VInstr.locals fs.2) = some v →
      (∃ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep v, ArgvHolder y k) →
        ArgvBinding (Equiv.Corr.lower p) fs.1 z := by
  have hx4 := F6.reach4_of_reach6 hx
  have hKV : ∀ c ∈ x.callers, UBFreeF4VecPadOnly.KVPost F c := fun c hc => kvPost_of_reach6 hp hx hc
  obtain ⟨d, hd, hbm⟩ := (PrefixLockDefBmap.Reach4.defBmap hx4).1
  obtain ⟨b0, hb0, hfterm⟩ := (PrefixLockNoInvoke.Reach4.termInv hx4).1
  have hT : Equiv.Corr.termOkD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) x.top.term.1.2 = true := by
    rw [hfterm]
    exact Equiv.Corr.FactsF6.termOkD5_of_inF6 hp hd (UBFreeF4VecPadOnly.blk_mem_of_find hb0 hbm)
  have hmT : ∀ z, ArgvBinding (Equiv.Corr.lower p) x.top.bmap z →
      Equiv.Corr.termMentionsD z x.top.term.1.2 = false := by
    rintro z ⟨d', hd', hbm', hz⟩
    rw [hfterm]
    exact Equiv.Corr.termArgvFree_of_argvUnused (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hd')
      (UBFreeF4VecPadOnly.blk_mem_of_find hb0 hbm') z hz
  obtain ⟨⟨hV, -, -⟩ | ⟨hL, -⟩, -⟩ := hxy
  case inr =>
    cases hL with
    | intr fr i c cs s s' log log' n hc => exact absurd (hc.symm.trans hcode) (List.cons_ne_nil _ _)
    | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc =>
      exact absurd (hc.symm.trans hcode) (List.cons_ne_nil _ _)
  cases hV with
  | instr fr i c cs s s' log log' hc => exact absurd (hc.symm.trans hcode) (List.cons_ne_nil _ _)
  | call fr i c cs s s1 log dt cc fv args kV dfg b1 hc =>
    exact absurd (hc.symm.trans hcode) (List.cons_ne_nil _ _)
  | jump fr cs s s' s'' log tgt b hc hterm hb hphis =>
    have hs' : s' = s :=
      keepS_term5 (mcfg_ctx F) _ fr.term hT s s' _ (RunHypF3Reach.RunsTo.vrun hterm)
    rw [hs'] at hphis
    have hbd := UBFreeF4VecPadOnly.blk_mem_of_find hb hbm
    have hphok := Equiv.Corr.FactsF6.phiOkD5_of_inF6 hp hd b hbd
    rw [List.all_eq_true] at hphok
    have hrun := RunHypF3Reach.RunsTo.vrun hphis
    simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, VRun_bind] at hrun
    obtain ⟨⟨s1, vs⟩, hr1, hr2⟩ := RelF4.tauTo_bind_ret_inv4 hrun
    obtain ⟨e1, hvs⟩ := phis_read5 (mcfg_ctx F) _ fr.cur b.blk_phis hphok s s1 vs hr1
    subst e1
    have hw := VRun_phis_write (VRunner (mcfg_ctx F) Unit) vs (Ret ()) s1
    simp only [VRunner, VRun_ret] at hw
    have hs'' : s'' = withLocals s1 (addAll (locals s1) vs) := by
      have hr2' : TauTo (VRun (mcfg_ctx F) (ITree.bind (Vellvm.Utils.ListUtil.map_monad
          (fun (q : local_id × dvalue) => (lwrite q.1 q.2 : CFGtop Unit)) vs) (fun _ => Ret ())) s1)
          (Ret (s'', ())) := by
        rw [VRun_bind]; simpa only [VRun_ret] using hr2
      have := Equiv.Whole.GlueExamples.TauTo_ret_det hr2' hw
      simp only [Prod.mk.injEq] at this; exact this.1
    intro fs hfs z w hz hkk
    obtain ⟨k, hk1, hk2⟩ := hkk
    have hk2' := (hAH k).1 hk2
    simp only [UBFreeF4VecPadOnly.frames, List.mem_cons] at hfs
    rcases hfs with rfl | hfs
    · simp only [hs'', locals_withLocals] at hz
      rcases RelF3.lookup_addAll_cases z w vs (locals s1) hz with hin | hz0
      · exfalso
        obtain ⟨⟨⟨pid, ⟨fm, t, args⟩⟩, pmd⟩, hpm, dt, e, hA, ⟨bid, hke⟩, hev⟩ := hvs (z, w) hin
        refine sealed_atom5 (mcfg_ctx F) _ _ hS dt e hA ?_ s1 w hev k hk1 hk2'
        rintro z' ⟨d', hd', hbm', hz'⟩
        exact Equiv.Corr.phisArgvFree_of_argvUnused (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hd')
          (UBFreeF4VecPadOnly.blk_mem_of_find hb hbm') z' hz' pid fm t args pmd hpm bid e hke
      · exact hS.1 _ List.mem_cons_self z w hz0 ⟨k, hk1, hk2'⟩
    · exact hS.1 fs (List.mem_cons_of_mem _ hfs) z w hz ⟨k, hk1, hk2'⟩
  | ret fr c cs s s2 s3 log v fm hc hterm hfm hk =>
    have hK := hKV c List.mem_cons_self
    intro fs hfs z w hz hkk
    obtain ⟨k, hk1, hk2⟩ := hkk
    have hk2' := (hAH k).1 hk2
    simp only [UBFreeF4VecPadOnly.frames, List.mem_cons] at hfs
    rcases hfs with rfl | hfs
    · rcases (hK v _ _ hk).2 z w hz with hz0 | rfl
      · rw [locals_retSt] at hz0
        exact hS.1 (c.frm.bmap, c.st) (by simp [UBFreeF4VecPadOnly.frames]) z w hz0 ⟨k, hk1, hk2'⟩
      · exfalso
        rcases term_inr5 fr.term hT hterm with ⟨dt, e, s1, he, hev⟩ | hN
        · refine sealed_atom5 (mcfg_ctx F) _ _ hS dt e ?_ ?_ s1 _ hev k hk1 hk2'
          · have h1 := hT
            rw [he] at h1
            simp only [Equiv.Corr.termOkD5, Equiv.Corr.tatomD5, Bool.and_eq_true] at h1
            exact h1.2
          · intro z' hz'
            have h1 := hmT z' hz'
            rw [he] at h1
            simpa [Equiv.Corr.termMentionsD] using h1
        · subst hN
          simp [Equiv.Whole.AidsDeep.dvAidsDeep, Vellvm.Semantics.Denotation.NONE] at hk1
    · exact hS.1 fs (by simp [UBFreeF4VecPadOnly.frames, hfs]) z w hz ⟨k, hk1, hk2'⟩

end Equiv.Whole.ArgvSealedTermF6
