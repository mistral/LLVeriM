import Equiv.Whole.F6TypingLocalsFit
import Equiv.Whole.LibIntrInvF5
import Equiv.Whole.PrefixLockNoInvoke
import Equiv.Whole.UBFreeF4VecPadOnlyOther

/-!
# `PhiRunLeaf`

`phiRunLeaf : PhiRunLeaf`. At a `Reach6` position of an F4/F5 program (`lower_F5`), the top frame's
terminator is its block's (`PrefixLockNoInvoke.Reach4.termInv`), so it passes `termOkD5`
(`termOkD5_of_f5frD`) and keeps Vellvm's state (`keepS_term5`, F4's `keepS_term` at F5's atoms
through `LibIntrInvF5.KeepS.atom5`). The target block's φs (`phiOkD5`) read F5 atoms in that state
without changing it (`phis_read5`, F4's `phis_read`) and then write the values read
(`VRun_phis_write`). Each value written is the value of a φ's entry for `fr.cur`.
-/

namespace Equiv.Whole.F6Typing

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.EOU
open Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (FTab VInstrT VPos)
open Equiv.Whole.F6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PhiRun

/-- `raise` keeps the state (it never returns). -/
theorem keepS_raise5 (ctx : CallE ~> CFGtop) {X : Type} (m : string) :
    Equiv.Whole.RelF4.LibInv.KeepS ctx (raise m : CFGtop X) := by
  have := Equiv.Whole.RelF4.LibInv.KeepS.eou (X := X) ctx (raise_error m)
  intro s s1 v h
  exact this s s1 v h

/-- `raiseUB` keeps the state (it never returns). -/
theorem keepS_raiseUB5 (ctx : CallE ~> CFGtop) {X : Type} (m : string) :
    Equiv.Whole.RelF4.LibInv.KeepS ctx (raiseUB m : CFGtop X) :=
  Equiv.Whole.RelF4.LibInv.KeepS.eou ctx (raise_ub m)

/-- **An F5 terminator keeps Vellvm's state** (`UBFreeF4VecPadOnly.keepS_term` at `termOkD5`). -/
theorem keepS_term5 (ctx : CallE ~> CFGtop) (gl : List global_id)
    (t : (instr_id × terminator dtyp) × List (metadata dtyp))
    (ht : Equiv.Corr.termOkD5 gl t.1.2 = true) :
    Equiv.Whole.RelF4.LibInv.KeepS ctx (denote_terminator t) := by
  obtain ⟨⟨iid, tm⟩, md⟩ := t
  cases tm with
  | TERM_Ret te =>
    obtain ⟨dt, e⟩ := te
    simp only [Equiv.Corr.termOkD5, Equiv.Corr.tatomD5, Bool.and_eq_true] at ht
    simp only [denote_terminator, ITree.bind_eq, ITree.pure_eq]
    exact Equiv.Whole.RelF4.LibInv.KeepS.bind (Equiv.Whole.LibIntrInvF5.KeepS.atom5 ctx gl dt e ht.2)
      fun _ => Equiv.Whole.RelF4.LibInv.KeepS.ret ctx _
  | TERM_Ret_void =>
    simp only [denote_terminator, ITree.pure_eq]; exact Equiv.Whole.RelF4.LibInv.KeepS.ret ctx _
  | TERM_Br te b1 b2 =>
    obtain ⟨dt, e⟩ := te
    simp only [Equiv.Corr.termOkD5, Equiv.Corr.termOkD, Bool.and_eq_true] at ht
    simp only [denote_terminator, ITree.bind_eq]
    refine Equiv.Whole.RelF4.LibInv.KeepS.bind
      (Equiv.Whole.LibIntrInvF5.KeepS.atom5 ctx gl dt e (atomD5_of_atomD gl ht.2)) fun v => ?_
    split
    · split <;> exact Equiv.Whole.RelF4.LibInv.KeepS.ret ctx _
    · exact keepS_raiseUB5 ctx _
    · exact keepS_raise5 ctx _
  | TERM_Br_1 b =>
    simp only [denote_terminator, ITree.pure_eq]; exact Equiv.Whole.RelF4.LibInv.KeepS.ret ctx _
  | TERM_Switch te dflt dests =>
    obtain ⟨dt, e⟩ := te
    simp only [Equiv.Corr.termOkD5, Equiv.Corr.termOkD, Equiv.Corr.intAtomD,
      Bool.and_eq_true] at ht
    simp only [denote_terminator, ITree.bind_eq]
    refine Equiv.Whole.RelF4.LibInv.KeepS.bind
      (Equiv.Whole.LibIntrInvF5.KeepS.atom5 ctx gl dt e (atomD5_of_atomD gl ht.2)) fun v => ?_
    split
    · exact keepS_raiseUB5 ctx _
    · exact Equiv.Whole.RelF4.LibInv.KeepS.bind (Equiv.Whole.RelF4.LibInv.KeepS.eou ctx _)
        fun _ => Equiv.Whole.RelF4.LibInv.KeepS.ret ctx _
  | TERM_Unreachable => simp only [denote_terminator]; exact keepS_raiseUB5 ctx _
  | _ => simp [Equiv.Corr.termOkD5, Equiv.Corr.termOkD] at ht

/-- **Reading F5 φs keeps the state** (`UBFreeF4VecPadOnly.phis_read` at `phiOkD5`), and each
value read is the value at `s` of a φ's entry for `f`. -/
theorem phis_read5 (ctx : CallE ~> CFGtop) (gl : List global_id) (f : block_id) :
    ∀ (ps : List ((local_id × phi dtyp) × List (metadata dtyp))),
    (∀ p ∈ ps, Equiv.Corr.phiOkD5 gl p.1.2 = true) →
    ∀ (s s1 : FusedS) (vs : List (local_id × dvalue)),
    TauTo (VRun ctx (Vellvm.Utils.ListUtil.map_monad (denote_phi f) ps) s) (Ret (s1, vs)) →
    s1 = s ∧ ∀ y w, (y, w) ∈ vs → ∃ fm dt args mdp e s2,
      ((y, Phi fm dt args), mdp) ∈ ps ∧ Vellvm.Utils.Assoc.assoc f args = some e ∧
      TauTo (VRun ctx (denote_exp' (some dt) e) s) (Ret (s2, w))
  | [], _, s, s1, vs, h => by
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq, VRun_ret] at h
    cases Equiv.Whole.RunHypF3.TauTo.ret_ret h
    exact ⟨rfl, fun _ _ h => by cases h⟩
  | ((id, Phi tf dt args), md) :: ps, hok, s, s1, vs, h => by
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, VRun_bind] at h
    obtain ⟨⟨s2, iv⟩, h1, h2⟩ := Equiv.Whole.RelF4.tauTo_bind_ret_inv4 h
    obtain ⟨⟨s3, vs'⟩, h3, h4⟩ := Equiv.Whole.RelF4.tauTo_bind_ret_inv4 h2
    rw [VRun_ret] at h4
    cases Equiv.Whole.RunHypF3.TauTo.ret_ret h4
    have hp := hok _ (List.mem_cons_self ..)
    simp only [Equiv.Corr.phiOkD5, Bool.and_eq_true, List.all_eq_true] at hp
    simp only [denote_phi] at h1
    split at h1
    · rename_i e he
      have hA : Equiv.Corr.atomD5 gl e = true := by
        obtain ⟨k, hk⟩ := Equiv.Whole.RelF3.assoc_mem f args e he
        exact hp.2 _ hk
      simp only [ITree.bind_eq, ITree.pure_eq, VRun_bind] at h1
      obtain ⟨⟨s4, v⟩, h5, h6⟩ := Equiv.Whole.RelF4.tauTo_bind_ret_inv4 h1
      rw [VRun_ret] at h6
      have e6 := Equiv.Whole.RunHypF3.TauTo.ret_ret h6
      simp only [Prod.mk.injEq] at e6
      obtain ⟨rfl, rfl⟩ := e6
      have e4 := Equiv.Whole.LibIntrInvF5.KeepS.atom5 ctx gl dt e hA s s4 v h5
      subst e4
      obtain ⟨e3, ih⟩ := phis_read5 ctx gl f ps (fun p hp => hok p (List.mem_cons_of_mem _ hp))
        s4 s3 vs' h3
      subst e3
      refine ⟨rfl, fun y w hyw => ?_⟩
      rcases List.mem_cons.1 hyw with hyw | hyw
      · simp only [Prod.mk.injEq] at hyw
        obtain ⟨rfl, rfl⟩ := hyw
        exact ⟨tf, dt, args, md, e, _, List.mem_cons_self .., he, h5⟩
      · obtain ⟨fm, dt', args', mdp, e', s5, hm, ha, hr⟩ := ih y w hyw
        exact ⟨fm, dt', args', mdp, e', s5, List.mem_cons_of_mem _ hm, ha, hr⟩
    · exact (Equiv.Whole.UBFreeF4VecPadOnly.noret_raise ctx _ s _ h1).elim

end PhiRun

open PhiRun in
/-- **`PhiRunLeaf`**. -/
theorem phiRunLeaf : PhiRunLeaf := by
  intro p m F x tgt b s' s'' _hC hp _hty hx hT _hcode hterm hb hphis
  have h4 := reach4_of_reach6 hx
  have hD : Equiv.Corr.f5frD? false (Equiv.Corr.lower p) = true :=
    Equiv.Corr.lower_F5 p (hp.elim Equiv.Fragment.InF4.inF5 id)
  obtain ⟨d, hd, hbm, -, -, -⟩ := hT
  obtain ⟨b0, hb0, hfterm⟩ := (Equiv.Whole.PrefixLockNoInvoke.Reach4.termInv h4).1
  have hT5 : Equiv.Corr.termOkD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) x.top.term.1.2 = true := by
    rw [hfterm]
    exact termOkD5_of_f5frD hD hd (Equiv.Whole.UBFreeF4VecPadOnly.blk_mem_of_find hb0 hbm)
  have hok := Equiv.Whole.InF5Facts.defOkD5_of_f5frD hD hd
  simp only [Equiv.Corr.defOkD5, Bool.and_eq_true, List.all_eq_true] at hok
  have hbok := hok.1.1.2 b (Equiv.Whole.UBFreeF4VecPadOnly.blk_mem_of_find hb hbm)
  simp only [Equiv.Corr.blockOkD5, Bool.and_eq_true, List.all_eq_true] at hbok
  -- the terminator keeps the state
  have hs' : s' = x.st :=
    keepS_term5 (mcfg_ctx F) _ x.top.term hT5 x.st s' _ (Equiv.Whole.RunHypF3Reach.RunsTo.vrun hterm)
  subst hs'
  -- the φs read F5 operands at `x.st`, then write them
  have hrun := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hphis
  simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, VRun_bind] at hrun
  obtain ⟨⟨s1, vs⟩, hr1, hr2⟩ := Equiv.Whole.RelF4.tauTo_bind_ret_inv4 hrun
  obtain ⟨e1, hvs⟩ := phis_read5 (mcfg_ctx F) _ x.top.cur b.blk_phis
    (fun p hp => (hbok.1.1 p hp).1) x.st s1 vs hr1
  subst e1
  have hw := VRun_phis_write (VRunner (mcfg_ctx F) Unit) vs (Ret ()) x.st
  simp only [VRunner, VRun_ret] at hw
  have hs'' : s'' = withLocals x.st (addAll (locals x.st) vs) := by
    have hr2' : TauTo (VRun (mcfg_ctx F) (ITree.bind (Vellvm.Utils.ListUtil.map_monad
        (fun (p : local_id × dvalue) => (lwrite p.1 p.2 : CFGtop Unit)) vs) (fun _ => Ret ())) x.st)
        (Ret (s'', ())) := by
      rw [VRun_bind]; simpa only [VRun_ret] using hr2
    have := Equiv.Whole.GlueExamples.TauTo_ret_det hr2' hw
    simp only [Prod.mk.injEq] at this; exact this.1
  refine ⟨vs, ?_, hvs⟩
  rw [hs'', locals_withLocals]

end Equiv.Whole.F6Typing
