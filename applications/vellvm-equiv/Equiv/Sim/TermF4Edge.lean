import Equiv.Sim.TermF3
import Equiv.Sim.TermF4
import Equiv.Sim.InstrF4Mem
import Equiv.Corr.FragmentF4

/-!
# The terminator step of F4

`TermF3`'s `opd_eval3`, `phis_sim3`, `jump_sim3` and `term_sim_edge3` with F4's atoms: a φ operand
or a `ret` operand may be a global's address `@g` (`Corr.atomD4 gl`, `phiOkD4`, `termOkD4`). On
Vellvm's side `@g` is read from the global environment `genv` (`TermF4.atomValT4`/`phiVals4`); on
LLVM2Lean's side it reads the state's address table, so an operand evaluates to its value under
every continuation (`InstrF4Mem.EvalsTo`) rather than being `pure`. The two values are related by
`LocalsLive4.GlobalsLive4` (`ConstRel.global`'s pointer, `PtrRel`); `@g` names a global variable
(not a function or a declaration) by `InstrF4Mem.GlobalOpd`, which `globalOpd_of_mem` gives from
`CorrWith` for the module's global names.

Every other atom is an F3 atom (`atomD3_of_opd4'`, from `ptrConstOkD`'s `opdPtrOkD`), so it is
`opd_eval3`'s case. `br`, `condBr` and `switch` read only integer atoms and are `TermF3`'s.

These are the code-level inputs of `RelF4.atTerm_step4` (case (e) of `blockLockF4_of_sim`).
Status: all proved.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr
open Equiv.Bridge (PtrMap TyRel ValRel MemMap)
open Equiv.Corr (ConstRel OpdRel TermRel PhiArgsRel PhiParamsRel codeSlots phiIds findBlock
  VPhis VBlock FnWit atomD3 tyD3 opdPtrOkD)
open Equiv.Sim.TermF4 (atomValT4 phiVals4)
open Equiv.Sim.InstrF4Mem (EvalsTo GlobalOpd)
open Equiv.Sim.LocalsLive4 (GlobalsLive4 GlobalPtr)
open LLVM2Lean.IR (Env Ctx Val Opd Term Block Func Module FnId Label Ret St termB leaveB M Who SemCfg
  CallTarget)
open FVM (Orc blockStep)

set_option autoImplicit false

namespace Equiv.Sim.TermF4Edge

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Fragment facts -/

section Frag
open Equiv.Corr

mutual
/-- An F4 atom with no pointer leaf is an F3 atom (`@g` and `null` are pointer leaves). -/
theorem atomD3_of_noPtrLeaf4 (gl : List global_id) : (e : exp dtyp) → atomD4 gl e = true →
    noPtrLeafD e = true → atomD3 e = true
  | EXP_Struct fs, h, hp | EXP_Array fs, h, hp | EXP_Vector fs, h, hp | EXP_Cstring fs, h, hp => by
    simp only [atomD4, noPtrLeafD, atomD3] at h hp ⊢; exact atomD3L_of_noPtrLeaf4 gl fs h hp
  | EXP_Zero_initializer, _, _ => rfl
  | EXP_Null, _, hp => by simp [noPtrLeafD] at hp
  | EXP_Ident (ID_Global _), _, hp => by simp [noPtrLeafD] at hp
  | e, h, hp => by
    cases e <;> first
      | (simp_all [atomD4, atomD3]; done)
      | (simp only [atomD4, atomD3, noPtrLeafD] at h hp ⊢; exact atomD3L_of_noPtrLeaf4 gl _ h hp)
      | (simp [noPtrLeafD] at hp; done)
      | (rename_i x; cases x <;> first | (simp [atomD3, atomD]; done) | (simp [noPtrLeafD] at hp))
termination_by e => sizeOf e
theorem atomD3L_of_noPtrLeaf4 (gl : List global_id) : (fs : List (dtyp × exp dtyp)) →
    atomD4L gl fs = true → noPtrLeafDL fs = true → atomD3L fs = true
  | [], _, _ => rfl
  | (t, e) :: r, h, hp => by
    simp only [atomD4L, noPtrLeafDL, atomD3L, Bool.and_eq_true] at h hp ⊢
    exact ⟨⟨h.1.1, atomD3_of_noPtrLeaf4 gl e h.1.2 hp.1.2⟩, atomD3L_of_noPtrLeaf4 gl r h.2 hp.2⟩
termination_by fs => sizeOf fs
end

/-- **An F4 operand other than `@g` is an F3 atom**, by `ptrConstOkD`'s `opdPtrOkD`: at `ptr` the
operand's constant is `null`, `zeroinitializer`, `undef`/`poison` or a global name; a local is an
F3 atom; a pointer-free constant has no pointer leaf. -/
theorem atomD3_of_opd4' {m : Module} {sc : Equiv.Corr.Scope} {gl : List global_id} {dt : dtyp}
    {e : exp dtyp} {o : Opd} (ha : atomD4 gl e = true)
    (hng : Equiv.Sim.LocalsLive4.isGlobalD e = false) (hP : opdPtrOkD (dt, e) = true)
    (hO : OpdRel m sc dt e o) : atomD3 e = true := by
  simp only [opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hP
  rcases hP with (hp | hp) | ⟨-, hn⟩
  · have hdt : dt = .DTYPE_Base .DTYPE_Pointer := by
      revert hp; unfold ptrD; split <;> simp_all
    subst hdt
    cases hO with
    | loc => simp [atomD3, atomD]
    | const hc => cases hc <;> simp_all [atomD3, atomD, Equiv.Sim.LocalsLive4.isGlobalD]
  · revert hp; unfold isLocalD; split <;> simp [atomD3, atomD]
  · exact atomD3_of_noPtrLeaf4 gl e ha hn

theorem mem_of_atomD4_glob {gl : List global_id} {g : global_id}
    (h : atomD4 gl (EXP_Ident (ID_Global g)) = true) : g ∈ gl := by
  simpa [atomD4] using h

theorem forall2_left {α β} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : Equiv.Corr.Forall2 R as bs) {a : α} (ha : a ∈ as) : ∃ b ∈ bs, R a b := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hr⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- A global name of the Vellvm module is a global variable of LLVM2Lean's (`CorrWith.globals`). -/
theorem global_of_mem {ws : List FnWit} {q : VProg} {m : Module}
    (hC : CorrWith ws q m) {g : raw_id} (hs : g ∈ globNamesD q) :
    ∃ (i : LLVM2Lean.IR.GlobalId) (gl : LLVM2Lean.IR.Global), m.globals[i]? = some gl ∧
      g = raw_id.Name (string.ofString gl.name) := by
  simp only [globNamesD, List.mem_map] at hs
  obtain ⟨vg, hvg, hid⟩ := hs
  obtain ⟨gl, hgl, hr⟩ := forall2_left hC.globals hvg
  obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.1 (Array.mem_toList_iff.1 hgl)
  exact ⟨i, gl, hi, hid ▸ hr.1⟩

/-- **`@g` names a global variable** (`InstrF4Mem.GlobalOpd`) for each global name of the module:
the module's names are distinct (`CorrWith`), so `ConstRel`'s `func` and `decl` cases are out. -/
theorem globalOpd_of_mem {ws : List FnWit} {q : VProg} {m : Module}
    (hC : CorrWith ws q m) {g : raw_id} (hs : g ∈ globNamesD q) :
    GlobalOpd m (EXP_Ident (ID_Global g)) := by
  intro _ c hc
  simp only [globNamesD, List.mem_map] at hs
  obtain ⟨vg, hvg, hid⟩ := hs
  obtain ⟨gl, hgl, hr⟩ := forall2_left hC.globals hvg
  have hgn := hr.1; rw [hid] at hgn; subst hgn
  have hs' : string.ofString gl.name = string.ofString gl.name := rfl
  have hnd := hC.2.2.2.2.2.2.1
  have hgm : gl.name ∈ m.globals.toList.map (·.name) := List.mem_map.2 ⟨gl, hgl, rfl⟩
  cases hc with
  | global _ _ => exact ⟨_, rfl⟩
  | @func _ f fn hf hn =>
    have heq : fn.name = gl.name := ofString_inj (hn.trans hs'.symm)
    have hfm : fn.name ∈ m.funcs.toList.map (·.name) :=
      List.mem_map.2 ⟨fn, Array.mem_toList_iff.2 (Array.mem_of_getElem? hf), rfl⟩
    rw [heq] at hfm
    rw [List.nodup_append] at hnd
    exact absurd rfl (hnd.2.2 _ (List.mem_append_left _ hgm) _ hfm)
  | @decl _ d dc hd hn _ =>
    have heq : dc.name = gl.name := ofString_inj (hn.trans hs'.symm)
    have hdm : dc.name ∈ m.decls.toList.map (·.name) :=
      List.mem_map.2 ⟨dc, Array.mem_toList_iff.2 (Array.mem_of_getElem? hd), rfl⟩
    rw [heq] at hdm
    rw [List.nodup_append, List.nodup_append] at hnd
    exact absurd rfl (hnd.1.2.2 _ hgm _ hdm)

/-- **A global's value in `genv`** (`GlobalsLive4`): a global name of the module is bound to a
`GlobalPtr`. -/
theorem genv_global {ws : List FnWit} {q : VProg} {m : Module} (hC : CorrWith ws q m)
    {μ : MemMap} {genv : Vellvm.Semantics.Handlers.Global.global_env} {s : St}
    (hG : GlobalsLive4 μ m genv s) {g : raw_id} (hs : g ∈ globNamesD q) :
    ∃ pv, Maps.lookup g genv = some (DVALUE_Base (DVALUE_Pointer pv)) ∧ GlobalPtr μ s.mem pv := by
  obtain ⟨i, gl, hi, rfl⟩ := global_of_mem hC hs
  obtain ⟨pv, pl, hv, -, -, hP⟩ := hG i gl hi
  exact ⟨pv, hv, hP⟩

end Frag

/-! ## Operands and φ-values -/

section Phi
variable [Who]

/-- `os` evaluate to `ws` at `o`/`s` under every continuation (`EvalsTo` for `Opd.evalList`). -/
def EvalsToL (ρ : Env) (os : List Opd) (o : Orc) (s : St) (ws : List Val) : Prop :=
  ∀ {β : Type} (k : List Val → M β), ((Opd.evalList ρ os : M (List Val)) >>= k).run o s = (k ws).run o s

/-- **F4 operands** (`TermF3.opd_eval3` with `@g`). -/
theorem opd_eval4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {genv : Vellvm.Semantics.Handlers.Global.global_env} {s : St} {o : Orc}
    {gl : List global_id} {dt : dtyp} {e : exp dtyp} {op : Opd}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : OpdRel m sc dt e op) (ha : Equiv.Corr.atomD4 gl e = true)
    (hty : tyD3 dt = true) (hP : opdPtrOkD (dt, e) = true) (hG : GlobalsLive4 μ m genv s)
    (hGl : ∀ g ∈ gl, GlobalOpd m (EXP_Ident (ID_Global g))) :
    ∃ (dv : dvalue) (w : Val), atomValT4 l genv (some dt) e = some dv ∧ EvalsTo ρ op o s w ∧
      (∀ t, TyRel dt t → Opd.HasTy m Γ op t → ValRel μ.ι dt dv w) ∧
      ((∀ u ∈ ρ.toList, Equiv.Whole.RelF3.valNoprov u = false) →
        Equiv.Whole.RelF3.valNoprov w = false) := by
  by_cases hg : ∃ g, e = EXP_Ident (ID_Global g)
  · obtain ⟨g, rfl⟩ := hg
    have hgo := hGl g (mem_of_atomD4_glob ha)
    cases hO with
    | const hc =>
      have hdt : dt = .DTYPE_Base .DTYPE_Pointer := by cases hc <;> rfl
      subst hdt
      cases hc with
      | func hf hn => obtain ⟨_, hg⟩ := hgo rfl _ (.func hf hn); cases hg
      | decl hd hn hi => obtain ⟨_, hg⟩ := hgo rfl _ (.decl hd hn hi); cases hg
      | global hgi hn =>
        rename_i i' gl'
        subst hn
        obtain ⟨pv, pl, hv, hpl, hr, -⟩ := hG i' gl' hgi
        exact ⟨_, _, hv, Equiv.Sim.InstrF4Mem.run_eval_global ρ i' pl o s hpl,
          fun _ _ _ => ValRel.ptr _ _ hr, fun _ => rfl⟩
  · have hng : Equiv.Sim.LocalsLive4.isGlobalD e = false := by
      cases e <;> try rfl
      rename_i i; cases i <;> try rfl
      exact absurd ⟨_, rfl⟩ hg
    have ha3 := atomD3_of_opd4' ha hng hP hO
    obtain ⟨dv, w, h1, h2, h3, h4⟩ := Equiv.Sim.TermF3.opd_eval3 hE hO ha3 hty
    exact ⟨dv, w, Equiv.Sim.TermF4.atomValT4_of_atomValT3 l genv _ e dv h1,
      EvalsTo.of_pure h2, h3, h4⟩

/-- **φ-values across a jump, F4** (`TermF3.phis_sim3` with `phiOkD4` and `phiVals4`). -/
theorem phis_sim4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {genv : Vellvm.Semantics.Handlers.Global.global_env} {s : St} {o : Orc}
    {gl : List global_id} {src : block_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hG : GlobalsLive4 μ m genv s)
    (hGl : ∀ g ∈ gl, GlobalOpd m (EXP_Ident (ID_Global g))) :
    ∀ {phis : VPhis} {os : List Opd}, PhiArgsRel m sc src phis os →
    phis.all (fun p => Equiv.Corr.phiOkD4 gl p.1.2) = true →
    (∀ x fm t args md, ((x, Phi fm t args), md) ∈ phis → ∀ a ∈ args, opdPtrOkD (t, a.2) = true) →
    ∃ (vs : List (local_id × dvalue)) (ws : List Val),
      phiVals4 l genv src phis = some vs ∧ EvalsToL ρ os o s ws ∧
      vs.map Prod.fst = phiIds phis ∧ ws.length = os.length ∧ os.length = phis.length ∧
      ((∀ u ∈ ρ.toList, Equiv.Whole.RelF3.valNoprov u = false) →
        ∀ u ∈ ws, Equiv.Whole.RelF3.valNoprov u = false) ∧
      (∀ (ts : List LLVM2Lean.IR.Ty), PhiParamsRel phis ts →
        (∀ p ∈ os.zip ts, Opd.HasTy m Γ p.1 p.2) →
        ∀ (i : Nat) (x : local_id) (v : dvalue) (w : Val) (t : LLVM2Lean.IR.Ty),
          vs[i]? = some (x, v) → ws[i]? = some w → ts[i]? = some t →
          ∃ dt, TyRel dt t ∧ ValRel μ.ι dt v w) ∧
      (∀ (i : Nat) (x : local_id) fm (dt : dtyp) args md (y : local_id),
        phis[i]? = some ((x, Phi fm dt args), md) →
        Vellvm.Utils.Assoc.assoc src args = some (EXP_Ident (ID_Local y)) →
        ∃ lvl : Nat, sc[lvl]? = some (some y) ∧ ws[i]? = ρ[lvl]?)
  | _, _, .nil, _, _ => ⟨[], [], rfl, fun k => by simp [Opd.evalList], rfl, rfl, rfl,
      fun _ _ h => by simp at h, fun _ _ _ i => by simp, fun i _ _ _ _ _ _ h => by simp at h⟩
  | _, _, @PhiArgsRel.cons _ _ _ x fm dt ins md e o rest os has ho _ hr, hF, hP => by
    simp only [List.all_cons, Bool.and_eq_true] at hF
    obtain ⟨hF1, hFr⟩ := hF
    simp only [Equiv.Corr.phiOkD4, Bool.and_eq_true, List.all_eq_true] at hF1
    obtain ⟨⟨-, hd⟩, hall⟩ := hF1
    obtain ⟨⟨b, e'⟩, hm, rfl⟩ := List.mem_map.1 (Equiv.Corr.assoc_mem has)
    have ha : Equiv.Corr.atomD4 gl e' = true := hall _ hm
    have hp : opdPtrOkD (dt, e') = true := hP x fm dt ins md List.mem_cons_self _ hm
    obtain ⟨dv, w, h1, h2, h3, h4⟩ := opd_eval4 hE ho ha hd hp hG hGl
    obtain ⟨vs, ws, g1, g2, g3, g4, g5, g7, g6, g8⟩ :=
      phis_sim4 hE hG hGl hr hFr (fun x fm t args md hm => hP x fm t args md (List.mem_cons_of_mem _ hm))
    refine ⟨(x, dv) :: vs, w :: ws, ?_, ?_, ?_, by simp [g4], by simp [g5],
      fun hN u hu => ?_, ?_, ?_⟩
    · simp [phiVals4, has, h1, g1]
    · intro β k
      simp only [Opd.evalList, List.mapM_cons, bind_assoc] at g2 ⊢
      rw [h2]
      simp only [pure_bind]
      exact g2 (fun vs => k (w :: vs))
    · simp [phiIds, g3]
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact h4 hN
      · exact g7 hN u hu
    · intro ts hts hty i y v w' t hv hw ht
      cases hts with
      | @cons _ dt' _ _ t0 _ ts' htr hts' =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hv hw ht
        obtain ⟨-, rfl⟩ := hv; subst hw; subst ht
        exact ⟨dt, htr, h3 _ htr (hty (o, t0) (by simp))⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hv hw ht
        exact g6 ts' hts' (fun p hp => hty p (by simp [hp])) i y v w' t hv hw ht
    · intro i y fm' dt' args' md' z hi hz
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, phi.Phi.injEq] at hi
        obtain ⟨⟨-, -, -, rfl⟩, -⟩ := hi
        rw [has] at hz; cases hz
        cases ho with
        | @loc _ lvl hx =>
          obtain ⟨-, w0, -, -, hρ, -⟩ := hE.2.2 lvl z hx
          have hev := h2 (fun v => (pure v : M Val))
          rw [LLVM2Lean.IR.Opd.eval_loc hρ, pure_bind] at hev
          simp only [FVM.SemM.run_pure, FVM.T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hev
          exact ⟨lvl, hx, by rw [hρ, hev.2.1]; rfl⟩
        | const hc => cases hc
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi ⊢
        exact g8 i y fm' dt' args' md' z hi hz

end Phi

section Term
variable [Who] {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}

/-- **Where a jump's environment comes from**: `ρ'` is `Env.jump ρ inherit ws`, one pushed value
per φ, and a φ whose incoming value from `src` is a local `%y` pushes `%y`'s slot of `ρ` (used to
carry per-local invariants such as `RelF4.RootsF4` across a jump). -/
def JumpSrc (sc : Equiv.Corr.Scope) (ρ : Env) (src : block_id) (inherit : Nat) (phis : VPhis)
    (ρ' : Env) : Prop :=
  ∃ ws : List Val, ρ' = Env.jump ρ inherit ws ∧ ws.length = phis.length ∧
    ∀ (i : Nat) (x : local_id) fm (dt : dtyp) args md (y : local_id),
      phis[i]? = some ((x, Phi fm dt args), md) →
      Vellvm.Utils.Assoc.assoc src args = some (EXP_Ident (ID_Local y)) →
      ∃ lvl : Nat, sc[lvl]? = some (some y) ∧ ws[i]? = ρ[lvl]?

/-- **A jump, F4** (`TermF3.jump_sim3` with `phiOkD4` and `phiVals4`). -/
theorem jump_sim4 {μ : MemMap} {fn : Func} {bs : List VBlock} {w : FnWit}
    {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id} {src tgt : block_id}
    {j : LLVM2Lean.IR.Jump} {lb : Label}
    (hE : EnvRel μ.ι sc Γ l ρ) (hJ : Equiv.Corr.JumpRel m bs w sc src tgt j)
    (hφ : ∀ vb ∈ bs, vb.blk_phis.all (fun p => Equiv.Corr.phiOkD4 gl p.1.2) = true)
    (hφP : ∀ vb ∈ bs, ∀ x fm t args md, ((x, Phi fm t args), md) ∈ vb.blk_phis →
      ∀ a ∈ args, opdPtrOkD (t, a.2) = true)
    (hGl : ∀ g ∈ gl, GlobalOpd m (EXP_Ident (ID_Global g)))
    (hw : LLVM2Lean.IR.Edge.wf m fn lb ⟨Γ, [], false, j⟩ = .ok ()) (o : Orc) (s : St)
    (hG : GlobalsLive4 μ m genv s) :
    ∃ (vb : VBlock) (tb : Block) (vs : List (local_id × dvalue)) (ρ' : Env),
      findBlock tgt bs = some vb ∧ w.labels[j.target]? = some tgt ∧ fn.blocks[j.target]? = some tb ∧
      (blockStep (LLVM2Lean.IR.jumpB fn ρ [] [] j : LLVM2Lean.IR.BMl Ret)).run o s =
        .ret [] (.ok (.inl (j.target, ρ')), s) ∧
      phiVals4 l genv src vb.blk_phis = some vs ∧
      (PhiParamsRel vb.blk_phis tb.params →
        ((sc.take tb.inherit).filterMap id ++ phiIds vb.blk_phis).Nodup →
        EnvRel μ.ι (sc.take tb.inherit ++ (phiIds vb.blk_phis).map some)
          (Γ.take tb.inherit ++ tb.params.toArray) (addAll l vs) ρ') ∧
      ((∀ u ∈ ρ.toList, Equiv.Whole.RelF3.valNoprov u = false) →
        ∀ u ∈ ρ'.toList, Equiv.Whole.RelF3.valNoprov u = false) ∧
      JumpSrc sc ρ src tb.inherit vb.blk_phis ρ' := by
  obtain ⟨-, hlab, vb, hfind, hpa⟩ := hJ
  obtain ⟨tb, htb, -, hlen, -, hty, -⟩ := LLVM2Lean.IR.Edge.wf_ok hw
  simp only [List.length_nil, Nat.zero_add, List.drop_zero] at hlen hty
  have hvb : vb ∈ bs := List.mem_of_find?_eq_some hfind
  obtain ⟨vs, ws, g1, g2, g3, g4, g5, g7, g6, g8⟩ :=
    phis_sim4 (o := o) hE hG hGl hpa (hφ vb hvb) (hφP vb hvb)
  refine ⟨vb, tb, vs, Env.jump ρ tb.inherit ws, hfind, hlab, htb, ?_, g1, fun hpp hN => ?_,
    fun hN u hu => ?_, ⟨ws, rfl, by omega, g8⟩⟩
  · simp only [LLVM2Lean.IR.jumpB, FVM.blockStep_lift_bind, LLVM2Lean.IR.block?_of htb, pure_bind]
    have : ρ ++ ([] : List Val).toArray = ρ := by simp
    rw [this, g2]
    simp [FVM.blockStep_jump]
  · have hvl : vs.length = vb.blk_phis.length := by
      rw [← List.length_map (f := Prod.fst), g3]; simp [phiIds]
    exact Equiv.Sim.Term.EnvRel.jump hE tb.inherit _ tb.params vs ws g3 (by omega)
      (by rw [Equiv.Sim.Term.PhiParamsRel.length hpp]; omega) (g6 tb.params hpp hty) hN
  · simp only [Env.jump, Array.toList_append, List.mem_append] at hu
    rcases hu with hu | hu
    · simp only [Array.toList_extract, List.drop_zero] at hu
      exact hN u (List.mem_of_mem_take hu)
    · exact g7 hN u (by simpa using hu)

omit [Who] in
/-- `TermF3.VRun_term_ret3` for `atomValT4`. -/
theorem VRun_term_ret4 {R O : Type} (r : Runner R O) (iid : instr_id) (dt : dtyp) (op : exp dtyp)
    (md : List (metadata dtyp)) (k : block_id ⊕ dvalue → CFGtop R) (s : FusedS) (v : dvalue)
    (h : atomValT4 (locals s) (globals s) (some dt) op = some v) :
    TauTo (r.run (ITree.bind (denote_terminator ((iid, TERM_Ret (dt, op)), md)) k) s) (r.run (k (.inr v)) s) := by
  simp only [denote_terminator, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  exact Equiv.Sim.TermF4.VRun_atomT4 r _ _ _ s v h

/-- **Terminators, F4** (`TermF3.term_sim_edge3` with `termOkD4`, `phiOkD4` and `phiVals4`): `ret`
of an F4 typed atom (`@g` included), `ret void`, UB, or a jump along a well-formed edge. Vellvm's
`ret` reads `genv` (`globals st = genv`). -/
theorem term_sim_edge4 {μ : MemMap} {bs : List VBlock} {w : FnWit} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {gl : List global_id} {src : block_id} {iid : instr_id} {md : List (metadata dtyp)}
    {vt : terminator dtyp} {t : Term} {lb : Label}
    (hE : EnvRel μ.ι sc Γ l ρ) (hT : TermRel m bs w sc src fn.ty.ret vt t)
    (hF : Equiv.Corr.termOkD4 gl vt = true)
    (hFP : (Equiv.Corr.termOpdsD vt).all opdPtrOkD = true)
    (hφ : ∀ vb ∈ bs, vb.blk_phis.all (fun p => Equiv.Corr.phiOkD4 gl p.1.2) = true)
    (hφP : ∀ vb ∈ bs, ∀ x fm t args md, ((x, Phi fm t args), md) ∈ vb.blk_phis →
      ∀ a ∈ args, opdPtrOkD (t, a.2) = true)
    (hGl : ∀ g ∈ gl, GlobalOpd m (EXP_Ident (ID_Global g)))
    (hra : fn.retAttrs = {})
    (hw : LLVM2Lean.IR.Term.wf m fn lb Γ t = .ok ()) (o : Orc) (s : St)
    (hG : GlobalsLive4 μ m genv s)
    (hA : ∀ p q, Equiv.Bridge.PtrRel μ.ι p q → (q.addr? s.mem).isSome = true) :
    (∃ (dt : dtyp) (v : dvalue) (x : Val), TyRel dt fn.ty.ret ∧ ValRel μ.ι dt v x ∧
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        locals st = l → globals st = genv →
        TauTo (r.run (ITree.bind (denote_terminator ((iid, vt), md)) k) st) (r.run (k (.inr v)) st)) ∧
      (blockStep (termB cfg m call f fn ρ t)).run o s = (blockStep (leaveB fn ρ (.ret x))).run o s) ∨
    (vt = TERM_Ret_void ∧ fn.ty.ret = .void ∧
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        TauTo (r.run (ITree.bind (denote_terminator ((iid, vt), md)) k) st)
          (r.run (k (.inr Vellvm.Semantics.Denotation.NONE)) st)) ∧
      t = .ret none) ∨
    (∃ (msg : string) (why : String),
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        locals st = l →
        TauTo (r.run (ITree.bind (denote_terminator ((iid, vt), md)) k) st) (raiseUB msg)) ∧
      (blockStep (termB cfg m call f fn ρ t)).run o s = .ret [] (.error (.ub why), s)) ∨
    (∃ (tgt : block_id) (vb : VBlock) (j : LLVM2Lean.IR.Jump) (tb : Block)
        (vs : List (local_id × dvalue)) (ρ' : Env),
      findBlock tgt bs = some vb ∧ w.labels[j.target]? = some tgt ∧ fn.blocks[j.target]? = some tb ∧
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        locals st = l →
        TauTo (r.run (ITree.bind (denote_terminator ((iid, vt), md)) k) st)
          (r.run (k (.inl tgt)) st)) ∧
      (blockStep (termB cfg m call f fn ρ t)).run o s = .ret [] (.ok (.inl (j.target, ρ')), s) ∧
      phiVals4 l genv src vb.blk_phis = some vs ∧
      (PhiParamsRel vb.blk_phis tb.params →
        ((sc.take tb.inherit).filterMap id ++ phiIds vb.blk_phis).Nodup →
        EnvRel μ.ι (sc.take tb.inherit ++ (phiIds vb.blk_phis).map some)
          (Γ.take tb.inherit ++ tb.params.toArray) (addAll l vs) ρ') ∧
      ((∀ u ∈ ρ.toList, Equiv.Whole.RelF3.valNoprov u = false) →
        ∀ u ∈ ρ'.toList, Equiv.Whole.RelF3.valNoprov u = false) ∧
      LLVM2Lean.IR.Edge.wf m fn lb ⟨Γ, [], false, j⟩ = .ok () ∧
      JumpSrc sc ρ src tb.inherit vb.blk_phis ρ') := by
  simp only [LLVM2Lean.IR.Term.wf, FVM.FrontendKit.Check.bind_eq_ok,
    LLVM2Lean.IR.Opd.checkAll_eq_ok, FVM.FrontendKit.Check.allOk_eq_ok] at hw
  obtain ⟨hops, -, hedges⟩ := hw
  cases hT with
  | @ret dt e op hty hO =>
    simp only [Equiv.Corr.termOkD4, Equiv.Corr.tatomD4, Bool.and_eq_true] at hF
    have hp : opdPtrOkD (dt, e) = true := by
      simpa [Equiv.Corr.termOpdsD] using hFP
    obtain ⟨dv, w', hav, hev, hrel, -⟩ := opd_eval4 (o := o) hE hO hF.2 hF.1 hp hG hGl
    have hv := hrel fn.ty.ret hty (hops (op, fn.ty.ret) (by simp [LLVM2Lean.IR.Term.opdTys]))
    refine .inl ⟨_, dv, w', hty, hv, fun r k st hst hgs => VRun_term_ret4 r iid _ e md k st dv
      (by rw [hst, hgs]; exact hav), ?_⟩
    have hca := Equiv.Sim.TermF3.checkAttrs_run_tyD3 hv hF.1 s!"return value of @{fn.name}" o s hA
    simp only [termB, FVM.blockStep_lift_bind, bind_assoc, hra]
    rw [hev]
    rw [FVM.SemM.run_bind, hca]
    simp only [FVM.T.ret_bind, FVM.T.prepend_nil]
  | retVoid h =>
    exact .inr (.inl ⟨rfl, h, fun r k st => .of_eq (VRun_term_ret_void r iid md k st), rfl⟩)
  | unreachable =>
    exact .inr (.inr (.inl ⟨_, "unreachable", fun r k st _ => .of_eq (Equiv.Sim.Term.VRun_term_unreachable' r iid md k st),
      Equiv.Sim.L.blockStep_unreachable ρ s⟩))
  | @br tgt j hJ =>
    have he := hedges ⟨Γ, [], false, j⟩ (by simp [LLVM2Lean.IR.Term.edges])
    obtain ⟨vb, tb, vs, ρ', h1, h2, h3, h4, h5, h6, h7, h8⟩ := jump_sim4 hE hJ hφ hφP hGl he o s hG
    exact .inr (.inr (.inr ⟨tgt, vb, j, tb, vs, ρ', h1, h2, h3,
      fun r k st _ => .of_eq (VRun_term_br1 r iid tgt md k st), by simpa [termB] using h4, h5, h6, h7, he, h8⟩))
  | @condBr e c b1 b2 j1 j2 hO hJ1 hJ2 =>
    simp only [Equiv.Corr.termOkD4, Equiv.Corr.termOkD, Bool.and_eq_true] at hF
    obtain ⟨dv, w', hav, hev, hrel⟩ := Equiv.Sim.Term.opd_eval hE hO hF.2
    have hv := hrel (.int 1) (TyRel.int .xH) (hops (c, .int 1) (by simp [LLVM2Lean.IR.Term.opdTys]))
    rcases Equiv.Sim.Term.ValRel.int_cases hv with ⟨x, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨b, hb⟩ : ∃ b : BitVec 1, Equiv.Bridge.Int.toBV .xH x = b := ⟨_, rfl⟩
      have heq : Vellvm.Semantics.VellvmIntegers.equ x Vellvm.Semantics.VellvmIntegers.one = true ↔
          b = 1#1 := by
        show Vellvm.Numeric.Integers.eq _ x (Vellvm.Numeric.Integers.one _) = true ↔ _
        rw [Equiv.Bridge.Int.eq_bits, Equiv.Bridge.Int.toBV_one, hb]; exact beq_iff_eq
      have hV := fun {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS)
          (hst : locals st = l) => VRun_term_br r iid _ e b1 b2 md k st x (hst ▸ hav)
      have hL : (blockStep (termB cfg m call f fn ρ (.condBr c j1 j2))).run o s =
          (blockStep (if b = 1#1 then LLVM2Lean.IR.jumpB fn ρ [] [] j1
            else LLVM2Lean.IR.jumpB fn ρ [] [] j2 : LLVM2Lean.IR.BMl Ret)).run o s := by
        simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
        erw [Equiv.Sim.Term.asCond_val]; rw [hb]; simp only [pure_bind, beq_iff_eq]
      by_cases hc : b = 1#1
      · have he := hedges ⟨Γ, [], false, j1⟩ (by simp [LLVM2Lean.IR.Term.edges])
        obtain ⟨vb, tb, vs, ρ', h1, h2, h3, h4, h5, h6, h7, h8⟩ := jump_sim4 hE hJ1 hφ hφP hGl he o s hG
        refine .inr (.inr (.inr ⟨b1, vb, j1, tb, vs, ρ', h1, h2, h3, fun r k st hst => ?_, ?_, h5, h6, h7, he, h8⟩))
        · have := hV r k st hst
          split at this
          · exact this
          · rename_i h; exact absurd (heq.2 hc) h
        · rw [hL, if_pos hc]; exact h4
      · have he := hedges ⟨Γ, [], false, j2⟩ (by simp [LLVM2Lean.IR.Term.edges])
        obtain ⟨vb, tb, vs, ρ', h1, h2, h3, h4, h5, h6, h7, h8⟩ := jump_sim4 hE hJ2 hφ hφP hGl he o s hG
        refine .inr (.inr (.inr ⟨b2, vb, j2, tb, vs, ρ', h1, h2, h3, fun r k st hst => ?_, ?_, h5, h6, h7, he, h8⟩))
        · have := hV r k st hst
          split at this
          · rename_i h; exact absurd (heq.1 h) hc
          · exact this
        · rw [hL, if_neg hc]; exact h4
    · refine .inr (.inr (.inl ⟨_, "br on poison",
        fun r k st hst => Equiv.Sim.Term.VRun_term_br_poison' r iid _ e b1 b2 md k st (hst ▸ hav), ?_⟩))
      simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
      erw [Equiv.Sim.Term.asCond_poison]; rfl
  | @switch sz e c dflt jd brs cs hO hJd hC =>
    simp only [Equiv.Corr.termOkD4, Equiv.Corr.termOkD, Equiv.Corr.intAtomD, Bool.and_eq_true] at hF
    obtain ⟨dv, w', hav, hev, hrel⟩ := Equiv.Sim.Term.opd_eval hE hO hF.2
    have hv := hrel (.int sz.toNat) (TyRel.int sz)
      (hops (c, .int sz.toNat) (by simp [LLVM2Lean.IR.Term.opdTys]))
    rcases Equiv.Sim.Term.ValRel.int_cases hv with ⟨x, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hL : ∀ (jj : LLVM2Lean.IR.Jump),
          (cs.find? (fun p => p.1 == Equiv.Bridge.Int.toBV sz x) = none ∧ jj = jd) ∨
          (∃ p, cs.find? (fun p => p.1 == Equiv.Bridge.Int.toBV sz x) = some p ∧ jj = p.2) →
          (blockStep (termB cfg m call f fn ρ (.switch sz.toNat c jd cs))).run o s =
            (blockStep (LLVM2Lean.IR.jumpB fn ρ [] [] jj : LLVM2Lean.IR.BMl Ret)).run o s := by
        intro jj hjj
        simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
        erw [Equiv.Sim.Term.asCond_val]; simp only [pure_bind]
        rcases hjj with ⟨hn, rfl⟩ | ⟨p, hs, rfl⟩
        · rw [hn]
        · rw [hs]
      have hV := fun {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS)
          (hst : locals st = l) (b : block_id)
          (hb : switchTarget (DVALUE_Base (DVALUE_I sz x)) dflt brs = raise_ret b) =>
        VRun_term_switch r iid _ e dflt brs md k st _ b (hst ▸ hav) rfl hb
      rcases Equiv.Sim.Term.cases_sim x hC dflt with ⟨h1, h2⟩ | ⟨tgt, p, h1, hp, h2, hJ⟩
      · have he := hedges ⟨Γ, [], false, jd⟩ (by simp [LLVM2Lean.IR.Term.edges])
        obtain ⟨vb, tb, vs, ρ', g1, g2, g3, g4, g5, g6, g7, g8⟩ := jump_sim4 hE hJd hφ hφP hGl he o s hG
        exact .inr (.inr (.inr ⟨dflt, vb, jd, tb, vs, ρ', g1, g2, g3, fun r k st hst => hV r k st hst _ h2,
          by rw [hL jd (.inl ⟨h1, rfl⟩)]; exact g4, g5, g6, g7, he, g8⟩))
      · have he := hedges ⟨Γ, [], false, p.2⟩ (by simp [LLVM2Lean.IR.Term.edges]; exact .inr ⟨p.1, hp⟩)
        obtain ⟨vb, tb, vs, ρ', g1, g2, g3, g4, g5, g6, g7, g8⟩ := jump_sim4 hE hJ hφ hφP hGl he o s hG
        exact .inr (.inr (.inr ⟨tgt, vb, p.2, tb, vs, ρ', g1, g2, g3, fun r k st hst => hV r k st hst _ h2,
          by rw [hL p.2 (.inr ⟨p, h1, rfl⟩)]; exact g4, g5, g6, g7, he, g8⟩))
    · refine .inr (.inr (.inl ⟨_, "switch on poison",
        fun r k st hst => Equiv.Sim.Term.VRun_term_switch_poison' r iid _ e dflt brs md k st (hst ▸ hav), ?_⟩))
      simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
      erw [Equiv.Sim.Term.asCond_poison]; rfl

end Term

end Equiv.Sim.TermF4Edge
