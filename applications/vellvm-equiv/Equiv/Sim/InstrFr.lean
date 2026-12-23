import Equiv.Sim.Instr
import Equiv.Sim.VFreeze

/-!
# Straight-line F0fr code: `code_sim` with `freeze`, at `Orc.zero`

`Instr.code_sim` covers F0 code (no `freeze`, any oracle, no state change). F0fr adds
`%x = freeze iN a`, and the two sides differ there only in how the choice is made:

* Vellvm's `freeze` of `poison` raises a `Draw` event, which the interpreter answers with the
  type's default value (`VFreeze.VRun_draw`). `Runner` says nothing of `Draw`, so the Vellvm side
  holds for runners with the **draw law** (`DrawLaw`, the law of `handle_draw`).
* LLVM2Lean's `freeze` consumes one internal choice (`freezeVal`), which `Orc.zero` answers with 0
  (`Ops.freeze_agree_zero`, used through `Instr.freeze_sim`). It bumps the choice counter, so the
  state after the code is `s.setTicks tk` for some counters `tk`, not `s`.

`code_sim_fr` is `code_sim` with these two changes, at `Orc.zero` only. Its Vellvm conclusion is
the runner statement itself (as `code_sim`'s undefined-behaviour case is) rather than
`codeLocals`, which has no `freeze` case.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.VFreeze Equiv.Sim.Instr
open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Ops (ResultRel RetsTo vfreeze runMG)
open Equiv.Corr (OpdRel ExpInstRel CodeRel TermRel codeSlots atomD opOkD instrOkD)
open LLVM2Lean.IR (Env Ctx Val Opd Inst Term Block Func Module FnId Label Ret Outcome MG LHeap Who
  SemCfg CallTarget M St instsB termB)
open FVM (Orc blockStep)

set_option autoImplicit false

namespace Equiv.Sim.InstrFr

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Vellvm: `freeze` under a runner with the draw law -/

/-- **The draw law** of a runner: a `Draw dt` event goes on, after `Tau`s, with the type's default
value, as Vellvm's `handle_draw` answers it. -/
def DrawLaw {T O : Type} (r : Runner T O) : Prop :=
  ∀ (dt : dtyp) (k : dvalue → CFGtop T) (s : FusedS) (v : dvalue),
    default_dvalue_of_dtyp dt = Vellvm.Semantics.EOU.raise_ret v →
    TauTo (r.run (Vis (drawE dt) k) s) (r.run (k v) s)

theorem denote_exp'_freeze (dt : dtyp) (a : exp dtyp) :
    denote_exp' none (OP_Freeze (dt, a)) =
      ITree.bind (denote_exp' (some dt) a) (fun v =>
        withCall (Vellvm.Semantics.Operations.Freeze.freeze dt v)) := by
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind]

theorem default_int (sz : positive) :
    default_dvalue_of_dtyp (.DTYPE_Base (.DTYPE_I sz)) =
      raise_ret (.DVALUE_Base (Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp_i sz)) := by
  rw [default_dvalue_of_dtyp]; rfl

/-- **`%x = freeze iN a`** under a runner with the draw law: the atom's value `dv` (an integer
or `poison`, as `ValRel` at `iN` allows) frozen as `vfreeze` does (`RetsTo`), then written. -/
theorem VRun_freeze {R O : Type} (r : Runner R O) (hD : DrawLaw r) (x : raw_id) (sz : positive)
    (a : exp dtyp) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R) (s : FusedS)
    {ι : PtrMap} {dv rv : dvalue} {w : Val}
    (hv : atomVal (locals s) (some (.DTYPE_Base (.DTYPE_I sz))) a = some dv)
    (hrel : ValRel ι (.DTYPE_Base (.DTYPE_I sz)) dv w)
    (hr : RetsTo (vfreeze (.DTYPE_Base (.DTYPE_I sz)) dv) rv) :
    TauTo (r.run (ITree.bind (denote_instr ((IId x, INSTR_Op (OP_Freeze (.DTYPE_Base (.DTYPE_I sz), a))), md) va) k) s)
      (r.run (k ()) (withLocals s (Maps.add x rv (locals s)))) := by
  rw [denote_instr_op, denote_exp'_freeze]
  simp only [bind_bind]
  refine (VRun_atom r _ a _ s dv hv).trans ?_
  cases hrel with
  | int _ i =>
    have hrv := Equiv.Ops.RetsTo.unique hr ⟨0, Equiv.Ops.vfreeze_nonpoison _ _ nofun nofun⟩
    subst hrv
    have : (withCall (Vellvm.Semantics.Operations.Freeze.freeze (.DTYPE_Base (.DTYPE_I sz))
        (.DVALUE_Base (.DVALUE_I sz i))) : CFGtop dvalue) = Ret (.DVALUE_Base (.DVALUE_I sz i)) := by
      simp only [Vellvm.Semantics.Operations.Freeze.freeze, Vellvm.Semantics.Operations.Freeze.freeze.freeze_h,
        Vellvm.Semantics.Operations.Freeze.freeze_base, withCall]
      show translate _ (ITree.map _ (Ret _)) = _
      simp
    rw [this, bind_ret_l, lwrite_eq, bind_vis]
    refine (r.write _ _ _ s).trans (.of_eq ?_)
    simp only [bind_ret_l]
  | poison _ t ht =>
    have hrv := Equiv.Ops.RetsTo.unique hr ⟨1, Equiv.Ops.vfreeze_poison _ _ (default_int sz)⟩
    subst hrv
    have : (withCall (Vellvm.Semantics.Operations.Freeze.freeze (.DTYPE_Base (.DTYPE_I sz))
        (.DVALUE_Base .DVALUE_Poison)) : CFGtop dvalue) = Vis (drawE (.DTYPE_Base (.DTYPE_I sz))) Ret := by
      rw [← withCall_draw]
      simp only [Vellvm.Semantics.Operations.Freeze.freeze, Vellvm.Semantics.Operations.Freeze.freeze.freeze_h,
        Vellvm.Semantics.Operations.Freeze.freeze_base]
    rw [this, bind_vis]
    refine (hD _ _ s _ (default_int sz)).trans ?_
    rw [bind_ret_l, lwrite_eq, bind_vis]
    refine (r.write _ _ _ s).trans (.of_eq ?_)
    simp only [bind_ret_l]

/-! ## The fragment: an F0fr operation is F0's or a `freeze` -/

theorem opOkD_fr {e : exp dtyp} (h : opOkD true e = true) :
    opOkD false e = true ∨ ∃ dt a, e = OP_Freeze (dt, a) := by
  unfold opOkD at h ⊢
  split at h <;> simp_all <;> exact ⟨_, _, rfl⟩

/-! ## LLVM2Lean: `freeze` at `Orc.zero` -/

section Block
variable [Who] {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}

/-- **`%x = freeze iN a`, both sides' values**: the atom's value `dv` and LLVM2Lean's `w`, Vellvm's
frozen `rv` and LLVM2Lean's `x'` at `Orc.zero`, related; LLVM2Lean's block step consumes one
internal choice (`HasTicks.bump s .int`). -/
theorem freeze_step {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {sz : positive} {e : exp dtyp} {t : LLVM2Lean.IR.Ty} {a : Opd} (lb : Label) (tm : Term)
    (is : List Inst) (hE : EnvRel ι sc Γ l ρ)
    (ht : TyRel (.DTYPE_Base (.DTYPE_I sz)) t) (ho : OpdRel m sc (.DTYPE_Base (.DTYPE_I sz)) e a)
    (ha : atomD e = true) (hw : LLVM2Lean.IR.Inst.wf m Γ (.freeze t a) = .ok ()) (s : St) :
    ∃ (dv : dvalue) (w : Val) (rv : dvalue) (x' : Val),
      atomVal l (some (.DTYPE_Base (.DTYPE_I sz))) e = some dv ∧
      ValRel ι (.DTYPE_Base (.DTYPE_I sz)) dv w ∧
      RetsTo (vfreeze (.DTYPE_Base (.DTYPE_I sz)) dv) rv ∧
      ValRel ι (.DTYPE_Base (.DTYPE_I sz)) rv x' ∧
      (blockStep (instsB cfg m call f fn lb tm ρ (.freeze t a :: is))).run Orc.zero s =
        (blockStep (instsB cfg m call f fn lb tm (ρ.push x') is)).run Orc.zero
          (FVM.HasTicks.bump s .int) := by
  obtain ⟨hops, -⟩ := Inst.wf_ok hw
  cases ht
  have hc := hops (a, .int sz.toNat) (by simp [LLVM2Lean.IR.Inst.opdTys])
  obtain ⟨dv, w, hv, he, hr⟩ := opd_sim (H := LLVM2Lean.IR.Mem) hE ho ha (TyRel.int sz) hc
  obtain ⟨rv, x', hrt, hrun, hrel⟩ := Equiv.Ops.freeze_agree_zero ι (.int sz) hr s
  obtain ⟨p, rfl⟩ := ValRel.int_shape hr
  have hex : ∀ sl, (Inst.exec ρ (.freeze (.int sz.toNat) a) [] cfg.fp sl m.target : M Val) =
      LLVM2Lean.IR.freezeVal (.int sz.toNat p) := by
    intro sl; simp only [LLVM2Lean.IR.Inst.exec, he, pure_bind]
  have hrunL := Equiv.Ops.freezeVal_run_scalar (H := LLVM2Lean.IR.Mem) (.int sz.toNat p) rfl Orc.zero s
  have hx' : x' = ((Val.int sz.toNat p).freezeWith
      (LLVM2Lean.IR.FreezeChoice.ofList [Orc.zero.int (FVM.HasTicks.tick s .int)]) 0).1 := by
    have h2 := Equiv.Ops.runMG_freezeVal_scalar (H := LLVM2Lean.IR.Mem) (.int sz.toNat p) rfl Orc.zero s
    rw [h2] at hrun; cases hrun; rfl
  subst hx'
  refine ⟨dv, _, rv, _, hv, hr, hrt, hrel, ?_⟩
  obtain ⟨sl, hst⟩ := stepI_op (cfg := cfg) (call := call) (f := f) (fn := fn)
    (ExpInstRel.freeze (m := m) (sc := sc) (TyRel.int sz) ho) lb ρ
    (fun v => instsB cfg m call f fn lb tm (ρ.push v) is)
  simp only [instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
  rw [hex sl, FVM.SemM.run_bind_ok hrunL]
  simp

/-! ## Code -/

/-- **Straight-line F0fr code at `Orc.zero`**: `Instr.code_sim` with `freeze`. As `code_sim`, either
every instruction has a value, or some instruction is undefined behaviour on both sides; with two
changes: the Vellvm statements are for runners with the draw law (`DrawLaw`), and LLVM2Lean's state
after the code is `s` with new choice counters (`s.setTicks tk`, one `.int` choice per `freeze`).
`hN` is `code_sim`'s (SSA). -/
theorem code_sim_fr {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {c : code dtyp} {is : List Inst} (lb : Label) (t : Term) (k : Nat)
    (hE : EnvRel ι sc Γ l ρ) (hC : CodeRel m sc c is)
    (hF : c.all (fun p => instrOkD true none p.1) = true)
    (hN : ((sc ++ codeSlots c).filterMap id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wfList m Γ k is = .ok ()) (s : St) :
    (∃ (l' : local_env) (ρ' : Env) (tk : FVM.Ticks),
      (∀ {T O : Type} (r : Runner T O), DrawLaw r → ∀ (va : Option _) (kv : Unit → CFGtop T)
          (st : FusedS), locals st = l →
        TauTo (r.run (ITree.bind (denote_code c va) kv) st) (r.run (kv ()) (withLocals st l'))) ∧
      EnvRel ι (sc ++ codeSlots c) (Γ ++ (is.map Inst.resultTy).toArray) l' ρ' ∧
      (blockStep (instsB cfg m call f fn lb t ρ is)).run Orc.zero s =
        (blockStep (termB cfg m call f fn ρ' t)).run Orc.zero (s.setTicks tk)) ∨
    (∃ (msg : string) (why : String) (tk : FVM.Ticks),
      (∀ {T O : Type} (r : Runner T O), DrawLaw r → ∀ (va : Option _)
          (kv : Unit → CFGtop T) (st : FusedS), locals st = l →
        TauTo (r.run (ITree.bind (denote_code c va) kv) st) (raiseUB msg)) ∧
      (blockStep (instsB cfg m call f fn lb t ρ is)).run Orc.zero s =
        .ret [] (.error (.ub why), s.setTicks tk)) := by
  induction hC generalizing Γ l ρ k s with
  | nil =>
    left
    refine ⟨l, ρ, s.ticks, fun r _ va kv st hst => ?_, by simpa [codeSlots] using hE, ?_⟩
    · subst hst; rw [denote_code_nil, bind_ret_l, withLocals_locals]; exact .refl _
    · cases s; rfl
  | @cons sc id ins md rest i is hI _ hR ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hF
    obtain ⟨hF1, hFr⟩ := hF
    obtain ⟨hw1, hwr⟩ := wfList_cons hw
    cases hI with
    | call _ => simp [instrOkD] at hF1
    | alloca => simp [instrOkD] at hF1
    | load => simp [instrOkD] at hF1
    | store => simp [instrOkD] at hF1
    | @op x e _ _ hER =>
    simp only [instrOkD] at hF1
    have hN' : ((sc ++ [some x]) ++ codeSlots rest).filterMap id |>.Nodup := by
      simpa [codeSlots, Equiv.Corr.slotOf] using hN
    have hx : x ∉ sc.filterMap id := by
      have := hN'; simp only [List.filterMap_append, List.append_assoc] at this
      exact fun hm => (List.nodup_append.1 this).2.2 x hm x (by simp) rfl
    rcases opOkD_fr hF1 with hF0 | ⟨dt, a, rfl⟩
    · -- an F0 operation: `code_sim`'s step
      obtain ⟨sl, hst⟩ := stepI_op (cfg := cfg) (call := call) (f := f) (fn := fn) hER lb ρ
        (fun v => instsB cfg m call f fn lb t (ρ.push v) is)
      obtain ⟨r, y, dt, hop, hex, hty, hrel, hoom⟩ :=
        instr_sim (H := LLVM2Lean.IR.Mem) cfg.fp sl hE hER hF0 hw1
      have hstep : ∀ (v : Val), y = .ok v →
          (blockStep (instsB cfg m call f fn lb t ρ (i :: is))).run Orc.zero s =
            (blockStep (instsB cfg m call f fn lb t (ρ.push v) is)).run Orc.zero s := by
        intro v hy; subst hy
        simp only [instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
        rw [exec_tgt_op hER ρ [] cfg.fp sl m.target, show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; simp
      cases hrel with
      | oom => exact absurd rfl hoom
      | ub msg why =>
        right
        refine ⟨msg, why, s.ticks, fun r _ va kv st hst' => ?_, ?_⟩
        · rw [denote_code_cons, bind_bind]
          exact VRun_instr_op_ub r x e md va _ st msg (hst' ▸ hop)
        · simp only [instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
          rw [exec_tgt_op hER ρ [] cfg.fp sl m.target, show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; cases s; simp; rfl
      | val v w hv =>
        have hE' := EnvRel.push hE hx hty hv
        have hl1 : instrLocals l ((IId x, INSTR_Op e), md) = some (Maps.add x v l) := by
          simp [instrLocals, hop]
        rcases ih (Γ := Γ.push i.resultTy) (k := k + 1) hE' hFr hN' hwr s with
          ⟨l', ρ', tk, hV, hE'', hb⟩ | ⟨msg, why, tk, hV, hb⟩
        · left
          refine ⟨l', ρ', tk, fun r hD va kv st hst' => ?_, ?_, (hstep w rfl).trans hb⟩
          · rw [denote_code_cons, bind_bind]
            refine (VRun_instr r _ va _ st _ (hst' ▸ hl1)).trans ?_
            subst hst'
            simpa using hV r hD va kv (withLocals st (Maps.add x v (locals st))) (by simp)
          · simpa [codeSlots, Equiv.Corr.slotOf] using hE''
        · right
          refine ⟨msg, why, tk, fun r hD va kv st hst' => ?_, (hstep w rfl).trans hb⟩
          rw [denote_code_cons, bind_bind]
          refine (VRun_instr r _ va _ st _ (hst' ▸ hl1)).trans ?_
          subst hst'
          simpa using hV r hD va kv (withLocals st (Maps.add x v (locals st))) (by simp)
    · -- `freeze`
      cases hER with
      | @freeze _ _ ty a' ht ho =>
      simp only [opOkD, Equiv.Corr.intAtomD, Bool.true_and, Bool.and_eq_true] at hF1
      obtain ⟨hint, ha⟩ := hF1
      cases ht with
      | int sz => ?_
      | _ => simp [Equiv.Corr.intTyD] at hint
      obtain ⟨dv, w, rv, x', hv, hr, hrt, hrel, hstep⟩ :=
        freeze_step (cfg := cfg) (call := call) (f := f) (fn := fn) lb t is hE (TyRel.int sz) ho ha hw1 s
      have hE' := EnvRel.push hE hx (TyRel.int sz) hrel
      rcases ih (Γ := Γ.push (.int sz.toNat)) (k := k + 1) hE' hFr hN' hwr (FVM.HasTicks.bump s .int) with
        ⟨l', ρ', tk, hV, hE'', hb⟩ | ⟨msg, why, tk, hV, hb⟩
      · left
        refine ⟨l', ρ', tk, fun r hD va kv st hst' => ?_, ?_, hstep.trans hb⟩
        · rw [denote_code_cons, bind_bind]
          subst hst'
          refine (VRun_freeze r hD x sz a md va _ st hv hr hrt).trans ?_
          simpa using hV r hD va kv (withLocals st (Maps.add x rv (locals st))) (by simp)
        · simpa [codeSlots, Equiv.Corr.slotOf, Inst.resultTy] using hE''
      · right
        refine ⟨msg, why, tk, fun r hD va kv st hst' => ?_, hstep.trans hb⟩
        rw [denote_code_cons, bind_bind]
        subst hst'
        refine (VRun_freeze r hD x sz a md va _ st hv hr hrt).trans ?_
        simpa using hV r hD va kv (withLocals st (Maps.add x rv (locals st))) (by simp)

end Block

end Equiv.Sim.InstrFr
