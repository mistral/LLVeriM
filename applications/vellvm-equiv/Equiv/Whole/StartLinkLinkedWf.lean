import Equiv.Whole.StartLinkLinkedInv
import Equiv.Whole.UBFreeOracleIndepAAux

/-!
# (a) `LinkedWf`: the memory of every reachable linked configuration is well formed

Discharges `StartLinkRel.linkedWf_stmt` (StartLinkLinkedInv) **given (c) `linkedStack_stmt`**:
`linkedWf_of_stack : linkedStack_stmt → linkedWf_stmt`.

The proof replays `UBFreeOracleIndepAAux.wf_of_reach` (:173) for the linked module `lm`:

* **Set-up.** The linked run's set-up is `mainSetupG lm (startFn lm) (pure [])`: `initModule lm`,
  then `pure`. `Equiv.Ops.kt_initModule_copyStack lm` keeps `Mem.Wf ∧ CopyStack` from `St.init`
  (`Mem.Wf.empty`, `CopyStack.empty`). It holds for every module and every oracle, so neither the
  link nor `withStart` matters here.
* **Steps.** LLVM2Lean's own `WfK` lemmas, for every module (so also for the start function and
  the start built-ins' `.start op` declarations): `viewK_init` (`init`), `wfK_fnStep`,
  `wfK_envStep`, `wfK_envResume`, and `wfK_fnResumeL` after `fnResume_eq_layer`.
* **`fnResume`'s `CopiesOK`** comes from (c): the resumed frame is suspended, so `SuspF4`, i.e.
  `FrameF4`, whose call-site arguments have the default attributes, so none is `byval`
  (`copiesOK_of_noByval`).

`InF4`, `CorrP` and the link are used only to call (c). There is no `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM LLVM2Lean.IR.CallKept
open Equiv.Whole.StartLink (withStart startOf)

namespace Equiv.Whole.StartLinkRel
set_option autoImplicit false

/-- **`Mem.Wf` along any `ReachL` whose suspended function frames are `FrameF4`**, for every
module, entry and set-up that ends well formed: the generic replay of `wf_of_reach`. -/
theorem wf_of_reach_stack {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hS : ∀ l c s, (mainSetupG m f args).run o St.init = .ret l (.ok c, s) → s.mem.Wf)
    (hK : ∀ x, ReachL m f args o x → Equiv.Whole.ArgvStrEq.StackF4 x.1) :
    ∀ x, ReachL m f args o x → x.2.mem.Wf := by
  intro x hx
  letI : Who := Who.main
  induction hx with
  | start h => exact hS _ _ _ h
  | @step x x' l hx hm ih =>
    have hKx := hK x hx
    have h := UBFreeOracleIndepAReach.machineT_inl hm
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h ih hKx ⊢
    match c, hx, ih, h, hKx with
    | .call cc st, hx, ih, h, _ =>
      obtain ⟨fr, h1, -⟩ := UBFreeOracleIndepAReach.run_map_ok h
      change (init {} m cc : M CallFrame).run o s = _ at h1
      have := ((viewK_init (w := Who.main) {} m cc).wfK).run (o := o) (s := s) ih
      rw [h1] at this
      exact this
    | .exec (.fn fr) st, hx, ih, h, _ =>
      obtain ⟨y, h1, -⟩ := UBFreeOracleIndepAReach.run_map_ok h
      change (fnStep {} m fr : M StepRes).run o s = _ at h1
      have := (wfK_fnStep (w := Who.main) {} m fr).run (o := o) (s := s) ih
      rw [h1] at this
      exact this
    | .exec (.env e) st, hx, ih, h, _ =>
      obtain ⟨y, h1, -⟩ := UBFreeOracleIndepAReach.run_map_ok h
      change (envStep {} m e : M StepRes).run o s = _ at h1
      have := (wfK_envStep (w := Who.main) {} m e).run (o := o) (s := s) ih
      rw [h1] at this
      exact this
    | .ret r [], hx, ih, h, _ =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (.fn fr :: st), hx, ih, h, hKx =>
      obtain ⟨y, h1, -⟩ := UBFreeOracleIndepAReach.run_map_ok h
      change (fnResume m fr r : M (CallFrame ⊕ Ret)).run o s = _ at h1
      have hF : UBFreeOracleIndepB.FrameF4 fr := hKx (.fn fr) (List.mem_cons_self ..)
      have hA := hF.2.2.2.2.1
      rw [fnResume_eq_layer (w := Who.main) m fr r o s
        (UBFreeOracleIndepAAux.copiesOK_of_noByval (fun a ha => by rw [hA a ha]) _ _)] at h1
      have := (wfK_fnResumeL (w := Who.main) m fr r).run (o := o) (s := s) ih
      rw [h1] at this
      exact this
    | .ret r (.env e :: st), hx, ih, h, _ =>
      obtain ⟨y, h1, -⟩ := UBFreeOracleIndepAReach.run_map_ok h
      change (EnvFrame.resume e r : M (CallFrame ⊕ Ret)).run o s = _ at h1
      have := (wfK_envResume e r).run (o := o) (s := s) ih
      rw [h1] at this
      exact this

/-- **The linked set-up ends well formed**: `mainSetupG lm f (pure [])` is `initModule lm`, then
`pure`, for every module, entry and oracle. -/
theorem wf_setup_pure {m : Module} {f : FnId} {o : Orc} {l : List Event} {c : CallTarget} {s : St}
    (h : (mainSetupG m f (pure [])).run o St.init = .ret l (.ok c, s)) : s.mem.Wf := by
  letI : Who := Who.main
  have hk : KT Equiv.Ops.CSInv (mainSetupG m f (pure [])) (fun _ s => s.mem.Wf) := by
    unfold mainSetupG
    refine KT.bind (R := fun _ => Equiv.Ops.CSInv)
      (Equiv.Ops.kt_initModule_copyStack (w := Who.main) m) fun _ => ?_
    exact (KT.pure (P := Equiv.Ops.CSInv) (Q := fun _ => Equiv.Ops.CSInv) ([] : List Val)
      fun _ h => h).bind fun _ => KT.pure _ fun (s : St) (h : Equiv.Ops.CSInv s) => h.1
  have := hk.run (o := o) (s := St.init) ⟨Mem.Wf.empty, Equiv.Ops.CopyStack.empty⟩
  rw [h] at this
  exact this

/-- **(a) `linkedWf_stmt` from (c) `linkedStack_stmt`.** -/
theorem linkedWf_of_stack (hK : linkedStack_stmt) : linkedWf_stmt := by
  intro p m lm file o h1 h2 h3 xL hx
  exact wf_of_reach_stack (fun _ _ _ h => wf_setup_pure h)
    (fun x hx' => hK p m lm file o h1 h2 h3 x hx') xL hx

end Equiv.Whole.StartLinkRel
