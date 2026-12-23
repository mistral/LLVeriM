import Equiv.Whole.RelF1

/-!
# Frames across a call and a return

**Status: proved.** The frame half of `R_F1`'s call/return clause
(`GlueF1.StepF1`, alternative 4), stated against `RelF1.FramesV` (Vellvm: `RetFrame` and the
globals `genv`) and `RelF1.FramesF1` (LLVM2Lean: the callee's frame, activation and active entry on
top of the caller's state, the exit handlers kept, an empty innermost frame, every active function
in `m`), the invariants `R_F1` carries.

**(a) Call.** Vellvm's `callSt s1 dfg args` is one memory frame and one local frame over the
caller's `s1` with the globals kept, so a caller in `FramesV genv s0 st1` gives
`FramesV genv st1 (callSt st1 dfg args)` (`framesV_call`). On LLVM2Lean's side `enterSt` pushes a
memory frame (with no block), the callee's id and an activation, and keeps the exit handlers, so a
caller in `FramesF1 m f s0 s1` calling a function `g` of `m` gives `FramesF1 m g s1 (enterSt …)`
(`framesF1_call`). `frames_call_entry` adds `RelEntry.R_callee_entry` (the callee's entry block).

**(b) Return.** `RelF1.framesF1_leave` (the callee's `leaveU` pops back to `FrameBack`),
`RelF1.framesF1_resume` (the caller's `FramesF1` kept along `FrameBack`, the `tail` hides the
identity) and `RelF1.framesV_resume` (the caller's `FramesV` after `retSt` and the result's write)
are proved in `RelF1.lean`, where `R_F1`'s proof uses them. This file adds the caller's `EnvRel`
with the result bound (`envRel_return`, from `call_resume_env`): `x ↦ v` for `id = IId x`, nothing
for `IVoid` (`ret void`, LLVM2Lean pushes `.unit`, `envRel_return_void`), and `frames_envRel_return`,
the three together.
-/

namespace Equiv.Whole.FramesF1

open Equiv.Bridge (PtrMap TyRel ValRel)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.Memory
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR Equiv.Whole.Glue
open Equiv.Whole.RelF1 (FramesF1 FramesV framesF1_resume framesV_resume)
open Equiv.Whole.GlueF1 (FrameBack)

set_option autoImplicit false

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## (a) Call -/

/-- Vellvm's callee state is one frame over the caller's: `RetFrame s1 (callSt s1 dfg args)`. -/
theorem retFrame_callSt (s1 : FusedS) (dfg : definition dtyp (cfg dtyp)) (args : List (dtyp × dvalue)) :
    RetFrame s1 (callSt s1 dfg args) :=
  ⟨⟨_, rfl⟩, rfl⟩

/-- **Vellvm's frames at a call**: a caller in `FramesV genv s0 st1` gives the callee
`FramesV genv st1 (callSt st1 dfg args)`. -/
theorem framesV_call {genv : Vellvm.Syntax.RawIdMaps.rmap dvalue} {s0 st1 : FusedS}
    (hF : FramesV genv s0 st1) (dfg : definition dtyp (cfg dtyp)) (args : List (dtyp × dvalue)) :
    FramesV genv st1 (callSt st1 dfg args) :=
  ⟨retFrame_callSt st1 dfg args, hF.2.1, hF.2.1⟩

/-- **LLVM2Lean's frames at a call**: a caller in `FramesF1 m f s0 s1` calling the function `g`
of `m` gives the callee `FramesF1 m g s1 (enterSt {} g a s1)`. -/
theorem framesF1_call [Who] {m : Module} {f g : FnId} {fng : Func} {s0 s1 : St}
    (hF : FramesF1 m f s0 s1) (hg : m.funcs[g]? = some fng) (a : FnAttrs) :
    FramesF1 m g s1 (enterSt {} g a s1) := by
  refine ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, enterSt_topFrameEmpty _ _ _ _, ?_⟩
  intro x hx
  simp only [enterSt_active, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact (Array.getElem?_eq_some_iff.1 hg).1
  · exact hF.2.2.2.2.2 x hx

/-- `framesV_call` and `framesF1_call` with the callee's entry block related (`R_callee_entry`):
everything `R_F1`'s `AtBlockF1` needs at `GlueF1.entryV`/`entryL`, besides the φ-free entry. -/
theorem frames_call_entry [Who] (ι : PtrMap) {m : Module} {w : Equiv.Corr.FnWit}
    {d : Equiv.Corr.VDef} {fn : Func} (hR : Equiv.Corr.FuncRel m w d fn)
    (hW : Func.wf m fn = .ok ()) {genv : Vellvm.Syntax.RawIdMaps.rmap dvalue} {s0 st1 : FusedS}
    {f g : FnId} {sL0 sL : St} (hFV : FramesV genv s0 st1) (hFL : FramesF1 m f sL0 sL)
    (hg : m.funcs[g]? = some fn) {args : List (dtyp × dvalue)} {vs : List Val}
    (hA : Equiv.Whole.RelEntry.ArgsRel ι args fn.ty.params vs) :
    Equiv.Whole.RelInit.BlockAt ι w d fn 0 d.df_instrs.init (locals (callSt st1 d args)) vs.toArray ∧
      FramesV genv st1 (callSt st1 d args) ∧
      FramesF1 m g sL (enterSt {} g (fn.attrs.meet {}) sL) :=
  ⟨Equiv.Whole.RelEntry.R_callee_entry ι hR hW st1 hA, framesV_call hFV d args,
    framesF1_call hFL hg _⟩

/-! ## (b) Return -/

/-- `retSt` restores the caller's frame stack and local stack. -/
theorem retFrame_retSt {s0 st1 : FusedS} (h : RetFrame s0 st1) (st2 : FusedS) (fm : Vellvm.Semantics.Implementations.Memory.Frame) :
    RetFrame s0 (retSt st1 st2 fm) := h

/-- `callWrite` changes only the current local frame. -/
theorem retFrame_callWrite {s0 st : FusedS} (h : RetFrame s0 st) (id : instr_id) (v : dvalue) :
    RetFrame s0 (Equiv.Sim.Call.callWrite id v st) := by
  cases id <;> exact h

/-- Vellvm's locals after a return and the result's write: the caller's, plus `x ↦ v`. -/
theorem locals_callWrite_retSt (id : instr_id) (v : dvalue) (st1 st2 : FusedS) (fm : Vellvm.Semantics.Implementations.Memory.Frame) :
    locals (Equiv.Sim.Call.callWrite id v (retSt st1 st2 fm)) =
      (match id with | .IId x => Maps.add x v (locals st1) | .IVoid _ => locals st1) := by
  cases id <;> rfl

/-- **The caller's environments after a return**, with the result bound: `EnvRel` at the call's
scope (`sc`, `Γ`) before the call gives `EnvRel` at `sc ++ [slotOf id]`, `Γ.push c.fty.ret` after
Vellvm's `callWrite id v (retSt st1 st2 fm)` and LLVM2Lean's `ρ.push w` (`call_resume_env`).
`hx`: SSA, the call's local is not in scope. -/
theorem envRel_return {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ρ : Env} {st1 st2 : FusedS}
    {fm : Vellvm.Semantics.Implementations.Memory.Frame} {id : instr_id} {dt : dtyp} {c : LLVM2Lean.IR.Call} {v : dvalue} {w : Val}
    (hE : EnvRel ι sc Γ (locals st1) ρ) (hx : ∀ x, id = .IId x → x ∉ sc.filterMap _root_.id)
    (ht : TyRel dt c.fty.ret) (hv : ValRel ι dt v w) :
    EnvRel ι (sc ++ [Equiv.Corr.slotOf id]) (Γ.push c.fty.ret)
      (locals (Equiv.Sim.Call.callWrite id v (retSt st1 st2 fm))) (ρ.push w) := by
  have h := call_resume_env (id := id) hE hx ht hv
  cases id <;> exact h

/-- `envRel_return` at `ret void`: Vellvm's `DVALUE_None` and LLVM2Lean's `.unit`, nothing bound on
Vellvm's side (a `void` call is `IVoid`). -/
theorem envRel_return_void {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ρ : Env}
    {st1 st2 : FusedS} {fm : Vellvm.Semantics.Implementations.Memory.Frame} {n : int_ast} {t : LLVM2Lean.IR.Ty}
    (hE : EnvRel ι sc Γ (locals st1) ρ) :
    EnvRel ι (sc ++ [none]) (Γ.push t)
      (locals (Equiv.Sim.Call.callWrite (.IVoid n) (.DVALUE_Base .DVALUE_None) (retSt st1 st2 fm)))
      (ρ.push .unit) :=
  EnvRel.push_none hE

/-- **(b) together**: the caller's `FramesF1`, `FramesV` and `EnvRel` after a related return
(`framesF1_resume`, `framesV_resume`, `envRel_return`). The caller was in `FramesF1 m f s0 s1` and
`FramesV genv s0 st1` at the call; the callee returned in Vellvm's `st2` (globals kept) and
LLVM2Lean's `s2` with `FrameBack s1 s2`. -/
theorem frames_envRel_return {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ρ : Env}
    {genv : Vellvm.Syntax.RawIdMaps.rmap dvalue} {s0 st1 st2 : FusedS} {f : FnId} {sL0 s1 s2 : St}
    {fm : Vellvm.Semantics.Implementations.Memory.Frame} {id : instr_id} {dt : dtyp}
    {c : LLVM2Lean.IR.Call} {v : dvalue} {w : Val}
    (hFV : FramesV genv s0 st1) (hg : st2.2.2 = st1.2.2) (hFL : FramesF1 m f sL0 s1)
    (hB : FrameBack s1 s2)
    (hE : EnvRel ι sc Γ (locals st1) ρ) (hx : ∀ x, id = .IId x → x ∉ sc.filterMap _root_.id)
    (ht : TyRel dt c.fty.ret) (hv : ValRel ι dt v w) :
    FramesF1 m f sL0 s2 ∧ FramesV genv s0 (Equiv.Sim.Call.callWrite id v (retSt st1 st2 fm)) ∧
      EnvRel ι (sc ++ [Equiv.Corr.slotOf id]) (Γ.push c.fty.ret)
        (locals (Equiv.Sim.Call.callWrite id v (retSt st1 st2 fm))) (ρ.push w) :=
  ⟨(framesF1_resume hFL hB).1, (framesV_resume hFV hg id v).1, envRel_return hE hx ht hv⟩

end Equiv.Whole.FramesF1
