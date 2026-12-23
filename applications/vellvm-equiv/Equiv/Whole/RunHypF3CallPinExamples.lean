import Equiv.Whole.RunHypF3Pairs
import Equiv.Examples.P3dF3

/-!
# Rule 6 for `CallPin` on `ptr_arg.ll`

`RunHypF3.VStepN` pins every call step of F3's machine (`CallPin`): it enters the definition the
call instruction names, at its entry block, with the argument frame of the call's evaluated
arguments. This file instantiates it at `call void @inc(ptr %p)` of
`data/p3d-programs/F3/ptr_arg.ll` (two definitions, `@inc(ptr %p)` and `@main`):
- `callPin_callee`: any pinned step from there enters `@inc` at its entry block;
- `callPin_rejects_wrong_def` (mutation): a ghost step into `@main` is rejected;
- `callPin_rejects_wrong_args` (mutation): a ghost step into `@inc` binding `%p` to any value other
  than the caller's `%p` is rejected (`EvalTo.det`);
- `callPin_ok`: the step with the caller's `%p` is pinned.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer
open Equiv Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace Equiv.Whole.RunHypF3CallPinExamples
open Equiv.Examples.P3dF3

def paInc : definition dtyp (cfg dtyp) := F3_ptr_argV.m_definitions[0]!
def paMain : definition dtyp (cfg dtyp) := F3_ptr_argV.m_definitions[1]!
set_option maxRecDepth 10000 in
theorem pa_defs : F3_ptr_argV.m_definitions = [paInc, paMain] := by unfold paInc paMain F3_ptr_argV; rfl
def paMainB0 : block dtyp := (blks (df_instrs paMain))[0]!
def paIncB0 : block dtyp := (blks (df_instrs paInc))[0]!

abbrev pI : raw_id := Name (string% "p")
abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
abbrev argsP : List ((dtyp × exp dtyp) × List param_attr) := [((ptrT, EXP_Ident (ID_Local pI)), [])]

/-- `call void @inc(ptr %p)`, `@main`'s third instruction. -/
abbrev callInc (md : List (metadata dtyp)) : VInstrT :=
  ((IVoid 1, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string% "inc")))) argsP [] []), md)

set_option maxRecDepth 10000 in
theorem pa_facts :
    dc_name (df_prototype paInc) = Name (string% "inc") ∧
    dc_name (df_prototype paMain) = Name (string% "main") ∧
    df_args paInc = [pI] ∧
    RM.find (init (df_instrs paInc)) (ocfg_map (blks (df_instrs paInc))) = some paIncB0 ∧
    RM.find (init (df_instrs paMain)) (ocfg_map (blks (df_instrs paMain))) = some paMainB0 ∧
    paIncB0.blk_code.length = 3 ∧ paMainB0.blk_code.length = 5 ∧
    ∃ md, paMainB0.blk_code[2]? = some (callInc md) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩

theorem main_ne_inc : Name (string% "main") ≠ Name (string% "inc") := by decide

/-- The callee `CallPin` admits at `call @inc(ptr %p)`: only `@inc`, at its entry block. -/
theorem callPin_callee {F : FTab} {x y : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = callInc md :: c) (h : CallPin F3_ptr_argV F x y) :
    ∃ dvs, Equiv.Corr.Forall2 (fun (p : (dtyp × exp dtyp) × List param_attr) (dv : dvalue) =>
        EvalTo F (some p.1.1) p.1.2 x.st dv) argsP dvs ∧
      y = ⟨entryFrm paInc paIncB0 (some (callVa x.st)),
        ⟨{ x.top with code := c }, Equiv.Sim.Call.callPost (IVoid 1) (DTYPE_Base DTYPE_Void) [] md, x.st⟩
          :: x.callers, callSt x.st paInc (Equiv.Sim.Call.callArgs argsP dvs), x.log⟩ := by
  obtain ⟨hni, hnm, -, hbi, -, -, -, -⟩ := pa_facts
  obtain ⟨id, dt, argsE, anns, obs, md', dvs, dfg, b0, hi, hd, hb, hv, rfl⟩ := h _ c hc rfl
  simp only [Prod.mk.injEq, instr.INSTR_Call.injEq, exp.EXP_Ident.injEq, ident.ID_Global.injEq] at hi
  obtain ⟨⟨rfl, ⟨rfl, hn⟩, rfl, rfl, rfl⟩, rfl⟩ := hi
  rw [pa_defs] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · rw [hbi] at hb; cases hb
    exact ⟨dvs, hv, rfl⟩
  · exact absurd (hnm.symm.trans hn.symm) main_ne_inc

/-- **Rule 6, wrong definition**: a ghost call step at `call @inc(ptr %p)` that enters `@main`'s
definition (the other definition of `ptr_arg.ll`) is rejected by `CallPin`: its code is `@main`'s
entry block (5 instructions), not `@inc`'s (3). -/
theorem callPin_rejects_wrong_def {F : FTab} {x : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = callInc md :: c) (post : exc ⊕ dvalue → CFGtop Unit) (args : List (dtyp × dvalue)) :
    ¬ CallPin F3_ptr_argV F x ⟨entryFrm paMain paMainB0 (some (callVa x.st)),
        ⟨{ x.top with code := c }, post, x.st⟩ :: x.callers, callSt x.st paMain args, x.log⟩ := by
  intro h
  obtain ⟨-, -, -, -, -, hli, hlm, -⟩ := pa_facts
  obtain ⟨dvs, -, hy⟩ := callPin_callee hc h
  have := congrArg (fun y : VPos => y.top.code.length) hy
  simp only [entryFrm] at this
  omega

/-- **Rule 6, wrong arguments**: when `%p` holds `pv`, a ghost call step into `@inc` whose argument
frame binds `%p` to any `w ≠ pv` is rejected by `CallPin` (`EvalTo.det`). -/
theorem callPin_rejects_wrong_args {F : FTab} {x : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = callInc md :: c) {pv w : dvalue}
    (hev : EvalTo F (some ptrT) (EXP_Ident (ID_Local pI)) x.st pv) (hw : w ≠ pv) (post : exc ⊕ dvalue → CFGtop Unit) :
    ¬ CallPin F3_ptr_argV F x ⟨entryFrm paInc paIncB0 (some (callVa x.st)),
        ⟨{ x.top with code := c }, post, x.st⟩ :: x.callers, callSt x.st paInc [(ptrT, w)], x.log⟩ := by
  intro h
  obtain ⟨-, -, hai, -⟩ := pa_facts
  obtain ⟨dvs, hv, hy⟩ := callPin_callee hc h
  obtain - | ⟨hv1, hv2⟩ := hv
  cases hv2
  have e := Equiv.Whole.RunHypF3Reach.EvalTo.det hev hv1
  subst e
  have := congrArg (fun y : VPos => Maps.lookup pI (locals y.st)) hy
  simp [callSt, argFrame, Equiv.Sim.Call.callArgs, Equiv.Sim.VInstr.locals, hai] at this
  rw [Equiv.Sim.RMLaw.lookup_add_eq, Equiv.Sim.RMLaw.lookup_add_eq] at this
  exact hw (Option.some.inj this)

/-- **Rule 6, positive**: the step that enters `@inc` with `%p`'s value is pinned. -/
theorem callPin_ok {F : FTab} {x : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = callInc md :: c) {pv : dvalue}
    (hev : EvalTo F (some ptrT) (EXP_Ident (ID_Local pI)) x.st pv) :
    CallPin F3_ptr_argV F x ⟨entryFrm paInc paIncB0 (some (callVa x.st)),
        ⟨{ x.top with code := c }, Equiv.Sim.Call.callPost (IVoid 1) (DTYPE_Base DTYPE_Void) [] md, x.st⟩
          :: x.callers, callSt x.st paInc (Equiv.Sim.Call.callArgs argsP [pv]), x.log⟩ := by
  obtain ⟨hni, -, -, hbi, -⟩ := pa_facts
  intro i c' hc' _
  rw [hc] at hc'; cases hc'
  refine ⟨IVoid 1, DTYPE_Base DTYPE_Void, argsP, [], [], md, [pv], paInc, paIncB0, by rw [hni], ?_, hbi,
    .cons hev .nil, rfl⟩
  rw [pa_defs]; exact List.mem_cons_self

end Equiv.Whole.RunHypF3CallPinExamples
