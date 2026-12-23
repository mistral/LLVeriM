import Equiv.Whole.PrefixLockCallSide
import Equiv.Whole.WalkLibF4
import Equiv.Whole.PrefixLockCallPostLocals
import Equiv.Whole.PrefixLockRealCallPrem

/-!
# The kV locals-tail conjunct of `CallSide` at a `Reach4` call head

`callSide_kV_locals` is `PrefixLockCallSide.KVAt` with the `Setting` premise:
at a `Reach4` call head, the caller's continuation `kV` of any `CallPrem` writes only the top
locals frame, i.e. a run of `kV y` from the callee's result state `s'` keeps `s'.2.1.2`.

Assembly (proved here):

* `OutTo_cmp`: two output runs from one tree are comparable.
* `vstep_call_real` pins `hP`'s call data and state to the real call premise of the instruction.
* the real continuation is `Sim.Call.callPost id dt anns md`; through `CallSpecOut` and `OutTo_cmp`,
  the run of `kV y` to `Ret (s'', ())` gives an output run of `callPost … y` from `s'` to the same
  `Ret`.

* `callPost_locals_out`: `callPost` writes only locals; its `.inl`/UB branches never
  return. Proved in `PrefixLockCallPostLocals` and re-exported here.
* `realCallPrem_reach4`: the real call premise at a `Reach4` call head, with
  continuation `callPost`, state `x.st` and one call node on the walk.
-/

namespace Equiv.Whole.PrefixLockCallSideKV

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos RunsTo VInstrT isCall)
open Equiv.Whole.VNormRunner (CallPrem NWalkOneCall)
open Equiv.Whole.GlueF4 (OutTo)
open Equiv.Whole.PrefixLockRetSpec (CallSpecOut)
open Equiv.Whole.GlueExamples (ret_inj' tau_inj' ret_ne_tau tau_ne_ret ret_ne_vis tau_ne_vis)

set_option autoImplicit false

/-! ## Output runs from one tree are comparable -/

private theorem vis_inj_k' {E : Type → Type} {A X : Type} {e e' : E X} {k k' : X → itree E A}
    (h : (Vis e k : itree E A) = Vis e' k') : k = k' := by
  have h' := congrArg observe h
  simp only [observe_Vis] at h'
  cases h'
  rfl

/-- Two output runs from one tree: one end runs on to the other. -/
theorem OutTo_cmp {X : Type} {t a b : MCFGbot X} {w1 w2 : Equiv.Out}
    (h1 : OutTo t w1 a) (h2 : OutTo t w2 b) :
    (∃ w, OutTo a w b) ∨ (∃ w, OutTo b w a) := by
  induction h1 generalizing w2 with
  | refl t => exact .inl ⟨_, h2⟩
  | @tau t0 u0 w0 h ih =>
    generalize ht : (Tau t0 : MCFGbot X) = t' at h2
    cases h2 with
    | refl => subst ht; exact .inr ⟨_, .tau h⟩
    | tau h2' => have e := tau_inj' ht; subst e; exact ih h2'
    | out => exact absurd ht (tau_ne_vis _ _ _)
  | @out bs k w0 u0 h ih =>
    generalize ht : (Vis (.inl1 (IO_stdout bs)) k : MCFGbot X) = t' at h2
    cases h2 with
    | refl => subst ht; exact .inr ⟨_, .out h⟩
    | tau => exact absurd ht.symm (tau_ne_vis _ _ _)
    | out h2' => have e := vis_inj_k' ht; subst e; exact ih h2'

/-- An output run from a returned tree stays there. -/
theorem OutTo_from_ret {X : Type} {a : X} {u : MCFGbot X} {w : Equiv.Out}
    (h : OutTo (Ret a) w u) : u = Ret a := by
  generalize ht : (Ret a : MCFGbot X) = t at h
  cases h with
  | refl => rfl
  | tau => exact absurd ht (ret_ne_tau _ _)
  | out => exact absurd ht (ret_ne_vis _ _ _)

/-- Two output runs from one tree, one of them to a `Ret`: the other end runs to that `Ret`. -/
theorem OutTo_to_ret {X : Type} {t u : MCFGbot X} {a : X} {w1 w2 : Equiv.Out}
    (h1 : OutTo t w1 (Ret a)) (h2 : OutTo t w2 u) : ∃ w, OutTo u w (Ret a) := by
  rcases OutTo_cmp h1 h2 with ⟨w, h⟩ | h
  · rw [OutTo_from_ret h]; exact ⟨_, .refl _⟩
  · exact h

/-! ## The two pieces -/

/-- `callPost` writes only the top locals frame; its `.inl`/UB branches never
return. Stated over an output run to a `Ret`, the form the assembly has. -/
theorem callPost_locals_out (id : instr_id) (dt : dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true)
    (hmd : metadata_range md = none)
    {F : FTab} {y : exc ⊕ dvalue} {s' s'' : FusedS} {w : Equiv.Out}
    (h : OutTo (VRun (mcfg_ctx F) (Equiv.Sim.Call.callPost id dt anns md y) s') w (Ret (s'', ()))) :
    s''.2.1.2 = s'.2.1.2 :=
  Equiv.Whole.PrefixLockCallPostLocals.callPost_locals_out id dt anns md hfa hra hmd h

/-- The real call premise at a `Reach4` call head
(proved in `PrefixLockRealCallPrem`). -/
theorem realCallPrem_reach4 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {file : String}
    (hs : Equiv.Whole.UBFreeF4.Setting p m file) {F : FTab} {x : VPos} {i : VInstrT}
    {c : code dtyp} {s1 : FusedS} {dt : dtyp} {cc : cconv} {fv : dvalue}
    {args : List (dtyp × dvalue)} {kV : exc ⊕ dvalue → CFGtop Unit}
    (hx : Equiv.Whole.GlueF4.Reach4 p F x) (hc : x.top.code = i :: c) (hi : isCall i = true)
    (hP : CallPrem F (denote_instr i x.top.va) x.st dt cc fv args kV s1) :
    ∃ (id : instr_id) (dt' : dtyp) (s : string) (args' : List ((dtyp × exp dtyp) × List param_attr))
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (dvs : List dvalue) (fv' : dvalue),
      i = ((id, INSTR_Call (dt', EXP_Ident (ID_Global (Name s))) args' anns []), md) ∧
      ann_fun_attributes anns = [] ∧ (ann_ret_attributes anns).isEmpty = true ∧
      metadata_range md = none ∧
      NWalkOneCall F (denote_instr i x.top.va) x.st ∧
      CallPrem F (denote_instr i x.top.va) x.st dt' (anns_cconv anns) fv'
        (Equiv.Sim.Call.callArgs args' dvs) (Equiv.Sim.Call.callPost id dt' anns md) x.st := by
  exact Equiv.Whole.PrefixLockRealCallPrem.realCallPrem_reach4 hs hx hc hi hP

/-! ## Assembly -/

/-- A `CallPrem`, the call's `CallSpecOut` and a continuation's result: an output run of the call
instruction's tree to the continuation's end, through the continuation's start. -/
theorem prem_out {F : FTab} {t : CFGtop Unit} {s s1 : FusedS} {dt : dtyp} {cc : cconv}
    {fv : dvalue} {args : List (dtyp × dvalue)} {K : exc ⊕ dvalue → CFGtop Unit}
    (hp : CallPrem F t s dt cc fv args K s1) {y : exc ⊕ dvalue} {s' : FusedS}
    (hy : CallSpecOut (mcfg_ctx F) (Call dt cc fv args) s1 y s') :
    ∃ w, OutTo (VRun (mcfg_ctx F) (ITree.bind t Ret) s) w (VRun (mcfg_ctx F) (ITree.bind (K y) Ret) s') := by
  have e1 := hp (VRunner (mcfg_ctx F) Unit) rfl Ret
  simp only [VRunner] at e1
  rw [VRun_call_event] at e1
  obtain ⟨w, hw⟩ := hy (fun y => ITree.bind (K y) Ret)
  exact ⟨w, OutTo.pre e1 (.tau hw)⟩

/-- **Two `CallPrem`s with the same call data and state: a run of one continuation to its end gives
an output run of the other's to the same end.** -/
theorem kV_out_of_prems {F : FTab} {t : CFGtop Unit} {s s1 : FusedS} {dt : dtyp} {cc : cconv}
    {fv : dvalue} {args : List (dtyp × dvalue)} {K K' : exc ⊕ dvalue → CFGtop Unit}
    (hg : CallPrem F t s dt cc fv args K s1) (hr : CallPrem F t s dt cc fv args K' s1)
    {y : exc ⊕ dvalue} {s' s'' : FusedS} (hy : CallSpecOut (mcfg_ctx F) (Call dt cc fv args) s1 y s')
    (h3 : RunsTo F (K y) s' () s'') :
    ∃ w, OutTo (VRun (mcfg_ctx F) (K' y) s') w (Ret (s'', ())) := by
  obtain ⟨w1, h1⟩ := prem_out hg hy
  obtain ⟨w2, h2⟩ := prem_out hr hy
  have e3 := h3 (VRunner (mcfg_ctx F) Unit) rfl Ret
  simp only [VRunner, VRun_ret] at e3
  have := OutTo_to_ret (h1.post e3) h2
  simpa only [bind_ret_r] using this

/-- **The kV locals-tail conjunct of `CallSide` at a `Reach4` call head** (`PrefixLockCallSide.KVAt`
with `Setting`, root 3227939). -/
theorem callSide_kV_locals {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {file : String}
    (hs : Equiv.Whole.UBFreeF4.Setting p m file)
    {F : FTab} {x : VPos} {i : VInstrT} {c : code dtyp} {s1 : FusedS} {dt : dtyp} {cc : cconv}
    {fv : dvalue} {args : List (dtyp × dvalue)} {kV : exc ⊕ dvalue → CFGtop Unit}
    (hx : Equiv.Whole.GlueF4.Reach4 p F x) (hc : x.top.code = i :: c) (hi : isCall i = true)
    (hP : CallPrem F (denote_instr i x.top.va) x.st dt cc fv args kV s1)
    (y : exc ⊕ dvalue) (s' s'' : FusedS)
    (hy : CallSpecOut (mcfg_ctx F) (Call dt cc fv args) s1 y s')
    (h3 : RunsTo F (kV y) s' () s'') : s''.2.1.2 = s'.2.1.2 := by
  obtain ⟨id, dt', s, args', anns, md, dvs, fv', hi', hfa, hra, hmd, hNW, hR⟩ :=
    realCallPrem_reach4 hs hx hc hi hP
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Equiv.Whole.VNormRunner.vstep_call_real hP hR hNW
  obtain ⟨w, hw⟩ := kV_out_of_prems hP hR hy h3
  exact callPost_locals_out id dt anns md hfa hra hmd hw

/-- **`PrefixLockCallSide.KVAt` holds** (it is `callSide_kV_locals`, binder for binder). -/
theorem kVAt (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String) :
    Equiv.Whole.PrefixLockCallSide.KVAt p m file :=
  fun hs => @fun _ _ _ _ _ _ _ _ _ _ hx hc hi hP y s' s'' hy h3 =>
    callSide_kV_locals hs hx hc hi hP y s' s'' hy h3

end Equiv.Whole.PrefixLockCallSideKV
