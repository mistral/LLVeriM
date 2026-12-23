import Equiv.Sim.Call
import Equiv.Whole.Glue
import Equiv.Sim.VNoundef
/-!
# `noundef` call and entry steps, Vellvm side

`Call.VRun_call_args`/`VRun_call_to_event` and `Glue.Run_function_enter` take empty parameter
attribute lists. clang marks call arguments and definition parameters `noundef`, so the D-0035
spin programs (`call void @spin(i32 noundef %argc)`, `define void @spin(i32 noundef %n)`) need the
`noundefOnly` versions: on well-defined argument values (`dvalue_well_defined`) the attributes
return the value unchanged (`VNoundef.apply_attrs_noundefOnly`), and the step is the same.

* `VRun_call_args_nu`, `VRun_call_to_event_nu`: a direct call up to its call event.
* `Run_function_enter_nu`: a definition's entry.

The axioms are propext, Classical.choice and Quot.sound.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Attributes Vellvm.Syntax.CFG Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp Equiv.Sim
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Sim.Call

namespace Equiv.Sim.VNoundefCall
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

theorem VRun_call_args_nu {R O : Type} (r : Runner R O) (msg : string)
    (args : List ((dtyp × exp dtyp) × List param_attr))
    (hpa : args.all (fun p => noundefOnly p.2) = true) (k : List (dtyp × dvalue) → CFGtop R) (st : FusedS)
    (dvs : List dvalue)
    (h : args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some dvs)
    (hwd : dvs.all dvalue_well_defined = true) :
    TauTo (r.run (ITree.bind (denote_call_args args msg) k) st) (r.run (k (callArgs args dvs)) st) := by
  induction args generalizing dvs k with
  | nil =>
    simp only [List.mapM_nil] at h
    cases h
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq, bind_ret_l]
    exact .refl _
  | cons a args ih =>
    obtain ⟨⟨t, e⟩, at'⟩ := a
    simp only [List.all_cons, Bool.and_eq_true] at hpa
    obtain ⟨hat, hpa⟩ := hpa
    simp only [List.mapM_cons] at h
    cases hv : atomVal (locals st) (some t) e with
    | none => rw [hv] at h; cases h
    | some v =>
    rw [hv] at h
    cases hvs : List.mapM (fun p => atomVal (locals st) (some p.fst.fst) p.fst.snd) args with
    | none => simp only [hvs] at h; cases h
    | some vs =>
    simp only [hvs] at h
    cases h
    simp only [List.all_cons, Bool.and_eq_true] at hwd
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind,
      bind_ret_l] at ih ⊢
    refine (VRun_atom r (some t) e _ st v hv).trans ?_
    rw [apply_attrs_noundefOnly at' hat _ t v hwd.1]
    simp only [bind_ret_l]
    exact ih hpa _ vs hvs hwd.2

theorem VRun_call_to_event_nu {R O : Type} (r : Runner R O) (id : instr_id) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = none)
    (hpa : args.all (fun p => noundefOnly p.2) = true) (hfa : ann_fun_attributes anns = [])
    (k : Unit → CFGtop R) (st : FusedS) (dvs : List dvalue) (fv : dvalue)
    (hdvs : args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some dvs)
    (hwd : dvs.all dvalue_well_defined = true)
    (hfv : Maps.lookup (Name s) (globals st) = some fv) :
    TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st)
      (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv (callArgs args dvs)))
        (fun y => ITree.bind (callPost id dt anns md y) k)) st) := by
  simp only [denote_instr, operand_bundles_nil, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, hint,
    denote_exp'_global, call_eq, ITree.bind_eq, bind_bind, bind_ret_l, hfa, check_call_return_args]
  refine (VRun_call_args_nu r _ args hpa _ st dvs hdvs hwd).trans ?_
  simp only [bind_vis, bind_ret_l]
  refine (r.gread _ _ st fv hfv).trans ?_
  refine .of_eq ?_
  simp only [callPost, hfa, bind_bind]
  congr 2; funext y; congr 1; funext res
  cases res <;> cases id <;> rfl

theorem Run_function_enter_nu {R O : Type} (r : Runner R O) (df : definition dtyp (cfg dtyp)) (cc : cconv)
    (ret_t : dtyp) (args : List (dtyp × dvalue)) (s : FusedS)
    (hcc : cconv_eqb cc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hpa : (dc_param_attrs (df_prototype df)).2.all noundefOnly = true)
    (hwd : args.all (fun a => dvalue_well_defined a.2) = true)
    (hlen : (df_args df).length = args.length)
    (k : exc ⊕ dvalue → CFGtop R) :
      TauTo (r.run (ITree.bind (denote_function df cc ret_t args) k) s)
        (r.run (ITree.bind (run_exc (denote_cfg_map (ocfg_map (blks (df_instrs df))) (df_instrs df) (some (callVa s))))
          (retK df ret_t args k)) (callSt s df args)) := by
  rw [denote_function_eq]
  simp only [check_cconv, hcc, ite_true, EOU_pure_eq, bind_bind, apply_args_attrs_noundefOnly _ hpa _ _ hwd,
    bind_ret_l, push_call_frame, combine_lists_varargs_eq _ _ hlen, EOU_to_itree,
    ITree.bind_eq, ITree.pure_eq]
  simp only [List.map_nil, mem_push_eq, stack_push_eq, alloca_eq, store_eq]
  refine (Run_vis_mem r MemPush _ s _ () (push_ok s.1)).trans ?_
  refine (Run_vis_stack r _ _ _ _ () (stack_push_ok _ _ _)).trans ?_
  refine (Run_vis_mem r _ _ _ _ _ (alloca_ok _)).trans ?_
  refine (Run_vis_mem r _ _ _ _ () (store_ok _ _)).trans ?_
  simp only [bind_ret_l]
  refine .of_eq ?_
  unfold retK
  simp only [bind_bind]
  rfl

end Equiv.Sim.VNoundefCall
