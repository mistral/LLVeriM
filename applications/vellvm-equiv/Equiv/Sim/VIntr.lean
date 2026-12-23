import Equiv.Sim.VInstr
import Equiv.Ops.Mem
import Equiv.Sim.Call
import Equiv.Corr.MemIntrCall

/-!
# Vellvm's memory intrinsics under `VRun` (the shared reduction)

A call of `llvm.memcpy`/`llvm.memmove`/`llvm.memset`, or of `malloc`/`free` (Vellvm intrinsics by
name, `lookup_intrinsic`), is an `IntrinsicE` event, not a `CallE` event (`denote_instr`'s
`INSTR_Call`, `intrinsic_exp`). `interp_intrinsics` re-triggers it, because
`named_intrinsic_semantics` is `none` for these five families (`intrinsic_semantics`), and
`interp_vellvm_h`'s `fused_intrinsic` runs `handle_intrinsicM` on the memory
(`Implementations/Memory.lean:349`). So the event goes on with `handle_intrinsicM`'s result, as a
memory event goes on with `handle_memoryM`'s (`VRun_mem`, `VRun_mem_ub`):

* `VRun_intr`: `handle_intrinsicM` returns `x` in the memory `σ'`, and `VRun_intr_ub`: it raises
  undefined behaviour (both in `Sim/VInstr.lean`, with the `Runner` fields `intr`/`intrUb`);
* `VRun_intr_runMemE`, `VRun_intr_runMemE_ub`: the same, with the result given by `Ops.runMemE`
  (the form `MemInv`'s lemmas use);
* `VRun_intr_to_event`: the call instruction `denote_instr` up to the intrinsic event.
* `VRun_intrCall`, `VRun_intrCall_ub`: the whole call instruction, for any `MemFam` family, from
  `handle_intrinsicM`'s `runMemE` result (value written by `callWrite`, or UB).

Shared by the `llvm.mem*` call site and the `malloc`/`free` call site.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Call

set_option autoImplicit false

namespace Equiv.Sim.VIntr

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `VRun_intr` with the handler's result given by `Ops.runMemE`. -/
theorem VRun_intr_runMemE (ctx : CallE ~> CFGtop) {R : Type} (t : dtyp) (f : string)
    (args : List (dtyp × dvalue)) (va : Option _)
    (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family)
    (hf : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic f = some fam) (hfam : MemFam fam)
    (k : exc ⊕ dvalue → CFGtop R) (s : FusedS) (σ' : state) (x : exc ⊕ dvalue)
    (h : Equiv.Ops.runMemE (handle_intrinsicM (Intrinsic t f args va)) s.1 = .raise_ret (σ', x)) :
    TauTo (VRun ctx (Vis (intrE (Intrinsic t f args va)) k) s) (VRun ctx (k x) (σ', s.2)) :=
  VRun_intr ctx t f args va fam hf hfam k s σ' x (by rw [Equiv.Ops.memM_interp_eq_runMemE, h]; rfl)

/-- `VRun_intr_ub` with the handler's result given by `Ops.runMemE`. -/
theorem VRun_intr_runMemE_ub (ctx : CallE ~> CFGtop) {R : Type} (t : dtyp) (f : string)
    (args : List (dtyp × dvalue)) (va : Option _)
    (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family)
    (hf : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic f = some fam) (hfam : MemFam fam)
    (k : exc ⊕ dvalue → CFGtop R) (s : FusedS) (msg : string)
    (h : Equiv.Ops.runMemE (handle_intrinsicM (Intrinsic t f args va)) s.1 = .raise_ub msg) :
    TauTo (VRun ctx (Vis (intrE (Intrinsic t f args va)) k) s) (raiseUB msg) :=
  VRun_intr_ub ctx t f args va fam hf hfam k s msg (by rw [Equiv.Ops.memM_interp_eq_runMemE, h]; rfl)

theorem find_option_attrOk {B : Type} (f : param_attr → Option B) (hf : f PARAMATTR_Immarg = none) :
    ∀ (attrs : List param_attr), attrs.all Equiv.Corr.memIntrAttrOk = true →
      Vellvm.Utils.ListUtil.find_option f attrs = none
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ha, h⟩ := h
    cases a <;> simp [Equiv.Corr.memIntrAttrOk] at ha
    simp only [Vellvm.Utils.ListUtil.find_option, hf]
    exact find_option_attrOk f hf as h

/-- **`immarg` has no run-time meaning in Vellvm**: `apply_attrs` on `immarg`-only attributes is the
identity (no value attribute, no `noundef`, no `dereferenceable`). -/
theorem apply_attrs_immarg {E : Type → Type} [UBE -< E] [FailureE -< E] [MemoryE -< E] [OOME -< E]
    (attrs : List param_attr) (ha : attrs.all Equiv.Corr.memIntrAttrOk = true)
    (msg : string) (t : dtyp) (v : dvalue) :
    (Vellvm.Semantics.Attributes.apply_attrs attrs msg t v : itree E dvalue) = Ret v := by
  open Vellvm.Semantics.Attributes in
  have hany : ∀ g : param_attr → Bool, g PARAMATTR_Immarg = false → attrs.any g = false := by
    intro g hg
    refine List.any_eq_false.mpr fun a hm => ?_
    have := List.all_eq_true.mp ha a hm
    cases a <;> simp_all [Equiv.Corr.memIntrAttrOk]
  open Vellvm.Semantics.Attributes in
  have h1 : value_attr_nonnull attrs v = v := by
    unfold value_attr_nonnull; split <;> try rfl
    rw [hany _ rfl]; simp
  open Vellvm.Semantics.Attributes in
  have h2 : ∀ w, value_attr_align attrs w = w := fun w => by
    unfold value_attr_align; split <;> first | rfl | (rename_i heq; rw [find_option_attrOk _ rfl attrs ha] at heq; cases heq)
  open Vellvm.Semantics.Attributes in
  have h3 : ∀ w, value_attr_range attrs w = w := fun w => by
    unfold value_attr_range; split <;> first | rfl | (rename_i heq; rw [find_option_attrOk _ rfl attrs ha] at heq; cases heq)
  open Vellvm.Semantics.Attributes in
  have h4 : ∀ w, value_attr_nofpclass attrs t w = w := fun w => by
    unfold value_attr_nofpclass; rw [find_option_attrOk _ rfl attrs ha]
  open Vellvm.Semantics.Attributes in
  have h5 : ∀ w, (assert_attrs_dereferenceable attrs w msg : itree E Unit) = Ret () := fun w => by
    unfold assert_attrs_dereferenceable; split <;> first | rfl | (rename_i heq; rw [find_option_attrOk _ rfl attrs ha] at heq; cases heq)
  open Vellvm.Semantics.Attributes in
  simp only [apply_attrs, apply_value_attrs, value_attrs_poison, h1, h2, h3, h4, h5,
    hany attr_is_noundef rfl, Bool.false_and, Bool.false_eq_true, ite_false, EOU_to_itree, ITree.pure_eq, ITree.bind_eq]
  show ITree.bind (Ret v) (fun v => ITree.bind (Ret ()) fun _ => Ret v) = _
  simp only [bind_ret_l]

/-- `Call.VRun_call_args` with `immarg`-only argument attributes (`memIntrAttrOk`) instead of none. -/
theorem VRun_call_args_immarg {R O : Type} (r : Runner R O) (msg : string)
    (args : List ((dtyp × exp dtyp) × List param_attr))
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true)
    (k : List (dtyp × dvalue) → CFGtop R) (st : FusedS) (dvs : List dvalue)
    (h : args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some dvs) :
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
    obtain ⟨ha, hpa⟩ := hpa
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
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind,
      apply_attrs_immarg _ ha, bind_ret_l] at ih ⊢
    refine (VRun_atom r (some t) e _ st v hv).trans ?_
    exact ih hpa _ vs hvs

/-- Empty argument attributes are `immarg`-only (the form `Call`'s lemmas take). -/
theorem attrOk_of_isEmpty (args : List ((dtyp × exp dtyp) × List param_attr))
    (h : args.all (fun p => p.2.isEmpty) = true) :
    args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true := by
  simp only [List.all_eq_true, List.isEmpty_iff] at h ⊢
  intro p hp; rw [h p hp]; simp

/-- **An intrinsic call instruction up to its intrinsic event** (any runner `r`), the intrinsic
counterpart of `Call.VRun_call_to_event`. A call of `@s` with `lookup_intrinsic s = some fam`,
with `immarg`-only argument attributes (`apply_attrs_immarg`), no function attribute and no operand
bundle: from a state whose locals give the
arguments the values `dvs`, the instruction reaches the `IntrinsicE` event on
`callArgs args dvs`, then `Call.callPost` (so `VRun_call_post` resumes it). -/
theorem VRun_intr_to_event {R O : Type} (r : Runner R O) (id : instr_id) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = some fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (k : Unit → CFGtop R) (st : FusedS) (dvs : List dvalue)
    (hdvs : args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some dvs) :
    TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st)
      (r.run (Vis (intrE (Intrinsic dt s (callArgs args dvs) va))
        (fun y => ITree.bind (callPost id dt anns md y) k)) st) := by
  simp only [denote_instr, operand_bundles_nil, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, hint,
    ITree.bind_eq, bind_bind, bind_ret_l, hfa, check_call_return_args]
  refine (VRun_call_args_immarg r _ args hpa _ st dvs hdvs).trans ?_
  simp only [intrinsic, ITree.trigger, bind_vis, bind_ret_l]
  refine .of_eq ?_
  simp only [callPost, hfa, bind_bind, intrE]
  congr 2; funext y; congr 1; funext res
  cases res <;> cases id <;> rfl

/-- **A memory-family intrinsic call instruction, whole** (any runner `r`, any `MemFam` family:
`llvm.mem*`, `malloc`, `free`). If `handle_intrinsicM` on `callArgs args dvs` returns the value `v`
in the memory `σ'` (`Ops.runMemE`), the instruction goes on from `σ'` with `v` written to the
instruction's local (`callWrite`: `IId x` writes `x`, `IVoid` discards `v`). No premise on `v`'s
type: `check_call_return` without return attributes or `!range` accepts any value. Shared by
`MemIntrSite` and the `malloc`/`free` call site. -/
theorem VRun_intrCall {R O : Type} (r : Runner R O) (id : instr_id) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = some fam) (hfam : MemFam fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (k : Unit → CFGtop R) (st : FusedS) (dvs : List dvalue)
    (hdvs : args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some dvs)
    (σ' : state) (v : dvalue)
    (h : Equiv.Ops.runMemE (handle_intrinsicM (Intrinsic dt s (callArgs args dvs) va)) st.1 =
      .raise_ret (σ', .inr v)) :
    TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st) (r.run (k ()) (callWrite id v (σ', st.2))) := by
  refine (VRun_intr_to_event r id dt s args anns md va fam hint hpa hfa k st dvs hdvs).trans ?_
  refine (r.intr _ _ _ va fam hint hfam _ st σ' (.inr v) (by rw [Equiv.Ops.memM_interp_eq_runMemE, h]; rfl)).trans ?_
  exact VRun_call_post r id dt anns md hfa hra hmd k _ v

/-- `VRun_intrCall` when `handle_intrinsicM` raises undefined behaviour: the instruction is UB. -/
theorem VRun_intrCall_ub {R O : Type} (r : Runner R O) (hlaw : IntrUbLaw r) (id : instr_id) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = some fam) (hfam : MemFam fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (k : Unit → CFGtop R) (st : FusedS) (dvs : List dvalue)
    (hdvs : args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some dvs)
    (msg : string)
    (h : Equiv.Ops.runMemE (handle_intrinsicM (Intrinsic dt s (callArgs args dvs) va)) st.1 = .raise_ub msg) :
    TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st) (raiseUB msg) := by
  refine (VRun_intr_to_event r id dt s args anns md va fam hint hpa hfa k st dvs hdvs).trans ?_
  exact hlaw _ _ _ va fam hint hfam _ st msg (by rw [Equiv.Ops.memM_interp_eq_runMemE, h]; rfl)

end Equiv.Sim.VIntr
