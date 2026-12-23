import Equiv.Sim.CodeCall
import Equiv.Sim.Term
import Equiv.Ops.Agg
import Equiv.Ops.Vector
import Equiv.Corr.FragmentF2
import Equiv.Bridge.MemHeapLemmas
import Equiv.Ops.MemAggLoad
import Equiv.Corr.Obligations
import Equiv.Ops.VectorElt

/-!
# The instruction, code and terminator steps of F2

F2 (`Equiv/Corr/FragmentF2.lean`) is F1 with aggregates and integer vectors in every register
position. The per-instruction relations of F0/F1 (`Instr.lean`, `CodeCall.lean`, `Term.lean`,
`Call.lean`) are stated with Vellvm's F0 evaluators `atomVal`/`opVal` (`VInstr.lean`), which have
no case for an aggregate literal or an F2 operation. This file adds the F2 evaluators and restates
the steps over them, with the F2 fragment predicates (`atomD2`, `opOkD2`, `instrOkD2`, `callOkD2`,
`phiOkD2`, `termOkD2`) in place of F0's:

* `atomVal2`: `atomVal` plus struct, array, vector and `c"…"` literals of typed atoms (built with
  `canonicalize_agg`, as `denote_exp`, `Denotation.lean:283-299`) and `zeroinitializer`
  (`default_dvalue_of_dtyp`).
* `opVal2`: `opVal` over `atomVal2`, plus `extractelement`, `insertelement`, `shufflevector`,
  `extractvalue`, `insertvalue` (`Denotation.lean:336-363`). The operations' agreement lemmas are:
  `Equiv/Ops/Vector.lean` (`arith_agree_vec` … `select_agree_vec`), `Equiv/Ops/Agg.lean`
  (`extract_agree`, `insert_agree`), `Equiv/Ops/VectorElt.lean` (`extractElement_agree`,
  `insertElement_agree`, `shuffle_agree`) and `Equiv/Ops/SelectAny.lean` (`select_agree_any`, a
  scalar `select` at any arm type, empty ones included).
* `VRun_atom2`, `VRun_op2`, `VRun_code2`, `VRun_phis2`: Vellvm's runs of the F2 evaluators, for
  every `Runner` (the F0 lemmas `VRun_atom`, `VRun_op`, `VRun_code`, `VRun_phis`).
* `opd_sim2`, `instr_sim2`, `args_sim2`: `opd_sim`, `instr_sim`, `args_sim` for F2.
* `prefix_sim2`, `code_call_sim2`, `code_first_call2`: `CodeCall.lean`'s, with `instrOkD2`.
* `call_sim2`: `call_sim` with `callOkD2` (arguments and result of any F2 register type; the F0
  conjunct "every argument is an integer" is dropped).
* `phis_sim2`, `term_sim_edge2`: `Term.lean`'s, with `phiOkD2`, `termOkD2` and `phiVals2`.

Each proof is the F0/F1 proof with the new cases discharged by the lemmas above.
`call_sim2` adds `CallF2` (`CallF1` with every argument `PlainV`: the call site's empty attribute
checks leave it as it is, by `checkAttrs_empty_tyD2`) and the F2 copies of `Call.lean`'s
`blockStep_call`/`_tail` and Vellvm's call runs over `atomVal2`. Every lemma of this file is
proved, with no `sorry`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr
open Vellvm.Utils.ListUtil (map_monad repeat_acc repeat_acc_go)
open Equiv.Bridge (PtrMap TyRel TyRelList ValRel ValRelFields ValRelElts)
open Equiv.Corr (ConstRel ConstsRel ZeroConst atomD atomD2L tyD2 tyD2L)
open LLVM2Lean.IR (Ptr Const)
open Equiv.Ops (ResultRel)
open Equiv.Corr (OpdRel ExpInstRel CodeRel InstRel TermRel PhiArgsRel PhiParamsRel codeSlots phiIds
  findBlock VPhis VBlock FnWit atomD2 opOkD2 instrOkD2 callOkD2 phiOkD2 termOkD2 tatomD2)
open LLVM2Lean.IR (Env Ctx Val Opd Inst Term Block Func Module FnId Label Ret Outcome MG LHeap Who
  SemCfg CallTarget M St instsB termB leaveB)
open FVM (Orc blockStep)

set_option autoImplicit false

namespace Equiv.Sim.InstrF2

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Vellvm's F2 evaluators -/

mutual
/-- The value of an F2 atom (`atomD2`) at type `t` in the locals `l`: `atomVal`, plus aggregate
and vector literals (`canonicalize_agg` of the fields' values, as `denote_exp`), `c"…"` literals
and `zeroinitializer` (`default_dvalue_of_dtyp`, when it is a value). -/
def atomVal2 (l : local_env) : Option dtyp → exp dtyp → Option dvalue
  | _, EXP_Struct es => (atomVal2L l es).map
      (fun vs => canonicalize_agg (DTYPE_Struct false (es.map Prod.fst)) vs)
  | _, EXP_Array es => (atomVal2L l es).map (fun vs => canonicalize_agg (array_typ_of_texps false es) vs)
  | _, EXP_Vector es => (atomVal2L l es).map (fun vs => canonicalize_agg (array_typ_of_texps true es) vs)
  | _, EXP_Cstring es => (atomVal2L l es).map (fun vs => DVALUE_Array false vs)
  | some dt, EXP_Zero_initializer =>
      match default_dvalue_of_dtyp dt with
      | raise_ret v => some v
      | _ => none
  | t, e => atomVal l t e
/-- `atomVal2` on typed atoms, in order. -/
def atomVal2L (l : local_env) : List (dtyp × exp dtyp) → Option (List dvalue)
  | [] => some []
  | (t, e) :: r =>
      match atomVal2 l (some t) e, atomVal2L l r with
      | some v, some vs => some (v :: vs)
      | _, _ => none
end

/-- The `EOU` result of an F2 operation (`opOkD2 false`) whose operands are F2 atoms: `opVal` over
`atomVal2`, plus the element, shuffle and aggregate operations (`Denotation.lean:336-363`). -/
def opVal2 (l : local_env) : exp dtyp → Option (EOU dvalue)
  | OP_IBinop iop dt a b => do
      let v1 ← atomVal2 l (some dt) a
      let v2 ← atomVal2 l (some dt) b
      pure (eval_iop iop dt v1 v2)
  | OP_ICmp ss c dt a b => do
      let v1 ← atomVal2 l (some dt) a
      let v2 ← atomVal2 l (some dt) b
      pure (Vellvm.Semantics.Operations.Compare.eval_icmp ss c dt v1 v2)
  | OP_Conversion (CONV_Pure c) dt a dt' => do
      let v ← atomVal2 l (some dt) a
      pure (Vellvm.Semantics.Operations.Conversion.convert_pure c dt v dt')
  | OP_Select _ (dt, c) (dt1, a) (dt2, b) => do
      let vc ← atomVal2 l (some dt) c
      let v1 ← atomVal2 l (some dt1) a
      let v2 ← atomVal2 l (some dt2) b
      pure (Vellvm.Semantics.Operations.Select.eval_select vc dt1 v1 v2)
  | OP_ExtractElement (dtv, v) (dti, i) => do
      let a ← atomVal2 l (some dtv) v
      let b ← atomVal2 l (some dti) i
      pure (extract_element a b)
  | OP_InsertElement (dtv, v) (dte, e) (dti, i) => do
      let a ← atomVal2 l (some dtv) v
      let x ← atomVal2 l (some dte) e
      let b ← atomVal2 l (some dti) i
      pure (do let xb ← dvalue_to_dvalue_base x; insert_element dtv a (DVALUE_Base xb) b)
  | OP_ShuffleVector (d1, v1) (d2, v2) (dm, mk) => do
      let a ← atomVal2 l (some d1) v1
      let b ← atomVal2 l (some d2) v2
      let c ← atomVal2 l (some dm) mk
      pure (shuffle_vector d1 a b c)
  | OP_ExtractValue (dt, v) idxs => do
      let a ← atomVal2 l (some dt) v
      pure (extract_value dt a (idxs.map Vellvm.Semantics.Attributes.denote_int_syntax))
  | OP_InsertValue (dt, v) (de, e) idxs => do
      let a ← atomVal2 l (some dt) v
      let x ← atomVal2 l (some de) e
      pure (insert_value dt a x (idxs.map Vellvm.Semantics.Attributes.denote_int_syntax))
  | _ => none

/-- `instrLocals` over `opVal2`. -/
def instrLocals2 (l : local_env) : (instr_id × instr dtyp) × List (metadata dtyp) → Option local_env
  | ((IId id, INSTR_Op op), _) =>
      match opVal2 l op with
      | some (raise_ret v) => some (Maps.add id v l)
      | _ => none
  | _ => none

/-- `codeLocals` over `opVal2`. -/
def codeLocals2 (l : local_env) : code dtyp → Option local_env
  | [] => some l
  | i :: c => (instrLocals2 l i).bind (fun l' => codeLocals2 l' c)

/-- `phiVals` over `atomVal2`. -/
def phiVals2 (l : local_env) (f : block_id) : List ((local_id × phi dtyp) × List (metadata dtyp)) →
    Option (List (local_id × dvalue))
  | [] => some []
  | ((id, Phi _ dt args), _) :: ps =>
      match Vellvm.Utils.Assoc.assoc f args with
      | some op =>
          match atomVal2 l (some dt) op, phiVals2 l f ps with
          | some v, some vs => some ((id, v) :: vs)
          | _, _ => none
      | none => none

/-! ## Vellvm's runs of the F2 evaluators -/

/-! Denotations of the F2 atoms and operations. -/

theorem withCall_ret' {T : Type} (x : T) : (withCall (ITree.Ret x : MCFGtop T) : CFGtop T) = ITree.Ret x := by
  simp only [withCall, translate_ret]

theorem withCall_map_monad (es : List (dtyp × exp dtyp)) :
    (withCall (map_monad (fun te => denote_exp (some te.1) te.2) es) : CFGtop (List dvalue)) =
      map_monad (fun te => denote_exp' (some te.1) te.2) es := by
  induction es with
  | nil => simp only [map_monad, ITree.pure_eq, withCall_ret']
  | cons a es ih =>
    simp only [map_monad, ITree.bind_eq, ITree.pure_eq, withCall_bind, withCall_ret', ih, denote_exp']

theorem denote_exp'_struct (t : Option dtyp) (es : List (dtyp × exp dtyp)) :
    denote_exp' t (EXP_Struct es) = ITree.bind (map_monad (fun te => denote_exp' (some te.1) te.2) es)
      (fun vs => ITree.Ret (canonicalize_agg (DTYPE_Struct false (es.map Prod.fst)) vs)) := by
  rw [← withCall_map_monad]
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, ITree.pure_eq, withCall_ret']

theorem denote_exp'_array (t : Option dtyp) (es : List (dtyp × exp dtyp)) :
    denote_exp' t (EXP_Array es) = ITree.bind (map_monad (fun te => denote_exp' (some te.1) te.2) es)
      (fun vs => ITree.Ret (canonicalize_agg (array_typ_of_texps false es) vs)) := by
  rw [← withCall_map_monad]
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, ITree.pure_eq, withCall_ret']

theorem denote_exp'_vector (t : Option dtyp) (es : List (dtyp × exp dtyp)) :
    denote_exp' t (EXP_Vector es) = ITree.bind (map_monad (fun te => denote_exp' (some te.1) te.2) es)
      (fun vs => ITree.Ret (canonicalize_agg (array_typ_of_texps true es) vs)) := by
  rw [← withCall_map_monad]
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, ITree.pure_eq, withCall_ret']

theorem denote_exp'_cstring (t : Option dtyp) (es : List (dtyp × exp dtyp)) :
    denote_exp' t (EXP_Cstring es) = ITree.bind (map_monad (fun te => denote_exp' (some te.1) te.2) es)
      (fun vs => ITree.Ret (DVALUE_Array false vs)) := by
  rw [← withCall_map_monad]
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, ITree.pure_eq, withCall_ret']

theorem denote_exp'_zero (dt : dtyp) :
    denote_exp' (some dt) EXP_Zero_initializer = EOU_to_itree (default_dvalue_of_dtyp dt) := by
  simp only [denote_exp', denote_exp]; exact withCall_EOU _

mutual
theorem VRun_atom2' {R O : Type} (r : Runner R O) (t : Option dtyp) (e : exp dtyp) (k : dvalue → CFGtop R)
    (s : FusedS) (v : dvalue) (h : atomVal2 (locals s) t e = some v) :
    TauTo (r.run (ITree.bind (denote_exp' t e) k) s) (r.run (k v) s) := by
  cases e with
  | EXP_Struct es =>
    rw [atomVal2.eq_1, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    rw [denote_exp'_struct, bind_bind]
    refine (VRun_atom2L r es _ s vs hvs).trans (.of_eq ?_)
    rw [bind_ret_l]
  | EXP_Array es =>
    rw [atomVal2.eq_2, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    rw [denote_exp'_array, bind_bind]
    refine (VRun_atom2L r es _ s vs hvs).trans (.of_eq ?_)
    rw [bind_ret_l]
  | EXP_Vector es =>
    rw [atomVal2.eq_3, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    rw [denote_exp'_vector, bind_bind]
    refine (VRun_atom2L r es _ s vs hvs).trans (.of_eq ?_)
    rw [bind_ret_l]
  | EXP_Cstring es =>
    rw [atomVal2.eq_4, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    rw [denote_exp'_cstring, bind_bind]
    refine (VRun_atom2L r es _ s vs hvs).trans (.of_eq ?_)
    rw [bind_ret_l]
  | EXP_Zero_initializer =>
    cases t with
    | none => simp [atomVal2, atomVal] at h
    | some dt =>
      rw [atomVal2.eq_5] at h
      rw [denote_exp'_zero]
      split at h
      · rename_i w hw; cases h; rw [hw, VRun_EOU_ret]; exact .refl _
      all_goals cases h
  | _ =>
    refine VRun_atom r t _ k s v ?_
    rwa [atomVal2.eq_6 _ _ _ (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
      (by intro _ h; cases h) (by intro _ _ h; cases h)] at h
theorem VRun_atom2L {R O : Type} (r : Runner R O) (es : List (dtyp × exp dtyp)) (k : List dvalue → CFGtop R)
    (s : FusedS) (vs : List dvalue) (h : atomVal2L (locals s) es = some vs) :
    TauTo (r.run (ITree.bind (map_monad (fun te => denote_exp' (some te.1) te.2) es) k) s) (r.run (k vs) s) := by
  match es, h with
  | [], h =>
    simp only [atomVal2L, Option.some.injEq] at h; subst h
    simp only [map_monad, ITree.pure_eq, bind_ret_l]; exact .refl _
  | (t, e) :: es, h =>
    rw [atomVal2L] at h
    split at h
    · rename_i v vs' hv hvs
      cases h
      simp only [map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind]
      refine (VRun_atom2' r (some t) e _ s v hv).trans ?_
      refine (VRun_atom2L r es _ s vs' hvs).trans (.of_eq ?_)
      simp only [bind_ret_l]
    · cases h
end

/-- Binding after an `EOU` that is not a value does not depend on the continuation. -/
theorem EOU_to_itree_irrel {X Y : Type} (r : EOU X) (hr : ∀ v, r ≠ raise_ret v) {g g' : X → CFGtop Y} :
    ITree.bind (EOU_to_itree r : CFGtop X) g = ITree.bind (EOU_to_itree r) g' := by
  cases r with
  | raise_ret v => exact absurd rfl (hr v)
  | _ => exact (bind_void _ _).trans (bind_void _ _).symm

theorem denote_exp'_extractelement (dtv dti : dtyp) (v i : exp dtyp) :
    denote_exp' none (OP_ExtractElement (dtv, v) (dti, i)) =
      ITree.bind (denote_exp' (some dtv) v) (fun a => ITree.bind (denote_exp' (some dti) i) (fun b =>
        EOU_to_itree (extract_element a b))) := by
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, withCall_EOU]

theorem denote_exp'_insertelement (dtv dte dti : dtyp) (v e i : exp dtyp) :
    denote_exp' none (OP_InsertElement (dtv, v) (dte, e) (dti, i)) =
      ITree.bind (denote_exp' (some dtv) v) (fun a => ITree.bind (denote_exp' (some dte) e) (fun x =>
        ITree.bind (EOU_to_itree (dvalue_to_dvalue_base x)) (fun xb =>
        ITree.bind (denote_exp' (some dti) i) (fun b =>
        EOU_to_itree (insert_element dtv a (DVALUE_Base xb) b))))) := by
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, withCall_EOU, bind_bind]

theorem denote_exp'_shuffle (d1 d2 dm : dtyp) (v1 v2 mk : exp dtyp) :
    denote_exp' none (OP_ShuffleVector (d1, v1) (d2, v2) (dm, mk)) =
      ITree.bind (denote_exp' (some d1) v1) (fun a => ITree.bind (denote_exp' (some d2) v2) (fun b =>
        ITree.bind (denote_exp' (some dm) mk) (fun c => EOU_to_itree (shuffle_vector d1 a b c)))) := by
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, withCall_EOU]

theorem denote_exp'_extractvalue (dt : dtyp) (v : exp dtyp) (idxs : List int_syntax) :
    denote_exp' none (OP_ExtractValue (dt, v) idxs) =
      ITree.bind (denote_exp' (some dt) v) (fun a =>
        EOU_to_itree (extract_value dt a (idxs.map Vellvm.Semantics.Attributes.denote_int_syntax))) := by
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, withCall_EOU]

theorem denote_exp'_insertvalue (dt de : dtyp) (v e : exp dtyp) (idxs : List int_syntax) :
    denote_exp' none (OP_InsertValue (dt, v) (de, e) idxs) =
      ITree.bind (denote_exp' (some dt) v) (fun a => ITree.bind (denote_exp' (some de) e) (fun x =>
        EOU_to_itree (insert_value dt a x (idxs.map Vellvm.Semantics.Attributes.denote_int_syntax)))) := by
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, withCall_EOU]

/-- `VRun_atom` for `atomVal2`. -/
theorem VRun_atom2 {R O : Type} (r : Runner R O) (t : Option dtyp) (e : exp dtyp) (k : dvalue → CFGtop R)
    (s : FusedS) (v : dvalue) (h : atomVal2 (locals s) t e = some v) :
    TauTo (r.run (ITree.bind (denote_exp' t e) k) s) (r.run (k v) s) :=
  VRun_atom2' r t e k s v h

/-- `VRun_op` for `opVal2`. -/
theorem VRun_op2 {R O : Type} (r : Runner R O) (op : exp dtyp) (k : dvalue → CFGtop R)
    (s : FusedS) (res : EOU dvalue) (h : opVal2 (locals s) op = some res) :
    TauTo (r.run (ITree.bind (denote_exp' none op) k) s) (r.run (ITree.bind (EOU_to_itree res) k) s) := by
  unfold opVal2 at h
  split at h
  · rename_i iop dt a b
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v1, h1, v2, h2, rfl⟩ := h
    rw [denote_exp'_ibinop, bind_bind]
    refine (VRun_atom2 r _ _ _ s v1 h1).trans ?_
    rw [bind_bind]
    exact VRun_atom2 r _ _ _ s v2 h2
  · rename_i ss c dt a b
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v1, h1, v2, h2, rfl⟩ := h
    rw [denote_exp'_icmp, bind_bind]
    refine (VRun_atom2 r _ _ _ s v1 h1).trans ?_
    rw [bind_bind]
    exact VRun_atom2 r _ _ _ s v2 h2
  · rename_i c dt a dt'
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, h1, rfl⟩ := h
    rw [denote_exp'_conv, bind_bind]
    exact VRun_atom2 r _ _ _ s v h1
  · rename_i fm dt c dt1 a dt2 b
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨vc, hc, v1, h1, v2, h2, rfl⟩ := h
    rw [denote_exp'_select, bind_bind]
    refine (VRun_atom2 r _ _ _ s vc hc).trans ?_
    rw [bind_bind]
    refine (VRun_atom2 r _ _ _ s v1 h1).trans ?_
    rw [bind_bind]
    exact VRun_atom2 r _ _ _ s v2 h2
  · rename_i dtv v dti i
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rw [denote_exp'_extractelement, bind_bind]
    refine (VRun_atom2 r _ _ _ s a ha).trans ?_
    rw [bind_bind]
    exact VRun_atom2 r _ _ _ s b hb
  · rename_i dtv v dte e dti i
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, x, hx, b, hb, rfl⟩ := h
    rw [denote_exp'_insertelement, bind_bind]
    refine (VRun_atom2 r _ _ _ s a ha).trans ?_
    rw [bind_bind]
    refine (VRun_atom2 r _ _ _ s x hx).trans ?_
    rw [EOU_to_itree_bind, bind_bind]
    cases hxb : dvalue_to_dvalue_base x with
    | raise_ret xb =>
      simp only [VRun_EOU_ret]
      rw [bind_bind]
      refine (VRun_atom2 r _ _ _ s b hb).trans (.of_eq ?_)
      simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l]
    | raise_error m =>
      exact .of_eq (by rw [bind_bind]; exact congrArg (r.run · s) (EOU_to_itree_irrel (raise_error m) (fun _ h => nomatch h)))
    | raise_oom m =>
      exact .of_eq (by rw [bind_bind]; exact congrArg (r.run · s) (EOU_to_itree_irrel (raise_oom m) (fun _ h => nomatch h)))
    | raise_ub m =>
      exact .of_eq (by rw [bind_bind]; exact congrArg (r.run · s) (EOU_to_itree_irrel (raise_ub m) (fun _ h => nomatch h)))
  · rename_i d1 v1 d2 v2 dm mk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
    rw [denote_exp'_shuffle, bind_bind]
    refine (VRun_atom2 r _ _ _ s a ha).trans ?_
    rw [bind_bind]
    refine (VRun_atom2 r _ _ _ s b hb).trans ?_
    rw [bind_bind]
    exact VRun_atom2 r _ _ _ s c hc
  · rename_i dt v idxs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    rw [denote_exp'_extractvalue, bind_bind]
    exact VRun_atom2 r _ _ _ s a ha
  · rename_i dt v de e idxs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, x, hx, rfl⟩ := h
    rw [denote_exp'_insertvalue, bind_bind]
    refine (VRun_atom2 r _ _ _ s a ha).trans ?_
    rw [bind_bind]
    exact VRun_atom2 r _ _ _ s x hx
  · cases h

theorem VRun_instr2 {R O : Type} (r : Runner R O) (i : (instr_id × instr dtyp) × List (metadata dtyp))
    (va : Option _) (k : Unit → CFGtop R) (s : FusedS) (l' : local_env) (h : instrLocals2 (locals s) i = some l') :
    TauTo (r.run (ITree.bind (denote_instr i va) k) s) (r.run (k ()) (withLocals s l')) := by
  unfold instrLocals2 at h
  split at h
  · rename_i id op md
    split at h
    · rename_i v hv
      cases h
      rw [denote_instr_op, bind_bind]
      refine (VRun_op2 r op _ s _ hv).trans ?_
      rw [VRun_EOU_ret, bind_bind, lwrite_eq, bind_vis]
      refine (r.write _ _ _ s).trans (.of_eq ?_)
      simp only [bind_ret_l]
    · cases h
  · cases h

theorem VRun_phis_read2 {R O : Type} (r : Runner R O) (f : block_id)
    (ps : List ((local_id × phi dtyp) × List (metadata dtyp))) (k : List (local_id × dvalue) → CFGtop R)
    (s : FusedS) (vs : List (local_id × dvalue)) (h : phiVals2 (locals s) f ps = some vs) :
    TauTo (r.run (ITree.bind (map_monad (denote_phi f) ps) k) s) (r.run (k vs) s) := by
  induction ps generalizing vs k with
  | nil => cases h; simp only [map_monad, ITree.pure_eq, bind_ret_l]; exact .refl _
  | cons p ps ih =>
    obtain ⟨⟨id, ⟨fm, dt, args⟩⟩, md⟩ := p
    unfold phiVals2 at h
    split at h
    · rename_i op hop
      split at h
      · rename_i v vs' hv hvs
        cases h
        simp only [map_monad, denote_phi, hop, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
        refine (VRun_atom2 r _ _ _ s v hv).trans ?_
        exact ih _ vs' hvs
      · cases h
    · cases h

/-- `VRun_code` for `codeLocals2`. -/
theorem VRun_code2 {R O : Type} (r : Runner R O) (c : code dtyp) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (l' : local_env) (h : codeLocals2 (locals s) c = some l') :
    TauTo (r.run (ITree.bind (denote_code c va) k) s) (r.run (k ()) (withLocals s l')) := by
  induction c generalizing s with
  | nil => cases h; rw [denote_code_nil, bind_ret_l]; exact .refl _
  | cons i c ih =>
    simp only [codeLocals2, Option.bind_eq_some_iff] at h
    obtain ⟨l₁, h₁, h₂⟩ := h
    rw [denote_code_cons, bind_bind]
    refine (VRun_instr2 r i va _ s l₁ h₁).trans ?_
    have := ih (withLocals s l₁) (by simpa using h₂)
    simpa using this

/-- `VRun_phis` for `phiVals2`. -/
theorem VRun_phis2 {R O : Type} (r : Runner R O) (f : block_id)
    (ps : List ((local_id × phi dtyp) × List (metadata dtyp))) (k : Unit → CFGtop R)
    (s : FusedS) (vs : List (local_id × dvalue)) (h : phiVals2 (locals s) f ps = some vs) :
    TauTo (r.run (ITree.bind (denote_phis f ps) k) s)
      (r.run (k ()) (withLocals s (addAll (locals s) vs))) := by
  simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  refine (VRun_phis_read2 r f ps _ s vs h).trans ?_
  exact VRun_phis_write r vs (k ()) s

/-! ## Constants: `zeroinitializer` and aggregate literals -/

theorem repeat_acc_go_eq {A : Type} (x : A) : ∀ (acc : List A) (k : Nat),
    repeat_acc_go x acc k = acc.reverse ++ List.replicate k x
  | acc, 0 => by simp [repeat_acc_go]
  | acc, k + 1 => by
    rw [repeat_acc_go, repeat_acc_go_eq x (x :: acc) k]
    simp [List.replicate_succ]

theorem repeat_acc_eq {A : Type} (x : A) (k : Nat) : repeat_acc x k = List.replicate k x := by
  simp [repeat_acc, repeat_acc_go_eq]

theorem ValRelElts.replicate {ι : PtrMap} {dt : dtyp} {v : dvalue} {w : Val} (h : ValRel ι dt v w) :
    ∀ k, ValRelElts ι dt (List.replicate k v) (List.replicate k w)
  | 0 => .nil _
  | k + 1 => .cons h (ValRelElts.replicate h k)

/-- The leaves of `Val.zeroOf`. -/
abbrev zL : LLVM2Lean.IR.Leaves := ⟨fun _ => .val 0, .val Ptr.null⟩

theorem zero_int {ι : PtrMap} (sz : positive) :
    default_dvalue_of_dtyp (.DTYPE_Base (.DTYPE_I sz)) = raise_ret (DVALUE_Base (DVALUE_I sz (Integers.zero sz))) ∧
    ValRel ι (.DTYPE_Base (.DTYPE_I sz)) (DVALUE_Base (DVALUE_I sz (Integers.zero sz))) (Val.zeroOf (.int sz.toNat)) := by
  refine ⟨by rw [default_dvalue_of_dtyp.eq_def]; rfl, ?_⟩
  have := ValRel.int (ι := ι) sz (Integers.zero sz)
  rw [Equiv.Bridge.Int.toBV_zero] at this
  exact this

mutual
theorem zero_rel {ι : PtrMap} : ∀ {dt : dtyp} {t : LLVM2Lean.IR.Ty}, TyRel dt t → tyD2 dt = true →
    ∃ dv, default_dvalue_of_dtyp dt = raise_ret dv ∧ ValRel ι dt dv (Val.zeroOf t)
  | _, _, .int sz, _ => ⟨_, zero_int sz⟩
  | _, _, .byte _, hd | _, _, .ptr, hd | _, _, .void, hd | _, _, .fp _ _ _, hd => by simp [tyD2] at hd
  | _, _, .struct p dts ts h, hd => by
    cases p
    · obtain ⟨vs, hvs, hr⟩ := zero_relL h (by simpa [tyD2] using hd)
      refine ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; simp only [hvs]; rfl, ?_⟩
      exact .struct false dts vs _ hr
    · simp [tyD2] at hd
  | _, _, .arr n dt t h, hd => by
    obtain ⟨dv, hdv, hr⟩ := zero_rel (ι := ι) h (by simpa [tyD2] using hd)
    refine ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; simp only [hdv]; rfl, ?_⟩
    rw [repeat_acc_eq, Equiv.Bridge.N_to_nat_safe_eq]; simp only [Val.zeroOf, Val.fill]
    exact .arr n dt t _ _ h (by simp) (ValRelElts.replicate hr _)
  | _, _, .vec n dt t h, hd => by
    cases h with
    | int sz =>
      obtain ⟨hdv, hr⟩ := zero_int (ι := ι) sz
      refine ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; simp only [hdv]; rfl, ?_⟩
      rw [repeat_acc_eq, Equiv.Bridge.N_to_nat_safe_eq]; simp only [Val.zeroOf, Val.fill]
      exact .vec n _ _ _ _ (.int sz) (by simp) (ValRelElts.replicate hr _)
    | _ => simp [tyD2] at hd
theorem zero_relL {ι : PtrMap} : ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty}, TyRelList dts ts → tyD2L dts = true →
    ∃ vs, map_monad default_dvalue_of_dtyp dts = raise_ret vs ∧ ValRelFields ι dts vs (Val.fillList zL ts)
  | _, _, .nil, _ => ⟨[], rfl, .nil⟩
  | _, _, .cons h hs, hd => by
    simp only [tyD2L, Bool.and_eq_true] at hd
    obtain ⟨v, hv, hr⟩ := zero_rel (ι := ι) h hd.1
    obtain ⟨vs, hvs, hrs⟩ := zero_relL (ι := ι) hs hd.2
    refine ⟨v :: vs, by simp only [map_monad, hv, hvs]; rfl, .cons hr hrs⟩
end
theorem atomVal2_atomD (l : local_env) (t : Option dtyp) (e : exp dtyp) (h : atomD e = true) :
    atomVal2 l t e = atomVal l t e := by
  cases e <;> simp [atomD] at h <;> simp [atomVal2]

theorem elts_of_fields {ι : PtrMap} {de : dtyp} : ∀ {es : List (dtyp × exp dtyp)} {vs : List dvalue} {ws : List Val},
    ValRelFields ι (es.map Prod.fst) vs ws → (∀ x ∈ es, x.1 = de) → ValRelElts ι de vs ws
  | [], _, _, .nil, _ => .nil _
  | x :: es, _, _, .cons h hs, he => by
    have h1 := he x (by simp); subst h1
    exact .cons h (elts_of_fields hs (fun y hy => he y (by simp [hy])))

theorem fields_length {ι : PtrMap} : ∀ {dts : List dtyp} {vs : List dvalue} {ws : List Val},
    ValRelFields ι dts vs ws → vs.length = dts.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ hs => by simp [fields_length hs]

/-- Canonicalising an array/vector literal at the type read off its elements. -/
theorem canon_arr {ι : PtrMap} {b : Bool} {n : N} {de : dtyp} {es : List (dtyp × exp dtyp)}
    {vs : List dvalue} {w : Val} (hl : n.toNat = es.length) (he : ∀ x ∈ es, x.1 = de)
    (hvl : vs.length = es.length)
    (h : ValRel ι (.DTYPE_Array b n de) (.DVALUE_Array b vs) w) :
    ValRel ι (.DTYPE_Array b n de) (canonicalize_agg (array_typ_of_texps b es) vs) w := by
  cases es with
  | nil =>
    have : vs = [] := List.eq_nil_of_length_eq_zero hvl
    subst this
    have hc : canonicalize_agg (array_typ_of_texps b []) [] = .DVALUE_Array b [] := by
      simp [canonicalize_agg, agg_is_poison, array_typ_of_texps, dtyp_is_empty, N.of_nat]; rfl
    rw [hc]; exact h
  | cons x es =>
    have hx := he x (by simp)
    have hT : array_typ_of_texps b (x :: es) = .DTYPE_Array b n de := by
      simp only [array_typ_of_texps, hx]
      congr 1
      rw [Equiv.Bridge.Num.N_of_nat_eq, hl.symm]; exact Equiv.Bridge.Num.N_ofNat_toNat n
    rw [hT]; exact ValRel.canonicalize_agg h

section Const
variable {H : Type} [LHeap H] [Who]

mutual
theorem const_sim2 {ι : PtrMap} {m : Module} {l : local_env} :
    ∀ {dt : dtyp} {e : exp dtyp} {c : Const}, ConstRel m dt e c → atomD2 e = true → tyD2 dt = true →
    ∃ (dv : dvalue) (w : Val), atomVal2 l (some dt) e = some dv ∧
      (Const.eval c : MG H Val) = pure w ∧ ValRel ι dt dv w
  | _, _, _, .int (sz := sz) (x := x), _, _ => by
    refine ⟨_, _, rfl, by simp [Const.eval]; rfl, ?_⟩
    have := ValRel.int (ι := ι) sz (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax x))
    rw [Equiv.Bridge.Int.toBV_repr] at this
    exact this
  | _, _, _, .bool (b := b), _, _ => by
    cases b
    · exact ⟨_, _, rfl, by simp [Const.eval]; rfl, ValRel.int (ι := ι) .xH Vellvm.Semantics.VellvmIntegers.zero⟩
    · exact ⟨_, _, rfl, by simp [Const.eval]; rfl, ValRel.int (ι := ι) .xH Vellvm.Semantics.VellvmIntegers.one⟩
  | _, _, _, .undef ht, _, _ =>
    ⟨_, _, rfl, by simp [Const.eval], Equiv.Ops.ValRel.poisonOfDtyp ht⟩
  | _, _, _, .poison ht, _, _ =>
    ⟨_, _, rfl, by simp [Const.eval], Equiv.Ops.ValRel.poisonOfDtyp ht⟩
  | _, _, _, .zero ht hz, _, hd => by
    obtain ⟨dv, hdv, hr⟩ := zero_rel (ι := ι) ht hd
    refine ⟨dv, _, by simp [atomVal2, hdv], ?_, hr⟩
    cases hz with
    | zero => simp
    | int w => cases ht; simp [Const.eval]; rfl
    | null => cases ht; simp [tyD2] at hd
  | _, _, _, .struct (dts := dts) (fs := fs) (cs := cs) hdts hcs, ha, hd => by
    obtain ⟨vs, ws, hv, hw, hr⟩ := consts_sim2 (ι := ι) (l := l) hcs (by simpa [atomD2] using ha)
    subst hdts
    refine ⟨canonicalize_agg (DTYPE_Struct false (fs.map Prod.fst)) vs, .agg ws, by simp [atomVal2, hv],
      by simp [Const.eval, hw], ValRel.canonicalize_agg ?_⟩
    exact .struct false _ vs ws hr
  | _, _, _, .array (n := n) (de := de) (es := es) ht he hne hl hcs, ha, hd => by
    obtain ⟨vs, ws, hv, hw, hr⟩ := consts_sim2 (ι := ι) (l := l) hcs (by simpa [atomD2] using ha)
    refine ⟨canonicalize_agg (array_typ_of_texps false es) vs, .agg ws, by simp [atomVal2, hv],
      by simp [Const.eval, hw], ?_⟩
    have hvl := fields_length hr; simp at hvl
    exact canon_arr hl he hvl (.arr n de _ vs ws ht (by omega) (elts_of_fields hr he))
  | _, _, _, .vector (n := n) (de := de) (es := es) ht he hl hcs, ha, hd => by
    obtain ⟨vs, ws, hv, hw, hr⟩ := consts_sim2 (ι := ι) (l := l) hcs (by simpa [atomD2] using ha)
    refine ⟨canonicalize_agg (array_typ_of_texps true es) vs, .vec ws, by simp [atomVal2, hv],
      by simp [Const.eval, hw], ?_⟩
    have hvl := fields_length hr; simp at hvl
    exact canon_arr hl he hvl (.vec n de _ vs ws ht (by omega) (elts_of_fields hr he))
  | _, _, _, .cstring (n := n) (de := de) (es := es) ht he hl hcs, ha, hd => by
    obtain ⟨vs, ws, hv, hw, hr⟩ := consts_sim2 (ι := ι) (l := l) hcs (by simpa [atomD2] using ha)
    refine ⟨DVALUE_Array false vs, .agg ws, by simp [atomVal2, hv], by simp [Const.eval, hw], ?_⟩
    have hvl := fields_length hr; simp at hvl
    exact .arr n de _ vs ws ht (by omega) (elts_of_fields hr he)
  | _, _, _, .null, _, hd => by simp [tyD2] at hd
  | _, _, _, .fp .., ha, _ => by simp [atomD2, atomD] at ha
  | _, _, _, .func .., ha, _ => by simp [atomD2, atomD] at ha
  | _, _, _, .global .., ha, _ => by simp [atomD2, atomD] at ha
  | _, _, _, .decl .., ha, _ => by simp [atomD2, atomD] at ha
  | _, _, _, .packedStruct .., ha, _ => by simp [atomD2, atomD] at ha
  | _, _, _, .splat .., ha, _ => by simp [atomD2, atomD] at ha
theorem consts_sim2 {ι : PtrMap} {m : Module} {l : local_env} :
    ∀ {es : List (dtyp × exp dtyp)} {cs : List Const}, ConstsRel m es cs → atomD2L es = true →
    ∃ (vs : List dvalue) (ws : List Val), atomVal2L l es = some vs ∧
      (Const.evalList cs : MG H (List Val)) = pure ws ∧ ValRelFields ι (es.map Prod.fst) vs ws
  | _, _, .nil, _ => ⟨[], [], rfl, by simp [Const.evalList], .nil⟩
  | _, _, .cons hc hcs, ha => by
    simp only [atomD2L, Bool.and_eq_true] at ha
    obtain ⟨v, w, hv, hw, hr⟩ := const_sim2 (ι := ι) (l := l) hc ha.1.2 ha.1.1
    obtain ⟨vs, ws, hvs, hws, hrs⟩ := consts_sim2 (ι := ι) (l := l) hcs ha.2
    exact ⟨v :: vs, w :: ws, by simp [atomVal2L, hv, hvs], by simp [Const.evalList, hw, hws], .cons hr hrs⟩
end
end Const

/-! ## Helpers for `instr_sim2` -/

section Helpers
open Equiv.Corr (opOkD)

/-- On F0/F1 operations (`opOkD false`), `opVal2` is `opVal`. -/
theorem opVal2_opVal (l : Vellvm.Semantics.Handlers.Local.local_env) (e : exp dtyp) (h : opOkD false e = true) :
    opVal2 l e = opVal l e := by
  cases e with
  | OP_IBinop _ _ a b =>
    simp only [opOkD, Bool.and_eq_true] at h
    simp [opVal2, opVal, atomVal2_atomD _ _ _ h.1.2, atomVal2_atomD _ _ _ h.2]
  | OP_ICmp _ _ _ a b =>
    simp only [opOkD, Bool.and_eq_true] at h
    simp [opVal2, opVal, atomVal2_atomD _ _ _ h.1.2, atomVal2_atomD _ _ _ h.2]
  | OP_Conversion c _ a _ =>
    cases c with
    | CONV_Pure c => ?_
    | _ => simp [opOkD] at h
    have ha : atomD a = true := by
      cases c <;> simp_all [opOkD]
    simp [opVal2, opVal, atomVal2_atomD _ _ _ ha]
  | OP_Select _ c x y =>
    obtain ⟨_, c⟩ := c; obtain ⟨_, x⟩ := x; obtain ⟨_, y⟩ := y
    simp only [opOkD, Equiv.Corr.intAtomD, Bool.and_eq_true] at h
    simp [opVal2, opVal, atomVal2_atomD _ _ _ h.1.1.2, atomVal2_atomD _ _ _ h.1.2.2,
      atomVal2_atomD _ _ _ h.2.2]
  | _ => simp [opOkD] at h

section NoOom
open LLVM2Lean.IR (Val Outcome Ty)

/-- An `Except Outcome` result that is not `.oom`. -/
def NoOom {α : Type} (x : Except Outcome α) : Prop := x ≠ .error .oom

theorem NoOom.pure {α : Type} (a : α) : NoOom (Pure.pure a : Except Outcome α) := by
  simp [NoOom, Pure.pure, Except.pure]

theorem NoOom.bind {α β : Type} {x : Except Outcome α} {f : α → Except Outcome β}
    (hx : NoOom x) (hf : ∀ a, NoOom (f a)) : NoOom (x >>= f) := by
  cases x with
  | error e => simpa [NoOom, Bind.bind, Except.bind] using hx
  | ok a => exact hf a

theorem NoOom.illFormed {α : Type} (s : String) :
    NoOom (LLVM2Lean.IR.throwIllFormed s : Except Outcome α) := by
  simp [NoOom, LLVM2Lean.IR.throwIllFormed, throwThe, MonadExceptOf.throw]

theorem NoOom.ub {α : Type} (s : String) : NoOom (throwThe Outcome (.ub s) : Except Outcome α) := by
  simp [NoOom, throwThe, MonadExceptOf.throw]

theorem NoOom.ite {α : Type} {c : Prop} [Decidable c] {x y : Except Outcome α}
    (hx : NoOom x) (hy : NoOom y) : NoOom (if c then x else y) := by
  split <;> assumption

theorem NoOom.mapM {α β : Type} {f : α → Except Outcome β} (hf : ∀ a, NoOom (f a)) :
    ∀ l : List α, NoOom (l.mapM f)
  | [] => NoOom.pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact NoOom.bind (hf a) fun _ => NoOom.bind (NoOom.mapM hf l) fun _ => NoOom.pure _

theorem NoOom.asInt (w : Nat) (a : Val) : NoOom (Val.asInt (m := Except Outcome) w a) := by
  cases a <;> simp only [Val.asInt] <;> first | exact NoOom.illFormed _ | skip
  split
  · exact NoOom.pure _
  · exact NoOom.illFormed _

theorem NoOom.asIntLanes (w : Nat) (a : Val) : NoOom (Val.asIntLanes (m := Except Outcome) w a) := by
  cases a <;> simp only [Val.asIntLanes] <;> first | exact NoOom.illFormed _ | exact NoOom.mapM (NoOom.asInt w) _

theorem NoOom.asVec (a : Val) : NoOom (Val.asVec (m := Except Outcome) a) := by
  cases a <;> simp only [Val.asVec] <;> first | exact NoOom.illFormed _ | exact NoOom.pure _

theorem NoOom.asAgg (a : Val) : NoOom (Val.asAgg (m := Except Outcome) a) := by
  cases a <;> simp only [Val.asAgg] <;> first | exact NoOom.illFormed _ | exact NoOom.pure _

theorem NoOom.binOp (op : LLVM2Lean.IR.IBinOp) (fl : LLVM2Lean.IR.IFlags) (w : Nat) (a b : Val) :
    NoOom (Val.binOp (m := Except Outcome) op fl w a b) := by
  have hrun : ∀ x y : LLVM2Lean.IR.PVal w, NoOom (op.run (m := Except Outcome) fl x y) := fun x y =>
    NoOom.ite (NoOom.ub _) (NoOom.pure _)
  have hgen : NoOom (do return Val.int w (← op.run (m := Except Outcome) fl (← a.asInt w) (← b.asInt w))) :=
    NoOom.bind (NoOom.asInt _ _) fun _ => NoOom.bind (NoOom.asInt _ _) fun _ =>
      NoOom.bind (hrun _ _) fun _ => NoOom.pure _
  cases a <;> cases b <;> first | exact hgen | skip
  simp only [Val.binOp]
  refine NoOom.bind (NoOom.asIntLanes _ _) fun _ => NoOom.bind (NoOom.asIntLanes _ _) fun _ => ?_
  refine NoOom.ite (NoOom.bind (NoOom.ite (NoOom.ub _) (NoOom.pure _)) fun _ => NoOom.pure _) (NoOom.illFormed _)

theorem NoOom.icmp (p : LLVM2Lean.IR.ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    NoOom (Val.icmp (m := Except Outcome) p s w a b) := by
  have hgen : NoOom (do return Val.int 1 (p.eval s (← a.asInt (m := Except Outcome) w) (← b.asInt w))) :=
    NoOom.bind (NoOom.asInt _ _) fun _ => NoOom.bind (NoOom.asInt _ _) fun _ => NoOom.pure _
  cases a <;> cases b <;> first | exact hgen | skip
  simp only [Val.icmp]
  exact NoOom.bind (NoOom.asIntLanes _ _) fun _ => NoOom.bind (NoOom.asIntLanes _ _) fun _ =>
    NoOom.ite (NoOom.pure _) (NoOom.illFormed _)

theorem NoOom.cast (op : LLVM2Lean.IR.CastOp) (fl : LLVM2Lean.IR.CastFlags) (w v : Nat) (a : Val) :
    NoOom (Val.cast (m := Except Outcome) op fl w v a) := by
  cases a <;> simp only [Val.cast] <;>
    first
    | exact NoOom.bind (NoOom.asIntLanes _ _) fun _ => NoOom.pure _
    | exact NoOom.bind (NoOom.asInt _ _) fun _ => NoOom.pure _

theorem NoOom.select1 (t : Ty) (c a b : Val) : NoOom (Val.select1 (m := Except Outcome) t c a b) :=
  NoOom.bind (NoOom.asInt _ _) fun _ => NoOom.pure _

theorem NoOom.select (t : Ty) (c a b : Val) : NoOom (Val.select (m := Except Outcome) t c a b) := by
  cases c <;> simp only [Val.select] <;> first | exact NoOom.select1 _ _ _ _ | skip
  refine NoOom.bind (NoOom.asVec _) fun _ => NoOom.bind (NoOom.asVec _) fun _ => ?_
  refine NoOom.ite ?_ (NoOom.illFormed _)
  rw [map_eq_pure_bind]
  exact NoOom.bind (NoOom.mapM (fun _ => NoOom.select1 _ _ _ _) _) fun _ => NoOom.pure _

theorem NoOom.extractValue : ∀ (a : Val) (is : List Nat), NoOom (Val.extractValue (m := Except Outcome) a is)
  | _, [] => NoOom.pure _
  | a, i :: is => by
    simp only [Val.extractValue]
    refine NoOom.bind (NoOom.asAgg _) fun vs => ?_
    split
    · exact NoOom.extractValue _ is
    · exact NoOom.illFormed _

theorem NoOom.insertValue : ∀ (a e : Val) (is : List Nat), NoOom (Val.insertValue (m := Except Outcome) a e is)
  | _, _, [] => NoOom.pure _
  | a, e, i :: is => by
    simp only [Val.insertValue]
    refine NoOom.bind (NoOom.asAgg _) fun vs => ?_
    split
    · exact NoOom.bind (NoOom.insertValue _ e is) fun _ => NoOom.pure _
    · exact NoOom.illFormed _

theorem NoOom.extractElement (vt : Ty) (w : Nat) (v j : Val) :
    NoOom (Val.extractElement (m := Except Outcome) vt w v j) :=
  NoOom.bind (NoOom.asVec _) fun _ => NoOom.bind (NoOom.asInt _ _) fun _ => NoOom.pure _

theorem NoOom.insertElement (vt : Ty) (w : Nat) (v e j : Val) :
    NoOom (Val.insertElement (m := Except Outcome) vt w v e j) :=
  NoOom.bind (NoOom.asVec _) fun _ => NoOom.bind (NoOom.asInt _ _) fun _ => NoOom.pure _

theorem NoOom.shuffle (t : Ty) (a b : Val) (mask : List (Option Nat)) :
    NoOom (Val.shuffle (m := Except Outcome) t a b mask) := by
  simp only [Val.shuffle]
  refine NoOom.bind (NoOom.asVec _) fun _ => NoOom.bind (NoOom.asVec _) fun _ => ?_
  refine NoOom.bind (NoOom.mapM (fun o => ?_) _) fun _ => NoOom.pure _
  rcases o with _ | i
  · exact NoOom.pure _
  · simp only; split
    · exact NoOom.pure _
    · exact NoOom.illFormed _

end NoOom

end Helpers

/-! ## Operands, operations, arguments -/

section InstrHelpers
open Equiv.Corr (opOkD)

/-- `ibinop_agree` at `<n x iN>`. -/
theorem ibinop_agree_vec (ι : PtrMap) (iop : Vellvm.Syntax.LLVMAst.ibinop) (sz : positive) (n : N)
    (v₁ v₂ : dvalue) (x₁ x₂ : Val) :
    ValRel ι (Equiv.Ops.vecI n sz) v₁ x₁ → ValRel ι (Equiv.Ops.vecI n sz) v₂ x₂ →
    ResultRel.Strict ι (Equiv.Ops.vecI n sz) (eval_iop iop (Equiv.Ops.vecI n sz) v₁ v₂)
      (LLVM2Lean.IR.Val.binOp (m := Except Outcome) (Equiv.Corr.ibinopTr iop).1
        (Equiv.Corr.ibinopTr iop).2 sz.toNat x₁ x₂) := by
  cases iop with
  | Add nuw nsw => exact Equiv.Ops.arith_agree_vec ι .add nuw nsw _ _ v₁ v₂ x₁ x₂
  | Sub nuw nsw => exact Equiv.Ops.arith_agree_vec ι .sub nuw nsw _ _ v₁ v₂ x₁ x₂
  | Mul nuw nsw => exact Equiv.Ops.arith_agree_vec ι .mul nuw nsw _ _ v₁ v₂ x₁ x₂
  | Shl nuw nsw => exact Equiv.Ops.shift_agree_vec ι .shl nuw nsw false _ _ v₁ v₂ x₁ x₂
  | UDiv ex => exact Equiv.Ops.div_agree_vec ι .udiv ex _ _ v₁ v₂ x₁ x₂
  | SDiv ex => exact Equiv.Ops.div_agree_vec ι .sdiv ex _ _ v₁ v₂ x₁ x₂
  | LShr ex => exact Equiv.Ops.shift_agree_vec ι .lshr false false ex _ _ v₁ v₂ x₁ x₂
  | AShr ex => exact Equiv.Ops.shift_agree_vec ι .ashr false false ex _ _ v₁ v₂ x₁ x₂
  | URem => exact Equiv.Ops.div_agree_vec ι .urem false _ _ v₁ v₂ x₁ x₂
  | SRem => exact Equiv.Ops.div_agree_vec ι .srem false _ _ v₁ v₂ x₁ x₂
  | And => exact Equiv.Ops.bitwise_agree_vec ι .and false _ _ v₁ v₂ x₁ x₂
  | Or dj => exact Equiv.Ops.bitwise_agree_vec ι .or dj _ _ v₁ v₂ x₁ x₂
  | Xor => exact Equiv.Ops.bitwise_agree_vec ι .xor false _ _ v₁ v₂ x₁ x₂


/-- `provRes` leaves a value that is not a pointer alone. -/
theorem provRes_nonptr {H : Type} [LHeap H] [Who] (ρ : Env) (sl : LLVM2Lean.IR.I2PSlice) (v : Val)
    (hv : ∀ p, v ≠ .ptr p) : LLVM2Lean.IR.provRes (H := H) ρ sl v = pure v := by
  unfold LLVM2Lean.IR.provRes; split <;> first | rfl | exact absurd rfl (hv _)

/-- A `Val.cast` result is never a pointer. -/
theorem cast_ok_nonptr (op : LLVM2Lean.IR.CastOp) (fl : LLVM2Lean.IR.CastFlags) (w v : Nat) (x y : Val)
    (h : Val.cast (m := Except Outcome) op fl w v x = .ok y) : ∀ p, y ≠ .ptr p := by
  intro p hp; subst hp
  cases x <;> simp only [Val.cast, Bind.bind, Except.bind, Pure.pure, Except.pure] at h <;>
    split at h <;> simp [Val.ofLanes] at h

/-- `provRes` after a `Val.cast` is the cast. -/
theorem provRes_cast {H : Type} [LHeap H] [Who] (ρ : Env) (sl : LLVM2Lean.IR.I2PSlice)
    (op : LLVM2Lean.IR.CastOp) (fl : LLVM2Lean.IR.CastFlags) (w v : Nat) (x : Val) :
    (LLVM2Lean.IR.liftExcept (Val.cast (m := Except Outcome) op fl w v x) >>=
      LLVM2Lean.IR.provRes (H := H) ρ sl) = LLVM2Lean.IR.liftExcept (Val.cast (m := Except Outcome) op fl w v x) := by
  cases h : Val.cast (m := Except Outcome) op fl w v x with
  | error e => rfl
  | ok y =>
    simp only [LLVM2Lean.IR.liftExcept, pure_bind]
    exact provRes_nonptr ρ sl y (cast_ok_nonptr op fl w v x y h)


private theorem eqb_one' (c : Vellvm.Numeric.Integers.bit_int 1) :
    Z.eqb (Vellvm.Numeric.Integers.unsigned 1 c) 1 = decide (Equiv.Bridge.Int.toBV 1 c = 1) := by
  rw [Equiv.Bridge.Num.Z_eqb_toInt, Equiv.Bridge.Int.unsigned_toInt]
  rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]; omega

/-- `Equiv.Ops.select_agree` at every type with a counterpart, empty ones included: at an empty
type (`[0 x iN]`, `{}`, which F2 admits) a poison condition gives Vellvm's
`empty_dvalue_of_dtyp`, related to LLVM2Lean's poison of the type (`Equiv.Ops.empty_rel`). -/
theorem select_agree_all (ι : PtrMap) (dt : dtyp) (t : LLVM2Lean.IR.Ty) (hty : TyRel dt t)
    (c v₁ v₂ : dvalue) (xc x₁ x₂ : Val) :
    ValRel ι (.DTYPE_Base (.DTYPE_I 1)) c xc → ValRel ι dt v₁ x₁ → ValRel ι dt v₂ x₂ →
    ResultRel.Strict ι dt (Vellvm.Semantics.Operations.Select.eval_select c dt v₁ v₂)
      (Val.select (m := Except Outcome) t xc x₁ x₂) := by
  intro hc h1 h2
  cases hne : dtyp_is_empty dt
  · exact Equiv.Ops.select_agree ι dt t hty hne c v₁ v₂ xc x₁ x₂ hc h1 h2
  cases hc with
  | int _ b =>
    have hb := eqb_one' b
    simp only [Vellvm.Semantics.Operations.Select.eval_select,
      Vellvm.Semantics.Operations.Select.eval_select_base_dvalue, Val.select, Val.select1]
    change ResultRel.Strict ι dt (if Z.eqb (Vellvm.Numeric.Integers.unsigned 1 b) 1 = true then pure v₁ else pure v₂) _
    have hA : Val.asInt (m := Except Outcome) 1
        (Val.int (positive.toNat 1) (LLVM2Lean.IR.PVal.val (Equiv.Bridge.Int.toBV _ b)))
        = pure (LLVM2Lean.IR.PVal.val (Equiv.Bridge.Int.toBV 1 b)) := rfl
    rw [hb, hA]
    by_cases h : Equiv.Bridge.Int.toBV 1 b = 1
    · simp only [h, decide_true, ite_true, LLVM2Lean.IR.PVal.selectWith]
      exact .val _ _ h1
    · have e : LLVM2Lean.IR.PVal.selectWith (Val.poisonOf t)
          (LLVM2Lean.IR.PVal.val (Equiv.Bridge.Int.toBV 1 b)) x₁ x₂ = x₂ := by
        show (if Equiv.Bridge.Int.toBV 1 b = 1 then x₁ else x₂) = x₂
        simp only [h, ↓reduceIte]
      simp only [h, decide_false]
      show ResultRel.Strict ι dt (pure v₂) (pure (LLVM2Lean.IR.PVal.selectWith (Val.poisonOf t)
        (LLVM2Lean.IR.PVal.val (Equiv.Bridge.Int.toBV 1 b)) x₁ x₂))
      rw [e]; exact .val _ _ h2
  | poison _ t' ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
    simp only [Vellvm.Semantics.Operations.Select.eval_select,
      Vellvm.Semantics.DynamicValues.poison_of_dtyp, hne, Val.select, Val.select1]
    exact .val _ _ (Equiv.Ops.empty_rel dt t (Equiv.Bridge.toTy?_complete hty) hne)

theorem tyRelList_get? : ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty}, TyRelList dts ts →
    ∀ (i : Nat) (t : LLVM2Lean.IR.Ty), ts[i]? = some t → ∃ dt, dts[i]? = some dt ∧ TyRel dt t
  | _, _, .nil, i, t, h => by simp at h
  | _, _, .cons hd tl, 0, t, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hd⟩
  | _, _, .cons _ tl, i + 1, t, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact tyRelList_get? tl i t h

/-- `Ty.path?` and `pathTy` agree along `TyRel`. -/
theorem pathTy_of_path? : ∀ (is : List Nat) {dt : dtyp} {t t' : LLVM2Lean.IR.Ty}, TyRel dt t →
    t.path? is = some t' → ∃ dt', Equiv.Ops.pathTy dt is = some dt' ∧ TyRel dt' t'
  | [], dt, t, t', ht, h => by
    simp only [LLVM2Lean.IR.Ty.path?, Option.some.injEq] at h; subst h
    exact ⟨dt, by simp [Equiv.Ops.pathTy], ht⟩
  | i :: is, dt, t, t', ht, h => by
    simp only [LLVM2Lean.IR.Ty.path?] at h
    cases ht with
    | struct p dts ts hl =>
      simp only [LLVM2Lean.IR.Ty.field?] at h
      cases hti : ts[i]? with
      | none => simp [hti] at h
      | some ti =>
        rw [hti, Option.bind_some] at h
        obtain ⟨di, hdi, hr⟩ := tyRelList_get? hl i ti hti
        obtain ⟨dt', h1, h2⟩ := pathTy_of_path? is hr h
        exact ⟨dt', by simp [Equiv.Ops.pathTy, hdi, h1], h2⟩
    | arr n d0 t0 h0 =>
      simp only [LLVM2Lean.IR.Ty.field?] at h
      split at h
      · rename_i hlt
        rw [Option.bind_some] at h
        obtain ⟨dt', h1, h2⟩ := pathTy_of_path? is h0 h
        exact ⟨dt', by simp [Equiv.Ops.pathTy, hlt, h1], h2⟩
      · simp at h
    | _ => simp [LLVM2Lean.IR.Ty.field?] at h

/-- A value related at an integer type is a base value (an integer or poison). -/
theorem valRel_int_base {ι : PtrMap} {sz : positive} {v : dvalue} {x : Val}
    (h : ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v x) : ∃ b, v = .DVALUE_Base b := by
  cases h <;> exact ⟨_, rfl⟩

section Mask
open Vellvm.Semantics.DynamicValues (canonicalize_agg agg_is_poison)

theorem maskLane_val {l : local_env} {x : dtyp × Equiv.Corr.VExp} {k : Option Nat}
    (h : Equiv.Corr.MaskLane x k) :
    ∃ a, atomVal2 l (some x.1) x.2 = some a ∧ Equiv.Ops.MaskLaneV a k := by
  cases h with
  | @int x k hx hk =>
    refine ⟨_, by simp [atomVal2, atomVal, Vellvm.Semantics.Denotation.denote_int_syntax_as_int,
      Vellvm.Semantics.DynamicValues.coerce_integer_to_int]; rfl, .int _ k ?_⟩
    show (Integers.unsigned 32 (Integers.repr 32 (Vellvm.Semantics.Attributes.denote_int_syntax x))).toInt = _
    rw [Equiv.Bridge.Int.unsigned_repr_toInt]
    simp only [Equiv.Corr.litInt] at hx
    simp only [Vellvm.Semantics.Attributes.denote_int_syntax, hx]
    have : (2 : Int) ^ (32 : positive).toNat = 2 ^ 32 := rfl
    rw [this]; exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hk)
  | undef => exact ⟨_, by simp [atomVal2, atomVal]; rfl, by
      show Equiv.Ops.MaskLaneV (Vellvm.Semantics.DynamicValues.poison_of_dtyp _) _
      rw [show Vellvm.Semantics.DynamicValues.poison_of_dtyp (.DTYPE_Base (.DTYPE_I 32)) = .DVALUE_Base .DVALUE_Poison
        by simp [Vellvm.Semantics.DynamicValues.poison_of_dtyp, Vellvm.Semantics.DynamicValues.dtyp_is_empty]]
      exact .poison⟩
  | poison => exact ⟨_, by simp [atomVal2, atomVal]; rfl, by
      show Equiv.Ops.MaskLaneV (Vellvm.Semantics.DynamicValues.poison_of_dtyp _) _
      rw [show Vellvm.Semantics.DynamicValues.poison_of_dtyp (.DTYPE_Base (.DTYPE_I 32)) = .DVALUE_Base .DVALUE_Poison
        by simp [Vellvm.Semantics.DynamicValues.poison_of_dtyp, Vellvm.Semantics.DynamicValues.dtyp_is_empty]]
      exact .poison⟩

theorem maskLanes_val {l : local_env} : ∀ {es : List (dtyp × Equiv.Corr.VExp)} {ks : List (Option Nat)},
    Equiv.Corr.MaskLanes es ks → ∃ vs, atomVal2L l es = some vs ∧ Equiv.Ops.MaskLanesV vs ks
  | _, _, .nil => ⟨[], rfl, .nil⟩
  | _, _, .cons h hs => by
    obtain ⟨a, ha, hav⟩ := maskLane_val (l := l) h
    obtain ⟨vs, hvs, hv⟩ := maskLanes_val (l := l) hs
    exact ⟨a :: vs, by simp only [atomVal2L, ha, hvs], .cons hav hv⟩

theorem maskLanesV_all_poison : ∀ {vs : List dvalue} {ks : List (Option Nat)},
    Equiv.Ops.MaskLanesV vs ks → vs.all Vellvm.Semantics.DynamicValues.dvalue_is_poison = true →
    ks = List.replicate ks.length none
  | _, _, .nil, _ => rfl
  | _, _, .cons h hs, hp => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    cases h with
    | int => simp [Vellvm.Semantics.DynamicValues.dvalue_is_poison] at hp
    | poison =>
      rw [List.length_cons, List.replicate_succ]
      exact congrArg _ (maskLanesV_all_poison hs hp.2)

theorem maskLanesV_zero : ∀ k : Nat, Equiv.Ops.MaskLanesV
    (List.replicate k (.DVALUE_Base (.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 0))))
    (List.replicate k (some 0))
  | 0 => .nil
  | k + 1 => .cons (.int _ 0 (by
      show (Integers.unsigned 32 (Integers.repr 32 0)).toInt = _
      rw [Equiv.Bridge.Int.unsigned_repr_toInt]; rfl)) (maskLanesV_zero k)

theorem maskV_poison_of_dtyp (n : N) :
    Equiv.Ops.MaskV (Vellvm.Semantics.DynamicValues.poison_of_dtyp
      (.DTYPE_Array true n (.DTYPE_Base (.DTYPE_I 32)))) (List.replicate n.toNat none) := by
  unfold Vellvm.Semantics.DynamicValues.poison_of_dtyp
  rcases n with _ | p
  · simp [Vellvm.Semantics.DynamicValues.dtyp_is_empty, Vellvm.Semantics.DynamicValues.empty_dvalue_of_dtyp]
    exact .vec .nil
  · have : Vellvm.Semantics.DynamicValues.dtyp_is_empty
        (.DTYPE_Array true (.Npos p) (.DTYPE_Base (.DTYPE_I 32))) = false := by
      simp [Vellvm.Semantics.DynamicValues.dtyp_is_empty]; rfl
    simp only [this, Bool.false_eq_true, ↓reduceIte]; exact .poison _

/-- **The mask**: a related `shufflevector` mask (`MaskRel`, no `splat`, F2's atoms) evaluates to a
`MaskV` value. -/
theorem maskV_of_maskRel {l : local_env} {dm : dtyp} {em : Equiv.Corr.VExp} {mask : List (Option Nat)}
    (h : Equiv.Corr.MaskRel dm em mask) (ha : atomD2 em = true) :
    ∃ mv, atomVal2 l (some dm) em = some mv ∧ Equiv.Ops.MaskV mv mask := by
  cases h with
  | @vector n es mask hn hl =>
    obtain ⟨vs, hvs, hv⟩ := maskLanes_val (l := l) hl
    refine ⟨_, by simp [atomVal2, hvs]; rfl, ?_⟩
    unfold canonicalize_agg
    split
    · rename_i hp
      have hall : vs.all Vellvm.Semantics.DynamicValues.dvalue_is_poison = true := by
        simp only [agg_is_poison, Bool.and_eq_true] at hp
        cases es with
        | nil => simpa [Vellvm.Semantics.Denotation.array_typ_of_texps] using hp.2
        | cons e es => simpa [Vellvm.Semantics.Denotation.array_typ_of_texps] using hp.2
      rw [maskLanesV_all_poison hv hall]; exact .poison _
    · cases es <;> exact .vec hv
  | @zero n =>
    refine ⟨.DVALUE_Array true (List.replicate n.toNat
      (.DVALUE_Base (.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 0)))), ?_, .vec (maskLanesV_zero _)⟩
    simp only [atomVal2]
    rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
    simp [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp,
      Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base,
      Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp_i, repeat_acc_eq,
      Equiv.Bridge.N_to_nat_safe_eq]
    rfl
  | @undef n => exact ⟨_, by simp [atomVal2, atomVal], maskV_poison_of_dtyp n⟩
  | @poison n => exact ⟨_, by simp [atomVal2, atomVal], maskV_poison_of_dtyp n⟩
  | splat => simp [atomD2, Equiv.Corr.atomD] at ha
end Mask

end InstrHelpers

section Opd
variable {H : Type} [LHeap H] [Who]

/-- **Operands, F2** (`opd_sim`): an F2 atom and its operand, well typed at `t` in `Γ`, have
related values. -/
theorem opd_sim2 {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {dt : dtyp} {e : exp dtyp} {o : Opd} {t : LLVM2Lean.IR.Ty}
    (hE : EnvRel ι sc Γ l ρ) (hO : OpdRel m sc dt e o) (ha : atomD2 e = true)
    (hty : Equiv.Corr.tyD2 dt = true) (ht : TyRel dt t) (hc : Opd.check m Γ o t = .ok ()) :
    ∃ (dv : dvalue) (w : Val), atomVal2 l (some dt) e = some dv ∧
      (Opd.eval ρ o : MG H Val) = pure w ∧ ValRel ι dt dv w := by
  cases hO with
  | loc hx =>
    obtain ⟨dv, w, h1, h2, h3⟩ := opd_sim (H := H) hE (.loc hx) (by simp [atomD]) ht hc
    exact ⟨dv, w, by rw [atomVal2_atomD _ _ _ (by simp [atomD])]; exact h1, h2, h3⟩
  | const hK =>
    obtain ⟨dv, w, h1, h2, h3⟩ := const_sim2 (H := H) (ι := ι) (l := l) hK ha hty
    exact ⟨dv, w, h1, by simpa [Opd.eval] using h2, h3⟩

/-- **Operations, F2** (`instr_sim`): an F2 operation without `freeze` and its instruction, well
formed in `Γ`, have strictly related results at the instruction's result type. -/
theorem instr_sim2 {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {e : exp dtyp} {i : Inst} (fp : LLVM2Lean.IR.FpCfg) (sl : LLVM2Lean.IR.I2PSlice)
    (hE : EnvRel ι sc Γ l ρ) (hI : ExpInstRel m sc e i) (hF : opOkD2 false e = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ()) :
    ∃ (r : EOU dvalue) (y : Except Outcome Val) (dt : dtyp),
      opVal2 l e = some r ∧ (Inst.exec ρ i [] fp sl : MG H Val) = LLVM2Lean.IR.liftExcept y ∧
      TyRel dt i.resultTy ∧ ResultRel.Strict ι dt r y ∧ y ≠ .error .oom := by
  by_cases h0 : Equiv.Corr.opOkD false e = true
  · rw [opVal2_opVal l e h0]; exact instr_sim (H := H) fp sl hE hI h0 hw
  obtain ⟨hops, hshape⟩ := Inst.wf_ok hw
  have hF2 := hF
  simp only [opOkD2, h0, Bool.false_or] at hF2
  cases hI with
  | bin => simp [Equiv.Corr.vecIntD] at hF2
  | @vbin iop n sz e1 e2 a b h1 h2 =>
    simp only [Equiv.Corr.vecIntD, Bool.true_and, Bool.and_eq_true] at hF2
    have hty : tyD2 (Equiv.Ops.vecI n sz) = true := by simp [tyD2]
    have hc1 := hops (a, .intOrVec sz.toNat (some n.toNat)) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have hc2 := hops (b, .intOrVec sz.toNat (some n.toNat)) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have ht : TyRel (Equiv.Ops.vecI n sz) (.intOrVec sz.toNat (some n.toNat)) := TyRel.vec n _ _ (TyRel.int sz)
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd_sim2 (H := H) hE h1 hF2.1 hty ht hc1
    obtain ⟨v2, x2, hv2, he2, hr2⟩ := opd_sim2 (H := H) hE h2 hF2.2 hty ht hc2
    refine ⟨_, _, _, by simp [opVal2, hv1, hv2], ?_, ht,
      ibinop_agree_vec ι iop sz n v1 v2 x1 x2 hr1 hr2, NoOom.binOp _ _ _ _ _⟩
    simp only [LLVM2Lean.IR.Inst.exec, he1, he2, pure_bind]
    exact Equiv.Ops.binOp_MG_all _ _ _ _ _
  | @icmp ss cmp dt e1 e2 t a b ht h1 h2 =>
    have hv : Equiv.Corr.vecIntD dt = true := by
      revert hF2; split <;> simp_all
    have ha : atomD2 e1 = true ∧ atomD2 e2 = true := by
      revert hF2; split <;> simp_all
    obtain ⟨n, sz, rfl⟩ : ∃ n sz, dt = Equiv.Ops.vecI n sz := by
      unfold Equiv.Corr.vecIntD at hv; split at hv <;> first | exact ⟨_, _, rfl⟩ | cases hv
    cases ht with
    | vec _ _ t' ht' =>
    cases ht' with
    | int _ =>
    have hty : tyD2 (Equiv.Ops.vecI n sz) = true := by simp [tyD2]
    have hc1 := hops (a, .vec n.toNat (.int sz.toNat)) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have hc2 := hops (b, .vec n.toNat (.int sz.toNat)) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd_sim2 (H := H) hE h1 ha.1 hty (TyRel.vec n _ _ (TyRel.int sz)) hc1
    obtain ⟨v2, x2, hv2, he2, hr2⟩ := opd_sim2 (H := H) hE h2 ha.2 hty (TyRel.vec n _ _ (TyRel.int sz)) hc2
    refine ⟨_, _, _, by simp [opVal2, hv1, hv2], ?_, TyRel.vec n _ _ (TyRel.int 1),
      Equiv.Ops.icmp_agree_vec ι cmp ss sz n v1 v2 x1 x2 hr1 hr2, NoOom.icmp _ _ _ _ _⟩
    simp only [LLVM2Lean.IR.Inst.exec, he1, he2, pure_bind, Equiv.Ops.icmpVal_vec]
    have : Equiv.Corr.icmpTr cmp = Equiv.Ops.icmpPred cmp := by cases cmp <;> rfl
    rw [this]
    exact Equiv.Ops.icmp_MG_all _ _ _ _ _
  | @cast conv dfrom dto e0 op fl src dst a hconv hts htd h1 =>
    obtain ⟨cop, rfl, hop, hfl⟩ : ∃ cop : Equiv.Ops.ConvOp, conv = .CONV_Pure cop.vconv ∧
        op = cop.lop ∧ fl = cop.lflags := by
      unfold Equiv.Corr.convTr at hconv
      split at hconv <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hconv
      · exact ⟨.trunc _ _, rfl, hconv.1.symm, hconv.2.symm⟩
      · exact ⟨.zext _, rfl, hconv.1.symm, hconv.2.symm⟩
      · exact ⟨.sext, rfl, hconv.1.symm, hconv.2.symm⟩
      all_goals simp at hF2
    subst hop hfl
    have hF' : Equiv.Corr.vecIntD dfrom = true ∧ Equiv.Corr.vecIntD dto = true ∧ atomD2 e0 = true := by
      cases cop <;> simpa [Equiv.Ops.ConvOp.vconv, Bool.and_eq_true, and_assoc] using hF2
    obtain ⟨hv, hv', ha⟩ := hF'
    obtain ⟨n, sz, rfl⟩ : ∃ n sz, dfrom = Equiv.Ops.vecI n sz := by
      unfold Equiv.Corr.vecIntD at hv; split at hv <;> first | exact ⟨_, _, rfl⟩ | cases hv
    obtain ⟨n', sz', rfl⟩ : ∃ n sz, dto = Equiv.Ops.vecI n sz := by
      unfold Equiv.Corr.vecIntD at hv'; split at hv' <;> first | exact ⟨_, _, rfl⟩ | cases hv'
    cases hts with | vec _ _ _ hts' => cases hts' with | int _ =>
    cases htd with | vec _ _ _ htd' => cases htd' with | int _ =>
    have hty : tyD2 (Equiv.Ops.vecI n sz) = true := by simp [tyD2]
    have hc1 := hops (a, .vec n.toNat (.int sz.toNat)) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd_sim2 (H := H) hE h1 ha hty (TyRel.vec n _ _ (TyRel.int sz)) hc1
    have hW : cop.WidthOK sz.toNat sz'.toNat ∧ n.toNat = n'.toNat := by
      have h := hshape
      cases cop <;>
        simp [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.CastOp.ok, LLVM2Lean.IR.CastOp.scalarOk,
          Equiv.Ops.ConvOp.lop, Equiv.Ops.ConvOp.WidthOK, FVM.FrontendKit.req] at h ⊢ <;> omega
    obtain ⟨hW, hn⟩ := hW
    obtain rfl := Equiv.Bridge.Num.N_toNat_inj hn
    refine ⟨_, _, _, by simp [opVal2, hv1], ?_, TyRel.vec n _ _ (TyRel.int sz'),
      Equiv.Ops.conv_agree_vec ι cop _ _ _ hW v1 _ hr1, NoOom.cast _ _ _ _ _⟩
    simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind, Equiv.Ops.castVal_vec]
    rw [Equiv.Ops.cast_MG_all]
    exact provRes_cast ρ sl _ _ _ _ _
  | @select dc dt c e1 e2 ct t c' a b htc ht hc h1 h2 =>
    simp only [List.isEmpty_nil, Bool.true_and, tatomD2, Bool.and_eq_true, Bool.or_eq_true] at hF2
    obtain ⟨⟨⟨hcty, hac⟩, htd, ha1⟩, -, ha2⟩ := hF2
    have hcc := hops (c', ct) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have hc1 := hops (a, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have hc2 := hops (b, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd_sim2 (H := H) hE h1 ha1 htd ht hc1
    obtain ⟨v2, x2, hv2, he2, hr2⟩ := opd_sim2 (H := H) hE h2 ha2 htd ht hc2
    rcases hcty with hi1 | hv1c
    · obtain rfl : dc = .DTYPE_Base (.DTYPE_I 1) := by
        unfold Equiv.Corr.i1TyD at hi1; split at hi1 <;> first | rfl | cases hi1
      cases htc
      obtain ⟨vc, xc, hvc, hec, hrc⟩ := opd_sim2 (H := H) hE hc hac (by simp [tyD2]) (TyRel.int 1) hcc
      refine ⟨_, _, _, by simp [opVal2, hvc, hv1, hv2], ?_, ht,
        select_agree_all ι dt t ht vc v1 v2 xc x1 x2 hrc hr1 hr2, NoOom.select _ _ _ _⟩
      simp only [LLVM2Lean.IR.Inst.exec, hec, he1, he2, pure_bind]
      exact Equiv.Ops.select_MG_all _ _ _ _
    · obtain ⟨n, rfl⟩ : ∃ n, dc = Equiv.Ops.vecI n 1 := by
        unfold Equiv.Corr.vecI1D at hv1c; split at hv1c
        · rename_i n t0
          unfold Equiv.Corr.i1TyD at hv1c; split at hv1c <;> first | exact ⟨n, rfl⟩ | cases hv1c
        · cases hv1c
      cases htc with | vec _ _ _ htc' => cases htc' with | int _ =>
      obtain ⟨vc, xc, hvc, hec, hrc⟩ := opd_sim2 (H := H) hE hc hac (by simp [tyD2])
        (TyRel.vec n _ _ (TyRel.int 1)) hcc
      -- the arms are vectors of `n` lanes (`shapeOk`: `ct = t.boolLike`)
      have hsh := hshape
      simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq] at hsh
      split at hsh
      case isFalse => cases hsh
      rename_i hsz
      obtain ⟨hsz, hbl | hbl⟩ := hsz
      · cases hbl
      cases ht with
      | vec n' dt0 t0 ht0 => ?_
      | _ => simp [LLVM2Lean.IR.Ty.boolLike] at hbl
      simp only [LLVM2Lean.IR.Ty.boolLike, LLVM2Lean.IR.Ty.vec.injEq] at hbl
      obtain rfl := Equiv.Bridge.Num.N_toNat_inj hbl.1.symm
      have hne : dtyp_is_empty (.DTYPE_Array true n' dt0) = false := by
        simp only [LLVM2Lean.IR.Ty.sized, Bool.and_eq_true, decide_eq_true_eq] at hsz
        obtain ⟨hpos, hsc⟩ := hsz
        have h0 : N.eqb n' 0 = false := by
          cases n' with
          | N0 => simp at hpos
          | Npos => rfl
        cases ht0 <;> simp_all [dtyp_is_empty, LLVM2Lean.IR.Ty.isScalar]
      refine ⟨_, _, _, by simp [opVal2, hvc, hv1, hv2], ?_, TyRel.vec n' dt0 t0 ht0,
        Equiv.Ops.select_agree_vec ι n' dt0 t0 ht0 hne vc v1 v2 xc x1 x2 hrc hr1 hr2,
        NoOom.select _ _ _ _⟩
      simp only [LLVM2Lean.IR.Inst.exec, hec, he1, he2, pure_bind]
      exact Equiv.Ops.select_MG_all _ _ _ _
  | @extractValue dt e idxs t a is ht h1 hi =>
    simp only [tatomD2, Bool.and_eq_true] at hF2
    obtain ⟨htd, ha1⟩ := hF2
    have hc1 := hops (a, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd_sim2 (H := H) hE h1 ha1 htd ht hc1
    have hsh := hshape
    simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
    split at hsh
    case isFalse => cases hsh
    rename_i hsz
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hsz
    obtain ⟨t', hp⟩ := hsz.2
    obtain ⟨dt', hpd, hrt⟩ := pathTy_of_path? is ht hp
    refine ⟨_, _, dt', by simp [opVal2, hv1], ?_, by simpa [LLVM2Lean.IR.Inst.resultTy, hp] using hrt,
      Equiv.Ops.extract_agree ι hr1 (Equiv.Corr.idxRel_of_lit hi) hpd, NoOom.extractValue _ _⟩
    simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind]
    exact Equiv.Ops.extractValue_MG _ _
  | @insertValue dt det e v idxs t et a x is ht hte h1 h2 hi =>
    simp only [tatomD2, Bool.and_eq_true] at hF2
    obtain ⟨⟨htd, ha1⟩, htd2, ha2⟩ := hF2
    have hc1 := hops (a, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have hc2 := hops (x, et) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd_sim2 (H := H) hE h1 ha1 htd ht hc1
    obtain ⟨v2, x2, hv2, he2, hr2⟩ := opd_sim2 (H := H) hE h2 ha2 htd2 hte hc2
    have hsh := hshape
    simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
    split at hsh
    case isFalse => cases hsh
    rename_i hsz
    simp only [Bool.and_eq_true, beq_iff_eq] at hsz
    obtain ⟨dt', hpd, hrt⟩ := pathTy_of_path? is ht hsz.2
    obtain rfl := TyRel.inj hrt hte
    refine ⟨_, _, dt, by simp [opVal2, hv1, hv2], ?_, by simpa [LLVM2Lean.IR.Inst.resultTy] using ht,
      Equiv.Ops.insert_agree ι hr1 hr2 (Equiv.Corr.idxRel_of_lit hi) hpd, NoOom.insertValue _ _ _⟩
    simp only [LLVM2Lean.IR.Inst.exec, he1, he2, pure_bind]
    exact Equiv.Ops.insertValue_MG _ _ _
  | @extractElement dt v i isz t a ix ht h1 h2 =>
    simp only [tatomD2, Bool.and_eq_true] at hF2
    obtain ⟨⟨⟨hvi, htd, ha1⟩, hit⟩, ha2⟩ := hF2
    have hc1 := hops (a, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have hc2 := hops (ix, .int isz.toNat) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd_sim2 (H := H) hE h1 ha1 htd ht hc1
    obtain ⟨v2, x2, hv2, he2, hr2⟩ := opd_sim2 (H := H) hE h2 ha2 (by simp [tyD2]) (TyRel.int isz) hc2
    cases ht with
    | vec n d t0 hd => ?_
    | _ => simp [Equiv.Corr.vecIntD] at hvi
    refine ⟨_, _, d, by simp [opVal2, hv1, hv2], ?_, by simpa [LLVM2Lean.IR.Inst.resultTy,
        LLVM2Lean.IR.Ty.vecElt] using hd,
      Equiv.Ops.extractElement_agree ι hd hr1 hr2, NoOom.extractElement _ _ _ _⟩
    simp only [LLVM2Lean.IR.Inst.exec, he1, he2, pure_bind]
    exact Equiv.Ops.extractElement_MG _ _ _ _
  | @insertElement dt dte v e i isz k et a x ix ht hte h1 h2 h3 =>
    simp only [tatomD2, Bool.and_eq_true] at hF2
    obtain ⟨⟨⟨⟨hvi, htd, ha1⟩, htd2, ha2⟩, hit⟩, ha3⟩ := hF2
    have hc1 := hops (a, .vec k et) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have hc2 := hops (x, et) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Ty.vecElt])
    have hc3 := hops (ix, .int isz.toNat) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd_sim2 (H := H) hE h1 ha1 htd ht hc1
    obtain ⟨v2, x2, hv2, he2, hr2⟩ := opd_sim2 (H := H) hE h2 ha2 htd2 hte hc2
    obtain ⟨v3, x3, hv3, he3, hr3⟩ := opd_sim2 (H := H) hE h3 ha3 (by simp [tyD2]) (TyRel.int isz) hc3
    cases ht with
    | vec n d t0 hd => ?_
    | _ => simp [Equiv.Corr.vecIntD] at hvi
    obtain rfl := TyRel.inj hte hd
    obtain ⟨sz, rfl⟩ : ∃ sz, dte = .DTYPE_Base (.DTYPE_I sz) := by
      simp only [Equiv.Corr.vecIntD] at hvi; split at hvi
      · rename_i heq; cases heq; exact ⟨_, rfl⟩
      · cases hvi
    obtain ⟨b, rfl⟩ := valRel_int_base hr2
    have hres := Equiv.Ops.insertElement_agree ι hd hr1 hr2 hr3
    refine ⟨_, _, _, ?_, ?_,
      (by simpa [LLVM2Lean.IR.Inst.resultTy] using TyRel.vec n _ _ hd), hres,
      NoOom.insertElement _ _ _ _ _⟩
    · simp [opVal2, hv1, hv2, hv3]; rfl
    simp only [LLVM2Lean.IR.Inst.exec, he1, he2, he3, pure_bind]
    exact Equiv.Ops.insertElement_MG _ _ _ _ _
  | @shuffleVector dt dm e1 e2 em t a b mask ht h1 h2 hm =>
    simp only [tatomD2, Bool.and_eq_true] at hF2
    obtain ⟨⟨⟨⟨hvi, htd, ha1⟩, htd2, ha2⟩, _⟩, ha3⟩ := hF2
    have hc1 := hops (a, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have hc2 := hops (b, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd_sim2 (H := H) hE h1 ha1 htd ht hc1
    obtain ⟨v2, x2, hv2, he2, hr2⟩ := opd_sim2 (H := H) hE h2 ha2 htd2 ht hc2
    obtain ⟨mv, hmv, hmV⟩ := maskV_of_maskRel (l := l) hm ha3
    cases ht with
    | vec n d t0 hd => ?_
    | _ => simp [Equiv.Corr.vecIntD] at hvi
    have hsh := hshape
    simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
    split at hsh
    case isFalse => cases hsh
    rename_i hsz
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsz
    have hr : ∀ k, some k ∈ mask → k < 2 * n.toNat := by
      intro k hk; have := hsz.2 _ hk; simpa using this
    refine ⟨_, _, _, by simp [opVal2, hv1, hv2, hmv], ?_, ?_,
      Equiv.Ops.shuffle_agree ι hd hr1 hr2 hmV hr, NoOom.shuffle _ _ _ _⟩
    · simp only [LLVM2Lean.IR.Inst.exec, he1, he2, pure_bind]
      exact Equiv.Ops.shuffle_MG _ _ _ _
    · simp only [LLVM2Lean.IR.Inst.resultTy, LLVM2Lean.IR.Ty.vecElt]
      have := TyRel.vec (N.ofNat mask.length) _ _ hd
      rwa [Equiv.Bridge.Num.N_toNat_ofNat] at this
  | freeze => simp at hF2
  | gep => simp at hF2
  | fbin | fneg | fcmp | fpext | fptrunc | bitcastF => simp at hF2
  | fptoi ho => cases ‹Vellvm.Syntax.LLVMAst.pure_conversion› <;> simp_all [Equiv.Corr.fptoiTr]
  | itofp ho => cases ‹Vellvm.Syntax.LLVMAst.pure_conversion› <;> simp_all [Equiv.Corr.itofpTr]

/-- **Call arguments, F2** (`args_sim`): F2 typed atoms (`tatomD2`) with no attribute. -/
theorem args_sim2 {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    (hE : EnvRel ι sc Γ l ρ) :
    ∀ {cps : List LLVM2Lean.IR.ParamAttrs} {args : List ((dtyp × exp dtyp) × List param_attr)}
      {as : List LLVM2Lean.IR.Arg},
    Equiv.Corr.ArgsRel m sc cps args as →
    args.all (fun p => tatomD2 p.1) = true →
    (∀ a ∈ as, Opd.check m Γ a.val a.ty = .ok ()) →
    ∃ (dvs : List dvalue) (ws : List Val),
      args.mapM (fun p => atomVal2 l (some p.1.1) p.1.2) = some dvs ∧
      dvs.length = args.length ∧ ws.length = as.length ∧
      ∀ (j : Nat) (p : (dtyp × exp dtyp) × List param_attr) (a : LLVM2Lean.IR.Arg) (dv : dvalue) (w : Val),
        args[j]? = some p → as[j]? = some a → dvs[j]? = some dv → ws[j]? = some w →
        (Opd.eval ρ a.val : MG H Val) = pure w ∧ TyRel p.1.1 a.ty ∧ ValRel ι p.1.1 dv w
  | _, _, _, .nil, _, _ => ⟨[], [], rfl, rfl, rfl, fun j _ _ _ _ h => by simp at h⟩
  | _, _, _, @Equiv.Corr.ArgsRel.cons _ _ _ dt e pas a rest as _ _ hty ho hr, hF, hc => by
    simp only [List.all_cons, Bool.and_eq_true, tatomD2] at hF
    obtain ⟨⟨hd, ha⟩, hF'⟩ := hF
    obtain ⟨dv, w, hv, he, hrel⟩ := opd_sim2 (H := H) hE ho ha hd hty (hc a (by simp))
    obtain ⟨dvs, ws, hvs, hl1, hl2, hp⟩ :=
      args_sim2 hE hr hF' (fun a' h => hc a' (by simp [h]))
    refine ⟨dv :: dvs, w :: ws, by simp [hv, hvs], by simp [hl1], by simp [hl2], ?_⟩
    intro j p a' dv' w' h1 h2 h3 h4
    cases j with
    | zero =>
      simp at h1 h2 h3 h4; subst h1 h2 h3 h4; exact ⟨he, hty, hrel⟩
    | succ j => simp at h1 h2 h3 h4; exact hp j p a' dv' w' h1 h2 h3 h4

end Opd

/-! ## Code up to the first call -/

section Block
variable [Who]

/-- **A call-free F2 code prefix** (`instrOkD2 false none`): `CodeCall.prefix_sim` over
`codeLocals2`. -/
theorem prefix_sim2 {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {pre : code dtyp} {isp : List Inst} (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label)
    (k : Nat) (hE : EnvRel ι sc Γ l ρ) (hC : CodeRel m sc pre isp)
    (hF : pre.all (fun p => instrOkD2 false none p.1) = true)
    (hN : ((sc ++ codeSlots pre).filterMap id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wfList m Γ k isp = .ok ()) :
    (∃ (l' : local_env) (ρ' : Env), codeLocals2 l pre = some l' ∧
      EnvRel ι (sc ++ codeSlots pre) (Γ ++ (isp.map Inst.resultTy).toArray) l' ρ' ∧
      (∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
        locals st = l →
        TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (r.run (kv ()) (withLocals st l'))) ∧
      ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst) (o : Orc) (s : St),
        (blockStep (instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s =
          (blockStep (instsB cfg m call f fn lb t ρ' rest)).run o s) ∨
    (∃ (msg : string) (why : String), codeLocals2 l pre = none ∧
      (∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
        locals st = l → TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (raiseUB msg)) ∧
      ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst) (o : Orc) (s : St),
        (blockStep (instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s =
          .ret [] (.error (.ub why), s)) := by
  induction hC generalizing Γ l ρ k with
  | nil =>
    left
    refine ⟨l, ρ, rfl, by simpa [codeSlots] using hE, fun r va kv st hst => ?_,
      fun _ _ _ _ _ => rfl⟩
    subst hst
    rw [denote_code_nil, bind_ret_l, withLocals_locals]
    exact TauTo.refl _
  | @cons sc id ins md rest' i is hI _ hR ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hF
    obtain ⟨hF1, hFr⟩ := hF
    obtain ⟨hw1, hwr⟩ := wfList_cons hw
    cases hI with
    | call _ => simp [instrOkD2] at hF1
    | alloca => simp [instrOkD2] at hF1
    | load => simp [instrOkD2] at hF1
    | store => simp [instrOkD2] at hF1
    | @op x e _ _ hER =>
    simp only [instrOkD2] at hF1
    have hN' : ((sc ++ [some x]) ++ codeSlots rest').filterMap _root_.id |>.Nodup := by
      simpa [codeSlots, Equiv.Corr.slotOf] using hN
    have hx : x ∉ sc.filterMap _root_.id := by
      have := hN'; simp only [List.filterMap_append, List.append_assoc] at this
      exact fun hm => (List.nodup_append.1 this).2.2 x hm x (by simp) rfl
    obtain ⟨sl, hst⟩ := Equiv.Sim.CodeCall.stepI_op' hER cfg f fn lb ρ
    obtain ⟨r, y, dt, hop, hex, hty, hrel, hoom⟩ :=
      instr_sim2 (H := LLVM2Lean.IR.Mem) cfg.fp sl hE hER hF1 hw1
    have hstep : ∀ (v : Val), y = .ok v → ∀ (call : CallTarget → M Ret) (t : Term)
        (rest : List Inst) (o : Orc) (s : St),
        (blockStep (instsB cfg m call f fn lb t ρ ((i :: is) ++ rest))).run o s =
          (blockStep (instsB cfg m call f fn lb t (ρ.push v) (is ++ rest))).run o s := by
      intro v hy call t rest o s; subst hy
      simp only [List.cons_append, instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
      rw [Equiv.Sim.Instr.exec_tgt_op hER ρ [] cfg.fp sl m.target, show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; simp
    cases hrel with
    | oom => exact absurd rfl hoom
    | ub msg why =>
      right
      refine ⟨msg, why, by simp [codeLocals2, instrLocals2, hop], fun r va kv st hst' => ?_,
        fun call t rest o s => ?_⟩
      · rw [denote_code_cons, bind_bind, denote_instr_op, bind_bind]
        refine (VRun_op2 r e _ st _ (hst' ▸ hop)).trans ?_
        rw [VRun_EOU_ub]; exact .refl _
      · simp only [List.cons_append, instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
        rw [Equiv.Sim.Instr.exec_tgt_op hER ρ [] cfg.fp sl m.target, show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; simp
    | val v w hv =>
      have hE' := EnvRel.push hE hx hty hv
      have hl1 : instrLocals2 l ((IId x, INSTR_Op e), md) = some (Maps.add x v l) := by
        simp [instrLocals2, hop]
      rcases ih (Γ := Γ.push i.resultTy) (k := k + 1) hE' hFr hN' hwr with
        ⟨l', ρ', hc, hE'', hV, hL⟩ | ⟨msg, why, hc, hv', hL⟩
      · left
        refine ⟨l', ρ', by simp [codeLocals2, hl1, hc], ?_, fun r va kv st hst' => ?_,
          fun call t rest o s => (hstep w rfl call t rest o s).trans (hL call t rest o s)⟩
        · have e1 : Γ.push i.resultTy ++ (is.map Inst.resultTy).toArray =
              Γ ++ ((i :: is).map Inst.resultTy).toArray := by
            simp [← Array.append_singleton, Array.append_assoc]
          rw [← e1]; simpa [codeSlots, Equiv.Corr.slotOf] using hE''
        · rw [denote_code_cons, bind_bind]
          refine (VRun_instr2 r _ va _ st _ (hst' ▸ hl1)).trans ?_
          subst hst'
          simpa using hV r va kv (withLocals st (Maps.add x v (locals st))) (by simp)
      · right
        refine ⟨msg, why, by simp [codeLocals2, hl1, hc], fun r va kv st hst' => ?_,
          fun call t rest o s => (hstep w rfl call t rest o s).trans (hL call t rest o s)⟩
        rw [denote_code_cons, bind_bind]
        refine (VRun_instr2 r _ va _ st _ (hst' ▸ hl1)).trans ?_
        subst hst'
        simpa using hv' r va kv (withLocals st (Maps.add x v (locals st))) (by simp)

/-- **An F2 block's code up to its first call** (`CodeCall.code_call_sim` with `instrOkD2`). -/
theorem code_call_sim2 {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {pre rest : code dtyp} {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd}
    {is : List Inst} (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (k : Nat)
    (hE : EnvRel ι sc Γ l ρ) (hC : CodeRel m sc (pre ++ ((id, ins), md) :: rest) is)
    (hF : pre.all (fun p => instrOkD2 false none p.1) = true)
    (hN : ((sc ++ codeSlots pre).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wfList m Γ k is = .ok ()) :
    ∃ (isp : List Inst) (ic : Inst) (isr : List Inst),
      is = isp ++ ic :: isr ∧ CodeRel m sc pre isp ∧
      InstRel m (sc ++ codeSlots pre) id ins md ic ∧
      CodeRel m (sc ++ codeSlots pre ++ [Equiv.Corr.slotOf id]) rest isr ∧
      LLVM2Lean.IR.Inst.wf m (Γ ++ (isp.map Inst.resultTy).toArray) ic = .ok () ∧
      LLVM2Lean.IR.Inst.wfList m ((Γ ++ (isp.map Inst.resultTy).toArray).push ic.resultTy)
        (k + isp.length + 1) isr = .ok () ∧
      ((∃ (l' : local_env) (ρ' : Env), codeLocals2 l pre = some l' ∧
        EnvRel ι (sc ++ codeSlots pre) (Γ ++ (isp.map Inst.resultTy).toArray) l' ρ' ∧
        (∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
          locals st = l →
          TauTo (r.run (ITree.bind (denote_code (pre ++ ((id, ins), md) :: rest) va) kv) st)
            (r.run (ITree.bind (denote_code (((id, ins), md) :: rest) va) kv) (withLocals st l'))) ∧
        ∀ (call : CallTarget → M Ret) (t : Term) (o : Orc) (s : St),
          (blockStep (instsB cfg m call f fn lb t ρ is)).run o s =
            (blockStep (instsB cfg m call f fn lb t ρ' (ic :: isr))).run o s) ∨
      (∃ (msg : string) (why : String), codeLocals2 l pre = none ∧
        (∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
          locals st = l →
          TauTo (r.run (ITree.bind (denote_code (pre ++ ((id, ins), md) :: rest) va) kv) st)
            (raiseUB msg)) ∧
        ∀ (call : CallTarget → M Ret) (t : Term) (o : Orc) (s : St),
          (blockStep (instsB cfg m call f fn lb t ρ is)).run o s = .ret [] (.error (.ub why), s))) := by
  obtain ⟨isp, is₂, rfl, hCp, hC2⟩ := Equiv.Sim.CodeCall.codeRel_append hC
  cases hC2 with
  | @cons _ _ _ _ _ ic isr hI _ hR =>
  obtain ⟨hwp, hw2⟩ := Equiv.Sim.CodeCall.wfList_append hw
  obtain ⟨hwc, hwr⟩ := wfList_cons hw2
  refine ⟨isp, ic, isr, rfl, hCp, hI, hR, hwc, hwr, ?_⟩
  rcases prefix_sim2 cfg f fn lb k hE hCp hF hN hwp with
    ⟨l', ρ', hc, hE', hV, hL⟩ | ⟨msg, why, hc, hV, hL⟩
  · refine .inl ⟨l', ρ', hc, hE', fun r va kv st hst => ?_, fun call t o s => hL call t _ o s⟩
    rw [denote_code_append, bind_bind]
    exact hV r va _ st hst
  · refine .inr ⟨msg, why, hc, fun r va kv st hst => ?_, fun call t o s => hL call t _ o s⟩
    rw [denote_code_append, bind_bind]
    exact hV r va _ st hst

omit [Who] in
/-- **The first call of an F2 code** (`CodeCall.code_first_call` with `instrOkD2`/`callOkD2`). -/
theorem code_first_call2 {defs : List function_id} :
    ∀ (c : code dtyp), c.all (fun p => instrOkD2 false (some defs) p.1) = true →
      c.all (fun p => instrOkD2 false none p.1) = true ∨
      ∃ (pre rest : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
        (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
        (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
        c = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest ∧
        pre.all (fun p => instrOkD2 false none p.1) = true ∧
        callOkD2 defs id (.INSTR_Call (dt, fe) args anns obs) = true ∧
        rest.all (fun p => instrOkD2 false (some defs) p.1) = true
  | [], _ => .inl rfl
  | (((id, ins), md) :: c), h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hsplit : (∃ (dt : dtyp) (fe : exp dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
        (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)),
        ins = .INSTR_Call (dt, fe) args anns obs) ∨ instrOkD2 false none (id, ins) = true := by
      cases ins with
      | INSTR_Call fn args anns obs => exact .inl ⟨fn.1, fn.2, args, anns, obs, rfl⟩
      | _ => right; revert h1; cases id <;> simp [instrOkD2]
    rcases hsplit with ⟨dt, fe, args, anns, obs, rfl⟩ | h1'
    · exact .inr ⟨[], c, id, dt, fe, args, anns, obs, md, rfl, rfl, by simpa [instrOkD2] using h1, h2⟩
    · rcases code_first_call2 c h2 with h | ⟨pre, rest, id', dt, fe, args, anns, obs, md', rfl, hp, hc, hr⟩
      · exact .inl (by simp [h1', h])
      · exact .inr ⟨((id, ins), md) :: pre, rest, id', dt, fe, args, anns, obs, md', rfl,
          by simp [h1', hp], hc, hr⟩

end Block

/-! ## φ-values and terminators -/

section Phi
variable [Who]

/-- `Term.opd_eval` for F2 atoms (`atomD2`, at a `tyD2` type): the values exist, and are related
at every type the operand checks at. -/
theorem opd_eval2 {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {dt : dtyp} {e : exp dtyp} {o : Opd}
    (hE : EnvRel ι sc Γ l ρ) (hO : OpdRel m sc dt e o) (ha : atomD2 e = true) (hty : tyD2 dt = true) :
    ∃ (dv : dvalue) (w : Val), atomVal2 l (some dt) e = some dv ∧ (Opd.eval ρ o : LLVM2Lean.IR.M Val) = pure w ∧
      ∀ t, TyRel dt t → Opd.HasTy m Γ o t → ValRel ι dt dv w := by
  cases hO with
  | loc hx =>
    obtain ⟨dv, w, h1, h2, h3⟩ := Equiv.Sim.Term.opd_eval hE (.loc hx) (by simp [atomD])
    exact ⟨dv, w, by rw [atomVal2_atomD _ _ _ (by simp [atomD])]; exact h1, h2, h3⟩
  | const hK =>
    obtain ⟨dv, w, h1, h2, h3⟩ := const_sim2 (H := LLVM2Lean.IR.Mem) (ι := ι) (l := l) hK ha hty
    exact ⟨dv, w, h1, by simpa [Opd.eval] using h2, fun _ _ _ => h3⟩

/-- **φ-values across a jump, F2** (`Term.phis_sim` with `phiOkD2` and `phiVals2`). -/
theorem phis_sim2 {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {src : block_id} (hE : EnvRel ι sc Γ l ρ) :
    ∀ {phis : VPhis} {os : List Opd}, PhiArgsRel m sc src phis os →
    phis.all (fun p => phiOkD2 p.1.2) = true →
    ∃ (vs : List (local_id × dvalue)) (ws : List Val),
      phiVals2 l src phis = some vs ∧ (Opd.evalList ρ os : M (List Val)) = pure ws ∧
      vs.map Prod.fst = phiIds phis ∧ ws.length = os.length ∧ os.length = phis.length ∧
      ∀ (ts : List LLVM2Lean.IR.Ty), PhiParamsRel phis ts →
        (∀ p ∈ os.zip ts, Opd.HasTy m Γ p.1 p.2) →
        ∀ (i : Nat) (x : local_id) (v : dvalue) (w : Val) (t : LLVM2Lean.IR.Ty),
          vs[i]? = some (x, v) → ws[i]? = some w → ts[i]? = some t →
          ∃ dt, TyRel dt t ∧ ValRel ι dt v w
  | _, _, .nil, _ => ⟨[], [], rfl, by simp [Opd.evalList], rfl, rfl, rfl, fun _ _ _ i => by simp⟩
  | _, _, @PhiArgsRel.cons _ _ _ x fm dt ins md e o rest os has ho _ hr, hF => by
    simp only [List.all_cons, Bool.and_eq_true] at hF
    obtain ⟨hF1, hFr⟩ := hF
    simp only [Equiv.Corr.phiOkD2, Bool.and_eq_true, List.all_eq_true] at hF1
    obtain ⟨⟨-, hd⟩, hall⟩ := hF1
    have ha : atomD2 e = true := by
      obtain ⟨⟨b, e'⟩, hm, rfl⟩ := List.mem_map.1 (Equiv.Corr.assoc_mem has)
      exact hall _ hm
    obtain ⟨dv, w, h1, h2, h3⟩ := opd_eval2 hE ho ha hd
    obtain ⟨vs, ws, g1, g2, g3, g4, g5, g6⟩ := phis_sim2 hE hr hFr
    refine ⟨(x, dv) :: vs, w :: ws, ?_, ?_, ?_, by simp [g4], by simp [g5], ?_⟩
    · simp [phiVals2, has, h1, g1]
    · simp only [Opd.evalList, List.mapM_cons] at g2 ⊢
      rw [h2, g2]; simp
    · simp [phiIds, g3]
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

end Phi

section Term
variable [Who] {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}

/-! ### Return-value attributes and jumps, F2 -/

theorem applyLeaf_int_none (n : Nat) (p : LLVM2Lean.IR.PVal n) :
    (LLVM2Lean.IR.ValMd.applyLeaf ({ range := none, nonnull := false, align := none } : LLVM2Lean.IR.ValMd) (.int n p) : M Val) = pure (.int n p) := by
  cases p <;> rfl
theorem checkAttrs_empty_vec (what : String) (ws : List Val) (h : ∀ w ∈ ws, ∃ n p, w = Val.int n p) :
    (LLVM2Lean.IR.checkAttrs what {} (.vec ws) : M Val) = pure (.vec ws) := by
  simp only [LLVM2Lean.IR.checkAttrs, show LLVM2Lean.IR.ParamAttrs.unchecked {} = none from rfl]
  simp [LLVM2Lean.IR.ValMd.applyPoison]
  suffices hm : ∀ ws : List Val, (∀ w ∈ ws, ∃ n p, w = Val.int n p) →
      (List.mapM ({ } : LLVM2Lean.IR.ValMd).applyLeaf ws : M (List Val)) = pure ws by
    rw [hm ws h]; rfl
  intro ws h
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨n, p, rfl⟩ := h w (by simp)
    rw [List.mapM_cons, ih (fun w hw => h w (by simp [hw]))]
    cases p <;> rfl
theorem checkAttrs_empty_agg (what : String) (ws : List Val) :
    (LLVM2Lean.IR.checkAttrs what {} (.agg ws) : M Val) = pure (.agg ws) := by
  simp only [LLVM2Lean.IR.checkAttrs, show LLVM2Lean.IR.ParamAttrs.unchecked {} = none from rfl]
  simp [LLVM2Lean.IR.ValMd.applyPoison, LLVM2Lean.IR.ValMd.applyLeaf]
omit [Who] in
theorem eltsInt {ι : PtrMap} {sz : positive} : ∀ {vs : List dvalue} {ws : List Val},
    ValRelElts ι (.DTYPE_Base (.DTYPE_I sz)) vs ws → ∀ w ∈ ws, ∃ n p, w = Val.int n p
  | _, _, .nil _, w, hw => by simp at hw
  | _, _, .cons hv he, w, hw => by
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · rcases Equiv.Sim.Term.ValRel.int_cases hv with ⟨x, -, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨_, _, rfl⟩
    · exact eltsInt he w hw
theorem checkAttrs_empty_tyD2 {ι : PtrMap} {dt : Vellvm.Syntax.DynamicTypes.dtyp} {v : Vellvm.Semantics.DynamicValues.dvalue} {w : Val}
    (h : ValRel ι dt v w) (hd : Equiv.Corr.tyD2 dt = true) (what : String) :
    (LLVM2Lean.IR.checkAttrs what {} w : M Val) = pure w := by
  have hint : ∀ {sz v w}, ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v w → ∃ n p, w = Val.int n p := by
    intro sz v w h
    rcases Equiv.Sim.Term.ValRel.int_cases h with ⟨x, -, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨_, _, rfl⟩
  cases h with
  | int sz x => exact Equiv.Sim.Term.checkAttrs_empty_int _ _ _
  | struct => exact checkAttrs_empty_agg _ _
  | arr => exact checkAttrs_empty_agg _ _
  | vec n de t vs ws ht hl he =>
    obtain ⟨sz, rfl⟩ : ∃ sz, de = .DTYPE_Base (.DTYPE_I sz) := by
      revert hd; cases de <;> simp [Equiv.Corr.tyD2]
      rename_i b; cases b <;> simp <;> rfl
    apply checkAttrs_empty_vec
    intro w hw
    exact eltsInt he w hw
  | poison dt t ht =>
    cases dt with
    | DTYPE_Base b =>
      cases b <;> simp [Equiv.Corr.tyD2] at hd
      simp [Equiv.Bridge.toTy?] at ht; subst ht
      exact Equiv.Sim.Term.checkAttrs_empty_int _ _ _
    | DTYPE_Array b n de =>
      cases b
      · simp [Equiv.Bridge.toTy?] at ht; obtain ⟨t', -, rfl⟩ := ht
        exact checkAttrs_empty_agg _ _
      · obtain ⟨sz, rfl⟩ : ∃ sz, de = .DTYPE_Base (.DTYPE_I sz) := by
          revert hd; cases de <;> simp [Equiv.Corr.tyD2]
          rename_i b; cases b <;> simp <;> rfl
        simp [Equiv.Bridge.toTy?] at ht; subst ht
        apply checkAttrs_empty_vec
        intro w hw
        simp [Val.fill] at hw
        exact ⟨_, _, hw.2⟩
    | DTYPE_Struct pk dts =>
      simp [Equiv.Bridge.toTy?] at ht; obtain ⟨t', -, rfl⟩ := ht
      exact checkAttrs_empty_agg _ _
  | _ => simp [Equiv.Corr.tyD2] at hd

/-- `Term.jump_sim` with `phiOkD2` and `phiVals2` (`phis_sim2`). -/
theorem jump_sim2 {ι : PtrMap} {fn : Func} {bs : List VBlock} {w : FnWit}
    {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env} {src tgt : block_id}
    {j : LLVM2Lean.IR.Jump} {lb : Label}
    (hE : EnvRel ι sc Γ l ρ) (hJ : Equiv.Corr.JumpRel m bs w sc src tgt j)
    (hφ : ∀ vb ∈ bs, vb.blk_phis.all (fun p => phiOkD2 p.1.2) = true)
    (hw : LLVM2Lean.IR.Edge.wf m fn lb ⟨Γ, [], false, j⟩ = .ok ()) (o : Orc) (s : St) :
    ∃ (vb : VBlock) (tb : Block) (vs : List (local_id × dvalue)) (ρ' : Env),
      findBlock tgt bs = some vb ∧ w.labels[j.target]? = some tgt ∧ fn.blocks[j.target]? = some tb ∧
      (blockStep (LLVM2Lean.IR.jumpB fn ρ [] [] j : LLVM2Lean.IR.BMl Ret)).run o s =
        .ret [] (.ok (.inl (j.target, ρ')), s) ∧
      phiVals2 l src vb.blk_phis = some vs ∧
      (PhiParamsRel vb.blk_phis tb.params →
        ((sc.take tb.inherit).filterMap id ++ phiIds vb.blk_phis).Nodup →
        EnvRel ι (sc.take tb.inherit ++ (phiIds vb.blk_phis).map some)
          (Γ.take tb.inherit ++ tb.params.toArray) (addAll l vs) ρ') := by
  obtain ⟨-, hlab, vb, hfind, hpa⟩ := hJ
  obtain ⟨tb, htb, -, hlen, -, hty, -⟩ := LLVM2Lean.IR.Edge.wf_ok hw
  simp only [List.length_nil, Nat.zero_add, List.drop_zero] at hlen hty
  have hvb : vb ∈ bs := List.mem_of_find?_eq_some hfind
  obtain ⟨vs, ws, g1, g2, g3, g4, g5, g6⟩ := phis_sim2 hE hpa (hφ vb hvb)
  refine ⟨vb, tb, vs, Env.jump ρ tb.inherit ws, hfind, hlab, htb, ?_, g1, fun hpp hN => ?_⟩
  · simp only [LLVM2Lean.IR.jumpB, FVM.blockStep_lift_bind, LLVM2Lean.IR.block?_of htb]
    have : ρ ++ ([] : List Val).toArray = ρ := by simp
    simp [this, g2]
  · have hvl : vs.length = vb.blk_phis.length := by
      rw [← List.length_map (f := Prod.fst), g3]; simp [phiIds]
    exact Equiv.Sim.Term.EnvRel.jump hE tb.inherit _ tb.params vs ws g3 (by omega)
      (by rw [Equiv.Sim.Term.PhiParamsRel.length hpp]; omega) (g6 tb.params hpp hty) hN

omit [Who] in
/-- `VRun_term_ret` for `atomVal2`. -/
theorem VRun_term_ret2 {R O : Type} (r : Runner R O) (iid : instr_id) (dt : dtyp) (op : exp dtyp)
    (md : List (metadata dtyp)) (k : block_id ⊕ dvalue → CFGtop R) (s : FusedS) (v : dvalue)
    (h : atomVal2 (locals s) (some dt) op = some v) :
    TauTo (r.run (ITree.bind (denote_terminator ((iid, TERM_Ret (dt, op)), md)) k) s) (r.run (k (.inr v)) s) := by
  simp only [denote_terminator, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  exact VRun_atom2 r _ _ _ s v h

/-- **Terminators, F2** (`Term.term_sim_edge` with `termOkD2`, `phiOkD2` and `phiVals2`): `ret`
of an F2 typed atom, `ret void`, UB, or a jump along a well-formed edge. -/
theorem term_sim_edge2 {ι : PtrMap} {bs : List VBlock} {w : FnWit} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {src : block_id} {iid : instr_id} {md : List (metadata dtyp)}
    {vt : terminator dtyp} {t : Term} {lb : Label}
    (hE : EnvRel ι sc Γ l ρ) (hT : TermRel m bs w sc src fn.ty.ret vt t)
    (hF : termOkD2 vt = true)
    (hφ : ∀ vb ∈ bs, vb.blk_phis.all (fun p => phiOkD2 p.1.2) = true)
    (hra : fn.retAttrs = {})
    (hw : LLVM2Lean.IR.Term.wf m fn lb Γ t = .ok ()) (o : Orc) (s : St) :
    (∃ (dt : dtyp) (v : dvalue) (x : Val), TyRel dt fn.ty.ret ∧ ValRel ι dt v x ∧
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        locals st = l →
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
      phiVals2 l src vb.blk_phis = some vs ∧
      (PhiParamsRel vb.blk_phis tb.params →
        ((sc.take tb.inherit).filterMap id ++ phiIds vb.blk_phis).Nodup →
        EnvRel ι (sc.take tb.inherit ++ (phiIds vb.blk_phis).map some)
          (Γ.take tb.inherit ++ tb.params.toArray) (addAll l vs) ρ') ∧
      LLVM2Lean.IR.Edge.wf m fn lb ⟨Γ, [], false, j⟩ = .ok ()) := by
  simp only [LLVM2Lean.IR.Term.wf, FVM.FrontendKit.Check.bind_eq_ok,
    LLVM2Lean.IR.Opd.checkAll_eq_ok, FVM.FrontendKit.Check.allOk_eq_ok] at hw
  obtain ⟨hops, -, hedges⟩ := hw
  cases hT with
  | @ret dt e o hty hO =>
    simp only [termOkD2, tatomD2, Bool.and_eq_true] at hF
    obtain ⟨dv, w', hav, hev, hrel⟩ := opd_eval2 hE hO hF.2 hF.1
    have hv := hrel fn.ty.ret hty (hops (o, fn.ty.ret) (by simp [LLVM2Lean.IR.Term.opdTys]))
    refine .inl ⟨_, dv, w', hty, hv, fun r k st hst => VRun_term_ret2 r iid _ e md k st dv (hst ▸ hav), ?_⟩
    have hca : (LLVM2Lean.IR.checkAttrs s!"return value of @{fn.name}" fn.retAttrs w' : M Val) = pure w' := by
      rw [hra]; exact checkAttrs_empty_tyD2 hv hF.1 _
    simp only [termB, FVM.blockStep_lift_bind, hev, hca, pure_bind]
  | retVoid h =>
    exact .inr (.inl ⟨rfl, h, fun r k st => .of_eq (VRun_term_ret_void r iid md k st), rfl⟩)
  | unreachable =>
    exact .inr (.inr (.inl ⟨_, "unreachable", fun r k st _ => .of_eq (Equiv.Sim.Term.VRun_term_unreachable' r iid md k st),
      Equiv.Sim.L.blockStep_unreachable ρ s⟩))
  | @br tgt j hJ =>
    have he := hedges ⟨Γ, [], false, j⟩ (by simp [LLVM2Lean.IR.Term.edges])
    obtain ⟨vb, tb, vs, ρ', h1, h2, h3, h4, h5, h6⟩ := jump_sim2 hE hJ hφ he o s
    exact .inr (.inr (.inr ⟨tgt, vb, j, tb, vs, ρ', h1, h2, h3,
      fun r k st _ => .of_eq (VRun_term_br1 r iid tgt md k st), by simpa [termB] using h4, h5, h6, he⟩))
  | @condBr e c b1 b2 j1 j2 hO hJ1 hJ2 =>
    simp only [termOkD2, Equiv.Corr.termOkD, Bool.and_eq_true] at hF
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
        obtain ⟨vb, tb, vs, ρ', h1, h2, h3, h4, h5, h6⟩ := jump_sim2 hE hJ1 hφ he o s
        refine .inr (.inr (.inr ⟨b1, vb, j1, tb, vs, ρ', h1, h2, h3, fun r k st hst => ?_, ?_, h5, h6, he⟩))
        · have := hV r k st hst
          split at this
          · exact this
          · rename_i h; exact absurd (heq.2 hc) h
        · rw [hL, if_pos hc]; exact h4
      · have he := hedges ⟨Γ, [], false, j2⟩ (by simp [LLVM2Lean.IR.Term.edges])
        obtain ⟨vb, tb, vs, ρ', h1, h2, h3, h4, h5, h6⟩ := jump_sim2 hE hJ2 hφ he o s
        refine .inr (.inr (.inr ⟨b2, vb, j2, tb, vs, ρ', h1, h2, h3, fun r k st hst => ?_, ?_, h5, h6, he⟩))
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
    simp only [termOkD2, Equiv.Corr.termOkD, Equiv.Corr.intAtomD, Bool.and_eq_true] at hF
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
        obtain ⟨vb, tb, vs, ρ', g1, g2, g3, g4, g5, g6⟩ := jump_sim2 hE hJd hφ he o s
        exact .inr (.inr (.inr ⟨dflt, vb, jd, tb, vs, ρ', g1, g2, g3, fun r k st hst => hV r k st hst _ h2,
          by rw [hL jd (.inl ⟨h1, rfl⟩)]; exact g4, g5, g6, he⟩))
      · have he := hedges ⟨Γ, [], false, p.2⟩ (by simp [LLVM2Lean.IR.Term.edges]; exact .inr ⟨p.1, hp⟩)
        obtain ⟨vb, tb, vs, ρ', g1, g2, g3, g4, g5, g6⟩ := jump_sim2 hE hJ hφ he o s
        exact .inr (.inr (.inr ⟨tgt, vb, p.2, tb, vs, ρ', g1, g2, g3, fun r k st hst => hV r k st hst _ h2,
          by rw [hL p.2 (.inr ⟨p, h1, rfl⟩)]; exact g4, g5, g6, he⟩))
    · refine .inr (.inr (.inl ⟨_, "switch on poison",
        fun r k st hst => Equiv.Sim.Term.VRun_term_switch_poison' r iid _ e dflt brs md k st (hst ▸ hav), ?_⟩))
      simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
      erw [Equiv.Sim.Term.asCond_poison]; rfl

end Term

/-! ## Calls -/

/-! ## Direct calls: helpers -/

section CallHelpers
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L Equiv.Sim.Call

section CallL
variable [Who] {cfg : SemCfg} {m : Module} {o : Orc}

/-- A boundary value that the attribute checks of an F2 call site leave as it is: no attribute
on either side (`checkAttrsAll` at `[{}, {}]`, no metadata). -/
def PlainV (w : Val) : Prop :=
  ∀ (what : String) (pend : Bool), (checkAttrsAll what [({} : ParamAttrs), {}] {} w pend : M Val) = pure w

theorem applyPoison_of_checkAttrs (what : String) (w : Val)
    (h : (checkAttrs what {} w : M Val) = pure w) :
    (({} : ValMd).applyPoison w : M Val) = pure w := by
  have : (checkAttrs what {} w : M Val) = ({} : ValMd).applyPoison w := by
    simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
    simp
  rw [← this, h]

theorem plainV_of_checkAttrs (w : Val) (h : (checkAttrs "" {} w : M Val) = pure w) : PlainV w := by
  intro what pend
  have hp := applyPoison_of_checkAttrs "" w h
  unfold checkAttrsAll
  simp [show ({} : ParamAttrs).unchecked = none from rfl, checkDeref,
    show ({} : ParamAttrs).derefBytes = 0 from rfl, hp]

theorem plainV_unit : PlainV .unit := fun what _ => by
  unfold checkAttrsAll
  simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl, ValMd.applyLeaf]
  intro h; exact absurd rfl h

theorem checkArg_plainV (what : String) {v : Val} (hv : PlainV v) :
    (checkArg what [{}, {}] v : M ArgPre) = pure (.val v) := by
  unfold checkArg
  rw [hv what true, pure_bind]
  unfold checkAbi
  simp only [List.any_cons, List.any_nil]
  rw [argPre_eq_val (by decide)]
  rfl

theorem run_checkCallArgs2 {ρ : Env} {ps : List ParamAttrs} {s : St}
    (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (args : List Arg) (vs : List Val), args.length = vs.length →
      args.all (fun a => a.attrs == {}) = true →
      (∀ p ∈ args.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ PlainV p.2) →
      (checkCallArgs ρ ps i args : M _).run o s = .ret [] (.ok (vs.map .val), s)
  | _, [], [], _, _, _ => rfl
  | i, a :: as, v :: vs, hl, ha, hev => by
    obtain ⟨t, op, at'⟩ := a
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at ha
    obtain ⟨rfl, ha⟩ := ha
    obtain ⟨he, hpv⟩ := hev _ List.mem_cons_self
    have ih := run_checkCallArgs2 hps (i + 1) as vs (by simpa using hl) ha
      fun p hp => hev p (List.mem_cons_of_mem _ hp)
    simp only [checkCallArgs, hps i]
    rw [run_bind_ret he, checkArg_plainV _ hpv, pure_bind, run_bind_ret ih]
    rfl
  | _, [], _ :: _, hl, _, _ => by simp at hl
  | _, _ :: _, [], hl, _, _ => by simp at hl

theorem beginCall2 {caller : Func} {ρ : Env} {g : FnId} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {vs : List Val} {s : St}
    (hdir : directOK m g fty args {} = true)
    (hat : args.all (fun a => a.attrs == {}) = true)
    (hpa : (m.funcs[g]?.map (·.paramAttrs.all (· == {}))) = some true)
    (hlen : args.length = vs.length)
    (hev : ∀ p ∈ args.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ PlainV p.2) :
    (beginCall cfg m caller ρ ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ : M _).run o s =
      .ret [] (.ok (.inl ⟨.fn g, vs, args.map (·.ty), {}⟩), s) := by
  rw [beginCall_defined_eq caller ρ g fty args {} {} tk {} cc hdir]
  have hps : ∀ i, ((m.funcs[g]?.map (·.paramAttrs.map ParamAttrs.valueChecks)).getD []).getD i {}
      = {} := by
    intro i
    cases hg : m.funcs[g]? with
    | none => simp
    | some fn =>
      rw [hg] at hpa
      simp only [Option.map_some, Option.some.injEq] at hpa
      simp only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
        List.getElem?_map]
      cases hi : fn.paramAttrs[i]? with
      | none => rfl
      | some a =>
        have := List.all_eq_true.1 hpa a (List.mem_of_getElem? hi)
        simp only [beq_iff_eq] at this
        subst this; rfl
  have hch : Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ cfg = 0 := by
    simp only [Call.copyCharge, byvalBytes]
    refine byvalBytes_plain _ _ 0 ?_
    simpa [List.all_map] using hat
  simp only [evalCallArgs, hch, chargeCopies_zero, bind_assoc]
  rw [run_bind_ret (run_checkCallArgs2 hps 0 args vs hlen hat hev)]
  simp only [checkStoreBacks_vals, raiseRefused_vals, makeCopies_vals, pure_bind]
  rfl

theorem resumeI2_ret {caller : Func} {ρ : Env} {g : FnId} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {vs : List Val} {w : Val}
    (hat : args.all (fun a => a.attrs == {}) = true) (hw : PlainV w) :
    (resumeI caller ρ ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ {} vs {}
      false (Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ cfg)
      (.ret w) : M _) = pure (.inl w) := by
  have hch : Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ cfg = 0 := by
    simp only [Call.copyCharge, byvalBytes]
    refine byvalBytes_plain _ _ 0 ?_
    simpa [List.all_map] using hat
  simp only [resumeI, callResult, hch, releaseCopies_zero, checkReturnedArgs_plain _ _ hat,
    returnedArgsBad_plain _ _ hat, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [hw]; simp; rfl

theorem resumeI2_ret_tail {caller : Func} {ρ : Env} {g : FnId} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {vs : List Val} {w : Val}
    (hbv : caller.paramAttrs.all (·.byval.isNone) = true)
    (hat : args.all (fun a => a.attrs == {}) = true) (hw : PlainV w) (s : St) :
    (resumeI caller ρ ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ {} vs {}
      true (Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ cfg)
      (.ret w) : M _).run o s = .ret [] (.ok (.inl w), s.setMem (s.hideMem false)) := by
  have hch : Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ cfg = 0 := by
    simp only [Call.copyCharge, byvalBytes]
    refine byvalBytes_plain _ _ 0 ?_
    simpa [List.all_map] using hat
  have h0 := resumeI2_ret (cfg := cfg) (caller := caller) (ρ := ρ) (g := g) (fty := fty) (tk := tk) (cc := cc)
    (vs := vs) hat hw
  simp only [resumeI, hch, releaseCopies_zero, ↓reduceIte, Bool.false_eq_true, pure_bind] at h0 ⊢
  rw [run_bind_ret (run_hideFrame hbv s)]
  rw [h0]; rfl

structure CallF2 (m : Module) (ρ : Env) (c : LLVM2Lean.IR.Call) (g : FnId) (fn : Func)
    (ws : List Val) : Prop where
  callee : c.callee = .defined g
  func : m.funcs[g]? = some fn
  fty : fn.ty = c.fty
  varargs : c.fty.varargs = false
  argAttrs : c.args.all (fun a => a.attrs == {}) = true
  attrs : c.attrs = {}
  retAttrs : c.retAttrs = {}
  md : c.md = {}
  cc : c.cc = none
  fnParams : fn.paramAttrs.all (· == {}) = true
  fnRet : fn.retAttrs = {}
  len : ws.length = c.args.length
  eval : ∀ (j : Nat) (a : LLVM2Lean.IR.Arg) (w : Val), c.args[j]? = some a → ws[j]? = some w →
    (Opd.eval ρ a.val : M Val) = pure w
  plain : ∀ w ∈ ws, PlainV w


theorem CallF2.hev {m : Module} {ρ : Env} {c : Call} {g : FnId} {fn : Func} {ws : List Val}
    (hC : CallF2 m ρ c g fn ws) (o : Orc) (s : St) :
    ∀ p ∈ c.args.zip ws, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
      PlainV p.2 := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
  have hj' := hj
  simp only [List.length_zip] at hj'
  simp only [List.getElem_zip]
  refine ⟨?_, hC.plain _ (List.getElem_mem _)⟩
  rw [hC.eval j _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))]
  rfl

/-- **A call instruction, not `tail`, around the callee's run** (every oracle `o`, state `s`):
the block step is the callee's run from `s` then `kL`; the callee's meaning `call` is arbitrary
(`Module.call cfg m`, or an approximant of it for fixpoint induction: the proof does not unfold it); `kL` on an integer or `unit` result `w`
in state `s₂` is the rest of the block `k w` from `s₂` (`beginCall2`, `resumeI_F1`). -/
theorem blockStep_call2 {cfg : SemCfg} {call : CallTarget → M Ret} {m : Module} {f : FnId} {caller : Func} {lb : Label}
    {ρ : Env} {k : Val → LLVM2Lean.IR.BMl Ret} {c : LLVM2Lean.IR.Call} {g : FnId} {fn : Func}
    {ws : List Val} (hC : CallF2 m ρ c g fn ws) (htl : c.tail ≠ .tail) (hmt : c.tail ≠ .musttail)
    (o : Orc) (s : St) :
    ∃ kL : Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
      (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k (.call c))).run o s =
        Equiv.Sim.Call.thenK ((call ⟨.fn g, ws, c.args.map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), PlainV w →
        kL (.ret w) s₂ = (blockStep (k w)).run o s₂ := by
  have hev := CallF2.hev hC o s
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨hce, hg, hfty, hva, hat, hattrs, hra, hmd, hcc, hfp, hfr, hlen, _, _⟩ := hC
  simp only at hce hfty hva hat hattrs hra hmd hcc hlen htl hmt hev
  subst hce hattrs hra hmd hcc
  have hdir := directOK_nil hg hfty hva hat hfp hfr
  have hpa : (m.funcs[g]?.map (·.paramAttrs.all (· == {}))) = some true := by simp [hg, hfp]
  have hb := beginCall2 (cfg := cfg) (o := o) (caller := caller) (ρ := ρ) (tk := tk) (cc := none)
    hdir hat hpa hlen.symm hev
  have htlb : (tk == .tail || tk == .musttail) = false := by
    cases tk <;> simp_all
  simp only [LLVM2Lean.IR.stepI, FVM.blockStep_lift_bind, htlb, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind_ret hb]
  simp only [FVM.blockStep_lift_bind]
  have hra' : (CallTarget.retAttrs m ⟨.fn g, ws, args.map (·.ty), {}⟩ : M _) = pure {} := by
    simp only [CallTarget.retAttrs, Code.retAttrs, func?_of hg, hfr, pure_bind]
  rw [hra', pure_bind]
  refine ⟨fun r s₂ => (resumeI caller ρ ⟨.defined g, fty, args, {}, {}, tk, {}, none⟩ {} ws
      (CalleeLate.of m ws false (.fn g)) false (Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, none⟩ cfg) r
      >>= fun a => blockStep (match a with | .inl v => k v | .inr r => pure r)).run o s₂, ?_, ?_⟩
  · rw [FVM.SemM.run_bind]; unfold Equiv.Sim.Call.thenK; congr 1; funext p; rcases p with ⟨_ | _, _⟩ <;> rfl
  · intro w s₂ hw
    show FVM.SemM.run (_ >>= _) o s₂ = _
    rw [calleeLate_nil hg hfp hfr, resumeI2_ret hat hw, pure_bind]

/-- **A `tail` call instruction around the callee's run**: as `blockStep_call2`, the callee run
from the hidden state `s.setMem (s.hideMem true)` and the rest of the block from the revealed state
`s₂.setMem (s₂.hideMem false)` (`run_hideFrame`, `resumeI_F1_tail`). The caller has no `byval`
parameter (`hcb`). -/
theorem blockStep_call2_tail {cfg : SemCfg} {call : CallTarget → M Ret} {m : Module} {f : FnId} {caller : Func} {lb : Label}
    {ρ : Env} {k : Val → LLVM2Lean.IR.BMl Ret} {c : LLVM2Lean.IR.Call} {g : FnId} {fn : Func}
    {ws : List Val} (hC : CallF2 m ρ c g fn ws) (htl : c.tail = .tail)
    (hcb : caller.paramAttrs.all (·.byval.isNone) = true) (o : Orc) (s : St) :
    ∃ kL : Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
      (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k (.call c))).run o s =
        Equiv.Sim.Call.thenK ((call ⟨.fn g, ws, c.args.map (·.ty), {}⟩).run o
          (s.setMem (s.hideMem true))) kL ∧
      ∀ (w : Val) (s₂ : St), PlainV w →
        kL (.ret w) s₂ = (blockStep (k w)).run o (s₂.setMem (s₂.hideMem false)) := by
  have hev := CallF2.hev hC o s
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨hce, hg, hfty, hva, hat, hattrs, hra, hmd, hcc, hfp, hfr, hlen, _, _⟩ := hC
  simp only at hce hfty hva hat hattrs hra hmd hcc hlen htl hev
  subst hce hattrs hra hmd hcc htl
  have hdir := directOK_nil hg hfty hva hat hfp hfr
  have hpa : (m.funcs[g]?.map (·.paramAttrs.all (· == {}))) = some true := by simp [hg, hfp]
  have hb := beginCall2 (cfg := cfg) (o := o) (caller := caller) (ρ := ρ) (tk := .tail) (cc := none)
    hdir hat hpa hlen.symm hev
  have htlb : (TailKind.tail == .tail || TailKind.tail == .musttail) = true := rfl
  simp only [LLVM2Lean.IR.stepI, FVM.blockStep_lift_bind, htlb, ↓reduceIte]
  rw [run_bind_ret hb]
  simp only [FVM.blockStep_lift_bind]
  rw [run_bind_ret (run_hideFrame hcb s)]
  have hra' : (CallTarget.retAttrs m ⟨.fn g, ws, args.map (·.ty), {}⟩ : M _) = pure {} := by
    simp only [CallTarget.retAttrs, Code.retAttrs, func?_of hg, hfr, pure_bind]
  rw [hra', pure_bind]
  refine ⟨fun r s₂ => (resumeI caller ρ ⟨.defined g, fty, args, {}, {}, .tail, {}, none⟩ {} ws
      (CalleeLate.of m ws false (.fn g)) true (Call.copyCharge ⟨.defined g, fty, args, {}, {}, .tail, {}, none⟩ cfg) r
      >>= fun a => blockStep (match a with | .inl v => k v | .inr r => pure r)).run o s₂, ?_, ?_⟩
  · rw [FVM.SemM.run_bind]; unfold Equiv.Sim.Call.thenK; congr 1; funext p; rcases p with ⟨_ | _, _⟩ <;> rfl
  · intro w s₂ hw
    show FVM.SemM.run (_ >>= _) o s₂ = _
    rw [calleeLate_nil hg hfp hfr, FVM.SemM.run_bind, resumeI2_ret_tail hcb hat hw]
    simp only [FVM.T.ret_bind, FVM.T.prepend_nil]


end CallL

section CallV
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

theorem VRun_call_args2 {R O : Type} (r : Runner R O) (msg : string)
    (args : List ((dtyp × exp dtyp) × List param_attr))
    (hpa : args.all (fun p => p.2.isEmpty) = true) (k : List (dtyp × dvalue) → CFGtop R) (st : FusedS)
    (dvs : List dvalue)
    (h : args.mapM (fun p => atomVal2 (locals st) (some p.1.1) p.1.2) = some dvs) :
    TauTo (r.run (ITree.bind (denote_call_args args msg) k) st) (r.run (k (Equiv.Sim.Call.callArgs args dvs)) st) := by
  induction args generalizing dvs k with
  | nil =>
    simp only [List.mapM_nil] at h
    cases h
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq, bind_ret_l]
    exact .refl _
  | cons a args ih =>
    obtain ⟨⟨t, e⟩, at'⟩ := a
    simp only [List.all_cons, Bool.and_eq_true, List.isEmpty_iff] at hpa
    obtain ⟨rfl, hpa⟩ := hpa
    simp only [List.mapM_cons] at h
    cases hv : atomVal2 (locals st) (some t) e with
    | none => rw [hv] at h; cases h
    | some v =>
    rw [hv] at h
    cases hvs : List.mapM (fun p => atomVal2 (locals st) (some p.fst.fst) p.fst.snd) args with
    | none => simp only [hvs] at h; cases h
    | some vs =>
    simp only [hvs] at h
    cases h
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind, apply_attrs_nil, bind_ret_l] at ih ⊢
    refine (VRun_atom2 r (some t) e _ st v hv).trans ?_
    exact ih hpa _ vs hvs

/-- `VRun_call_instr`'s first half, at `post := Equiv.Sim.Call.callPost id dt anns md`. -/
theorem VRun_call_to_event2 {R O : Type} (r : Runner R O) (id : instr_id) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = none)
    (hpa : args.all (fun p => p.2.isEmpty) = true) (hfa : ann_fun_attributes anns = [])
    (k : Unit → CFGtop R) (st : FusedS) (dvs : List dvalue) (fv : dvalue)
    (hdvs : args.mapM (fun p => atomVal2 (locals st) (some p.1.1) p.1.2) = some dvs)
    (hfv : Maps.lookup (Name s) (globals st) = some fv) :
    TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st)
      (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv (Equiv.Sim.Call.callArgs args dvs)))
        (fun y => ITree.bind (Equiv.Sim.Call.callPost id dt anns md y) k)) st) := by
  simp only [denote_instr, Equiv.Sim.Call.operand_bundles_nil, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, hint,
    Equiv.Sim.Call.denote_exp'_global, Equiv.Sim.Call.call_eq, ITree.bind_eq, bind_bind, bind_ret_l, hfa, Equiv.Sim.Call.check_call_return_args]
  refine (VRun_call_args2 r _ args hpa _ st dvs hdvs).trans ?_
  simp only [bind_vis, bind_ret_l]
  refine (r.gread _ _ st fv hfv).trans ?_
  refine .of_eq ?_
  simp only [callPost, hfa, bind_bind]
  congr 2; funext y; congr 1; funext res
  cases res <;> cases id <;> rfl


end CallV

section CallS
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr
open Vellvm.Utils.ListUtil (map_monad repeat_acc repeat_acc_go)
open Equiv.Bridge (PtrMap TyRel TyRelList ValRel ValRelFields ValRelElts)
open Equiv.Corr (ConstRel ConstsRel ZeroConst atomD atomD2L tyD2 tyD2L)
open LLVM2Lean.IR (Ptr Const)
open Equiv.Ops (ResultRel)
open Equiv.Corr (OpdRel ExpInstRel CodeRel InstRel TermRel PhiArgsRel PhiParamsRel codeSlots phiIds
  findBlock VPhis VBlock FnWit atomD2 opOkD2 instrOkD2 callOkD2 phiOkD2 termOkD2 tatomD2)
open LLVM2Lean.IR (Env Ctx Val Opd Inst Term Block Func Module FnId Label Ret Outcome MG LHeap Who
  SemCfg CallTarget M St instsB termB leaveB)
open FVM (Orc blockStep)
open Equiv.Corr (InstRel callOkD2 tatomD2)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
variable [Who]

theorem plainV_of_tyD2' {ι : PtrMap} {dt : dtyp} {v : dvalue} {w : Val}
    (h : ValRel ι dt v w) (hd : tyD2 dt = true) : PlainV w :=
  plainV_of_checkAttrs w (checkAttrs_empty_tyD2 h hd "")

end CallS

end CallHelpers

section Call
variable [Who]

/-- **A direct call of F2** (`Call.call_sim` with `callOkD2`): as `call_sim`, with arguments read
by `atomVal2` and of any F2 register type (no "every argument is an integer" conjunct), and the
result of any F2 register type or `void`. `hM`, `hnd` as `call_sim`'s (from `InF2L`). -/
theorem call_sim2 {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {id : instr_id} {dt : dtyp} {fe : exp dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call}
    {defs : List function_id}
    (hE : EnvRel ι sc Γ l ρ)
    (hI : InstRel m sc id (.INSTR_Call (dt, fe) args anns obs) md (.call c))
    (hF : callOkD2 defs id (.INSTR_Call (dt, fe) args anns obs) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    (hM : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
      fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {}) (hnd : m.decls.size = 0) :
    ∃ (s : string) (g : FnId) (fn : Func) (dvs : List dvalue) (ws : List Val)
      (post : exc ⊕ dvalue → CFGtop Unit),
      fe = .EXP_Ident (.ID_Global (.Name s)) ∧ obs = [] ∧
      c.callee = .defined g ∧ m.funcs[g]? = some fn ∧ string.ofString fn.name = s ∧
      TyRel dt c.fty.ret ∧ c.tail ≠ .musttail ∧
      args.mapM (fun p => atomVal2 l (some p.1.1) p.1.2) = some dvs ∧
      dvs.length = args.length ∧ ws.length = c.args.length ∧
      fn.ty = c.fty ∧ c.fty.params = c.args.map (·.ty) ∧ c.fty.varargs = false ∧
      (∀ (j : Nat) (p : (dtyp × exp dtyp) × List param_attr) (a : LLVM2Lean.IR.Arg) (dv : dvalue)
          (w : Val),
        args[j]? = some p → c.args[j]? = some a → dvs[j]? = some dv → ws[j]? = some w →
        TyRel p.1.1 a.ty ∧ ValRel ι p.1.1 dv w) ∧
      -- Vellvm: up to the call event, and back
      (∀ {R O : Type} (r : Runner R O) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
          (k : Unit → CFGtop R) (st : FusedS) (fv : dvalue),
        locals st = l → Maps.lookup (Name s) (globals st) = some fv →
        TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, fe) args anns obs), md) va) k) st)
          (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv (Equiv.Sim.Call.callArgs args dvs)))
            (fun y => ITree.bind (post y) k)) st)) ∧
      (∀ {R O : Type} (r : Runner R O) (k : Unit → CFGtop R) (st : FusedS) (v : dvalue),
        TauTo (r.run (ITree.bind (post (.inr v)) k) st) (r.run (k ()) (Equiv.Sim.Call.callWrite id v st))) ∧
      -- LLVM2Lean: around the callee's run, not `tail`
      (c.tail ≠ .tail → ∀ (cfg : SemCfg) (call : CallTarget → M Ret) (f : FnId) (caller : Func)
          (lb : Label) (k : Val → LLVM2Lean.IR.BMl Ret) (o : Orc) (s₀ : St),
        ∃ kL : Ret → St → FVM.T LLVM2Lean.IR.Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
          (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k (.call c))).run o s₀ =
            Equiv.Sim.Call.thenK ((call ⟨.fn g, ws, c.args.map (·.ty), {}⟩).run o s₀) kL ∧
          ∀ (v : dvalue) (w : Val) (s₂ : St), ValRel ι dt v w →
            kL (.ret w) s₂ = (blockStep (k w)).run o s₂) ∧
      -- LLVM2Lean: `tail`
      (c.tail = .tail → ∀ (cfg : SemCfg) (call : CallTarget → M Ret) (f : FnId) (caller : Func)
          (lb : Label) (k : Val → LLVM2Lean.IR.BMl Ret) (o : Orc) (s₀ : St),
        caller.paramAttrs.all (·.byval.isNone) = true →
        ∃ kL : Ret → St → FVM.T LLVM2Lean.IR.Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
          (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k (.call c))).run o s₀ =
            Equiv.Sim.Call.thenK ((call ⟨.fn g, ws, c.args.map (·.ty), {}⟩).run o
              (s₀.setMem (s₀.hideMem true))) kL ∧
          ∀ (v : dvalue) (w : Val) (s₂ : St), ValRel ι dt v w →
            kL (.ret w) s₂ = (blockStep (k w)).run o (s₂.setMem (s₂.hideMem false))) := by
  have hI' := hI
  cases hI' with
  | call hC =>
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hnmi := Equiv.Corr.callee_not_memIntr2 hC hF hsh
  obtain ⟨s, hfe, hint, hcal, hty, hA, hobs, -, hcc, hfaR, hrs, hmdv, hmd, htail⟩ := hC
  obtain ⟨g, fn, hcg, hg, hnm⟩ : ∃ g fn, c.callee = .defined g ∧ m.funcs[g]? = some fn ∧
      string.ofString fn.name = s := by
    clear hA hrs hty hsh
    generalize c.callee = ce at hcal hnmi ⊢
    cases hcal with
    | defined hg hnm => exact ⟨_, _, rfl, hg, hnm⟩
    | external hd _ => simp [hnd] at hd
    | intrinsic _ => exact absurd rfl (hnmi _)
  obtain ⟨hva, hret, hpar⟩ := Equiv.Sim.Call.callTyRel_defined hty hcg
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = none := by
    rw [hcg] at hint; exact Equiv.Corr.callNameOk_defined hint
  subst hfe hobs
  simp only [callOkD2, Bool.and_eq_true] at hF
  obtain ⟨⟨⟨⟨-, -⟩, hFa⟩, hann⟩, hrt⟩ := hF
  have hpa0 : args.all (fun p => p.2.isEmpty) = true := by
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this
    exact this.2
  have hFt : args.all (fun p => tatomD2 p.1) = true := by
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this
    exact this.1
  rw [hcg] at hA hrs
  have hc : ∀ a ∈ c.args, Opd.check m Γ a.val a.ty = .ok () := fun a ha =>
    hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
  obtain ⟨dvs, ws, hvs, hl1, hl2, hp⟩ := args_sim2 (H := LLVM2Lean.IR.Mem) hE hA hFt hc
  obtain ⟨hpa, hat, hlen⟩ := Equiv.Sim.Call.ArgsRel.attrs hA hpa0
  have hra0 : ann_ret_attributes anns = [] := Equiv.Sim.Call.ann_ret_attributes_tail anns hann
  have hfa : ann_fun_attributes anns = [] := Equiv.Sim.Call.ann_fun_attributes_tail anns hann
  have hattrs : c.attrs = {} := by
    rw [hfa] at hfaR; exact Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  have hra : (ann_ret_attributes anns).isEmpty = true := by simp [hra0]
  rw [hra0] at hrs
  have hrattrs : c.retAttrs = {} := hrs.nil_eq.1
  have hmt : c.tail ≠ .musttail := htail ▸ Equiv.Sim.Call.tailTr_ne_musttail anns hann
  -- the result: `void`, or an F2 register type
  have hres : ∀ v w, ValRel ι dt v w → PlainV w := by
    intro v w hv
    by_cases hvoid : dt = .DTYPE_Base .DTYPE_Void
    · subst hvoid
      rcases Equiv.Sim.Call.ValRel.int_or_unit (by rfl) hv with ⟨n, x, rfl⟩ | rfl
      · exact plainV_of_checkAttrs _ (Equiv.Sim.Term.checkAttrs_empty_int _ _ _)
      · exact plainV_unit
    · have hd : tyD2 dt = true := by
        revert hrt; rcases id with _ | _ <;> rcases dt with ⟨⟩ | _ | _ <;> simp_all
      exact plainV_of_tyD2' hv hd
  have hfty : fn.ty = c.fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hcg, hg, FVM.FrontendKit.req] at hsh
    cases hne : (fn.ty == c.fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  obtain ⟨hfp, hfr⟩ := hM g fn hg
  have hplain : ∀ w ∈ ws, PlainV w := by
    intro w hw'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hw'
    have hja : j < args.length := by omega
    have hjc : j < c.args.length := by omega
    have hjd : j < dvs.length := by omega
    obtain ⟨-, -, hv⟩ := hp j _ _ _ _ (List.getElem?_eq_getElem hja) (List.getElem?_eq_getElem hjc)
      (List.getElem?_eq_getElem hjd) (List.getElem?_eq_getElem hj)
    have hi := List.all_eq_true.1 hFt _ (List.getElem_mem hja)
    simp only [tatomD2, Bool.and_eq_true] at hi
    exact plainV_of_tyD2' hv hi.1
  have hCF : CallF2 m ρ c g fn ws :=
    { callee := hcg, func := hg, fty := hfty, varargs := hva, argAttrs := hat, attrs := hattrs,
      retAttrs := hrattrs, md := hmd, cc := hcc, fnParams := hfp, fnRet := hfr, len := hl2,
      eval := fun j a w ha hw' => by
        have hja : j < c.args.length := (List.getElem?_eq_some_iff.1 ha).1
        have hjd : j < dvs.length := by omega
        have hjv : j < args.length := by omega
        exact (hp j _ a _ w (List.getElem?_eq_getElem hjv) ha (List.getElem?_eq_getElem hjd) hw').1,
      plain := hplain }
  refine ⟨s, g, fn, dvs, ws, Equiv.Sim.Call.callPost id dt anns md, rfl, rfl, hcg, hg, hnm, hret, hmt, hvs,
    hl1, hl2, hfty, hpar, hva, fun j p a dv w h1 h2 h3 h4 => (hp j p a dv w h1 h2 h3 h4).2.2 |> fun h =>
      ⟨(hp j p a dv w h1 h2 h3 h4).2.1, h⟩, ?_, ?_, ?_, ?_⟩
  · intro R O r va k st fv hl hfv
    subst hl
    exact VRun_call_to_event2 r id dt s args anns md va hint hpa hfa k st dvs fv hvs hfv
  · intro R O r k st v
    exact Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv k st v
  · intro htl cfg call f caller lb k o s₀
    obtain ⟨kL, h1, h2⟩ := blockStep_call2 (cfg := cfg) (call := call) (f := f) (caller := caller) (lb := lb) (k := k)
      hCF htl hmt o s₀
    exact ⟨kL, h1, fun v w s₂ hv => h2 w s₂ (hres v w hv)⟩
  · intro htl cfg call f caller lb k o s₀ hcb
    obtain ⟨kL, h1, h2⟩ := blockStep_call2_tail (cfg := cfg) (call := call) (f := f) (caller := caller) (lb := lb)
      (k := k) hCF htl hcb o s₀
    exact ⟨kL, h1, fun v w s₂ hv => h2 w s₂ (hres v w hv)⟩

end Call

end Equiv.Sim.InstrF2
