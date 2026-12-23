import Equiv.Sim.CallF4
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Denotation Vellvm.Semantics.Attributes
open Vellvm.Utils.ListUtil (map_monad)
open Equiv.Sim.VInstr
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! # `nwalk_call_instr`, the structural leaf

`VNormRunner` needs, for an F4 `INSTR_Call`, that the
normal walk of `denote_instr i va` from any state is finite and visits at most one `Call` node
(`NWalkOneCall`). The walk follows `NStep`, which steps a `Tau` to its subtree and an event node
`Vis e k` to some `k x`, or is stuck.

This file proves that property **without reference to states or handlers**:

* `NFin n t`: every path of the tree `t` is finite and has at most `n` `Call` nodes
  (`Vis (.inl1 c) _`). The predicate is inductive, so a path cannot be infinite.
* `WalkLe S n p`: every walk of a step relation `S` from `p` is finite and visits at most `n`
  `Call` nodes. A stuck `Call` node counts too, because the ghost argument uses stuck call nodes.
* `walkLe_of_nfin`: `NFin n t` gives `WalkLe S n (t, s)` for every state `s` and every `S` that
  only moves to subtrees (`SubtreeStep S`). `NStep` is such a relation: each of its cases is a
  `Tau` case or a `Vis e k ↦ k x` case.
* `nfin_call_instr`: `NFin 1 (denote_instr ((id, INSTR_Call …), md) va)` for every call that
  `callOkD4` accepts. The proof follows `denote_instr`'s call case (Denotation.lean): F4 atom
  arguments with any attributes, no operand bundles, an intrinsic event or a read of `@f` and one
  `Call` event, `check_call_return`, then `raiseLLVM` or `lwrite`.
* `nwalk_call_instr`: both together.
-/

namespace Equiv.Whole.NWalkCall

/-! ## Finite trees -/

/-- Every path of `t` is finite. Events are arbitrary. -/
inductive FinT {E : Type → Type} {X : Type} : itree E X → Prop where
  | ret (r : X) : FinT (Ret r)
  | tau {t : itree E X} : FinT t → FinT (Tau t)
  | vis {Y : Type} (e : E Y) (k : Y → itree E X) : (∀ y, FinT (k y)) → FinT (Vis e k)

theorem FinT.bind {E : Type → Type} {X Y : Type} {t : itree E X} {k : X → itree E Y}
    (ht : FinT t) (hk : ∀ x, FinT (k x)) : FinT (ITree.bind t k) := by
  induction ht with
  | ret r => rw [bind_ret_l]; exact hk r
  | tau _ ih => rw [bind_tau]; exact .tau ih
  | vis e k' _ ih => rw [bind_vis]; exact .vis _ _ ih

theorem FinT.trigger {E F : Type → Type} [F -< E] {X : Type} (e : F X) :
    FinT (ITree.trigger e : itree E X) := .vis _ _ fun x => .ret x

theorem FinT.trigger_cast {E : Type → Type} {X : Type} (e : E Empty) :
    FinT (Vellvm.Utils.ITreeUtil.trigger_cast' e : itree E X) :=
  .bind (.trigger e) fun x => nomatch x

theorem FinT.EOU {E : Type → Type} [FailureE -< E] [OOME -< E] [UBE -< E] {X : Type} (r : EOU X) :
    FinT (EOU_to_itree r : itree E X) := by
  cases r <;> first | exact .trigger_cast _ | exact .ret _

/-- A tree with at most `n` call events on every path, all paths finite. -/
inductive NFin {X : Type} : Nat → CFGtop X → Prop where
  | ret (n : Nat) (r : X) : NFin n (Ret r)
  | tau {n : Nat} {t : CFGtop X} : NFin n t → NFin n (Tau t)
  | vis {n : Nat} {Y : Type} (e : CFGEtop Y) (k : Y → CFGtop X) :
      (∀ c : CallE Y, e ≠ .inl1 c) → (∀ y, NFin n (k y)) → NFin n (Vis e k)
  | call {n : Nat} {Y : Type} (c : CallE Y) (k : Y → CFGtop X) :
      (∀ y, NFin n (k y)) → NFin (n + 1) (Vis (.inl1 c) k)

theorem NFin.mono {X : Type} {n : Nat} {t : CFGtop X} (h : NFin n t) : ∀ {m : Nat}, n ≤ m → NFin m t := by
  induction h with
  | ret n r => intro m _; exact .ret m r
  | tau _ ih => intro m hm; exact .tau (ih hm)
  | vis e k he _ ih => intro m hm; exact .vis e k he fun y => ih y hm
  | call c k _ ih =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .call c k fun y => ih y (by omega)

theorem NFin.bind {X Y : Type} {n m p : Nat} {t : CFGtop X} {k : X → CFGtop Y}
    (ht : NFin n t) (hk : ∀ x, NFin m (k x)) (hp : n + m ≤ p) : NFin p (ITree.bind t k) := by
  induction ht generalizing p with
  | ret n r => rw [bind_ret_l]; exact (hk r).mono (by omega)
  | tau _ ih => rw [bind_tau]; exact .tau (ih hp)
  | vis e k' he _ ih => rw [bind_vis]; exact .vis _ _ he fun y => ih y hp
  | call c k' _ ih =>
    rw [bind_vis]
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    exact .call c _ fun y => ih y (by omega)

theorem NFin.bind0 {X Y : Type} {n : Nat} {t : CFGtop X} {k : X → CFGtop Y}
    (ht : NFin n t) (hk : ∀ x, NFin 0 (k x)) : NFin n (ITree.bind t k) := ht.bind hk (by omega)

/-- A `withCall` tree has no call event. -/
theorem NFin.withCall {X : Type} {t : MCFGtop X} (h : FinT t) : NFin 0 (withCall t : CFGtop X) := by
  induction h with
  | ret r => simp only [Vellvm.Semantics.LLVMEvents.withCall, translate_ret]; exact .ret 0 r
  | tau _ ih =>
    simp only [Vellvm.Semantics.LLVMEvents.withCall, translate_tau] at ih ⊢; exact .tau ih
  | vis e k _ ih =>
    simp only [Vellvm.Semantics.LLVMEvents.withCall, translate_vis] at ih ⊢
    exact .vis _ _ (fun c h => nomatch h) ih

theorem NFin.trigger_ne {Y : Type} (e : CFGEtop Y) (he : ∀ c : CallE Y, e ≠ .inl1 c) (n : Nat) :
    NFin n (Vis e (fun y => Ret y) : CFGtop Y) := .vis e _ he fun y => .ret n y

theorem NFin.EOU {X : Type} (r : EOU X) (n : Nat) : NFin n (EOU_to_itree r : CFGtop X) := by
  refine NFin.mono ?_ (Nat.zero_le n)
  cases r <;>
    first
    | exact .ret 0 _
    | (simp only [EOU_to_itree, raise, raiseOOM, raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast',
        ITree.trigger, bind_vis]
       exact .vis _ _ (fun c h => nomatch h) fun y => nomatch y)

/-! ## Walks of a step relation -/

section Walk
variable {X σ : Type}

/-- `t` is a call node. -/
def IsCall (t : CFGtop X) : Prop := ∃ (Y : Type) (c : CallE Y) (k : Y → CFGtop X), t = Vis (.inl1 c) k

/-- A step relation that moves only to subtrees: a `Tau` to its tree, an event node to one of its
continuations. `NStep` is one. -/
def SubtreeStep (S : CFGtop X × σ → Nat → CFGtop X × σ → Prop) : Prop :=
  ∀ p w q, S p w q → p.1 = Tau q.1 ∨ ∃ (Y : Type) (e : CFGEtop Y) (k : Y → CFGtop X) (y : Y),
    p.1 = Vis e k ∧ q.1 = k y

open Classical in
/-- Every walk of `S` from `p` is finite and visits at most `n` call nodes (the last node too). -/
inductive WalkLe (S : CFGtop X × σ → Nat → CFGtop X × σ → Prop) : Nat → CFGtop X × σ → Prop where
  | node {n : Nat} {p : CFGtop X × σ} :
      (IsCall p.1 → 1 ≤ n) →
      (∀ w q, S p w q → WalkLe S (if IsCall p.1 then n - 1 else n) q) →
      WalkLe S n p

theorem ret_ne_tau {r : X} {t : CFGtop X} : (Ret r : CFGtop X) ≠ Tau t := by
  intro h; have := congrArg observe h; simp only [observe_Ret, observe_Tau] at this; cases this

theorem ret_ne_vis {r : X} {Y : Type} {e : CFGEtop Y} {k : Y → CFGtop X} : (Ret r : CFGtop X) ≠ Vis e k := by
  intro h; have := congrArg observe h; simp only [observe_Ret, observe_Vis] at this; cases this

theorem tau_ne_vis {t : CFGtop X} {Y : Type} {e : CFGEtop Y} {k : Y → CFGtop X} : (Tau t : CFGtop X) ≠ Vis e k := by
  intro h; have := congrArg observe h; simp only [observe_Tau, observe_Vis] at this; cases this

theorem tau_inj {t t' : CFGtop X} (h : (Tau t : CFGtop X) = Tau t') : t = t' := by
  have := congrArg observe h; simp only [observe_Tau] at this; cases this; rfl

theorem vis_inj {Y Y' : Type} {e : CFGEtop Y} {e' : CFGEtop Y'} {k : Y → CFGtop X} {k' : Y' → CFGtop X}
    (h : (Vis e k : CFGtop X) = Vis e' k') : Y = Y' ∧ HEq e e' ∧ HEq k k' := by
  have := congrArg observe h; simp only [observe_Vis] at this; cases this; exact ⟨rfl, .rfl, .rfl⟩

theorem not_isCall_ret (r : X) : ¬ IsCall (Ret r : CFGtop X) := fun ⟨_, _, _, h⟩ => ret_ne_vis h
theorem not_isCall_tau (t : CFGtop X) : ¬ IsCall (Tau t : CFGtop X) := fun ⟨_, _, _, h⟩ => tau_ne_vis h

theorem not_isCall_vis {Y : Type} (e : CFGEtop Y) (k : Y → CFGtop X) (he : ∀ c : CallE Y, e ≠ .inl1 c) :
    ¬ IsCall (Vis e k) := by
  rintro ⟨Y', c, k', h⟩
  obtain ⟨rfl, he', -⟩ := vis_inj h
  cases he'; exact he c rfl

theorem isCall_call {Y : Type} (c : CallE Y) (k : Y → CFGtop X) : IsCall (Vis (.inl1 c) k) := ⟨Y, c, k, rfl⟩

/-- **The bridge**: a tree with `NFin n` has, from every state, only finite walks with at most `n`
call nodes, for every step relation that moves to subtrees. -/
theorem walkLe_of_nfin {S : CFGtop X × σ → Nat → CFGtop X × σ → Prop} (hS : SubtreeStep S)
    {n : Nat} {t : CFGtop X} (h : NFin n t) (s : σ) : WalkLe S n (t, s) := by
  induction h generalizing s with
  | ret n r =>
    refine .node (fun hc => absurd hc (not_isCall_ret r)) fun w q hq => ?_
    rcases hS _ w q hq with h | ⟨_, _, _, _, h, -⟩
    · exact absurd h ret_ne_tau
    · exact absurd h ret_ne_vis
  | @tau n t _ ih =>
    refine .node (fun hc => absurd hc (not_isCall_tau t)) fun w q hq => ?_
    simp only [eq_false (not_isCall_tau t), ite_false]
    rcases hS _ w q hq with h | ⟨_, _, _, _, h, -⟩
    · obtain ⟨q1, q2⟩ := q; cases tau_inj h; exact ih q2
    · exact absurd h tau_ne_vis
  | @vis n Y e k he _ ih =>
    refine .node (fun hc => absurd hc (not_isCall_vis e k he)) fun w q hq => ?_
    simp only [eq_false (not_isCall_vis e k he), ite_false]
    rcases hS _ w q hq with h | ⟨Y', e', k', y, h, hq1⟩
    · exact absurd h.symm tau_ne_vis
    · obtain ⟨rfl, -, hk⟩ := vis_inj h
      cases hk
      obtain ⟨q1, q2⟩ := q; simp only at hq1; subst hq1; exact ih y q2
  | @call n Y c k _ ih =>
    refine .node (fun _ => by omega) fun w q hq => ?_
    simp only [eq_true (isCall_call c k), ite_true, Nat.add_sub_cancel]
    rcases hS _ w q hq with h | ⟨Y', e', k', y, h, hq1⟩
    · exact absurd h.symm tau_ne_vis
    · obtain ⟨rfl, -, hk⟩ := vis_inj h
      cases hk
      obtain ⟨q1, q2⟩ := q; simp only at hq1; subst hq1; exact ih y q2

end Walk

/-! ## The call instruction's tree -/

section CallTree

theorem FinT.map_monad {E : Type → Type} {A B : Type} (f : A → itree E B) :
    (l : List A) → (∀ a ∈ l, FinT (f a)) → FinT (map_monad f l)
  | [], _ => .ret _
  | a :: l, h => by
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact .bind (h a (List.mem_cons_self ..)) fun _ =>
      .bind (FinT.map_monad f l fun b hb => h b (List.mem_cons_of_mem _ hb)) fun _ => .ret _

theorem FinT.raise {E : Type → Type} [FailureE -< E] {X : Type} (m : string) :
    FinT (raise m : itree E X) := .trigger_cast _

theorem FinT.lookup_id {i : ident} : FinT (Vellvm.Semantics.Denotation.lookup_id i) := by
  cases i <;> exact .trigger _

mutual
/-- An F4 atom's denotation is a finite tree. -/
theorem finT_atom (gl : List global_id) (t : Option dtyp) (e : exp dtyp) (h : Equiv.Corr.atomD4 gl e = true) :
    FinT (denote_exp t e) := by
  cases e
  case EXP_Struct fs => rw [denote_exp]; exact .bind (finT_atomL gl fs h) fun _ => .ret _
  case EXP_Array fs => rw [denote_exp]; exact .bind (finT_atomL gl fs h) fun _ => .ret _
  case EXP_Vector fs => rw [denote_exp]; exact .bind (finT_atomL gl fs h) fun _ => .ret _
  case EXP_Cstring fs => rw [denote_exp]; exact .bind (finT_atomL gl fs h) fun _ => .ret _
  case EXP_Ident i => cases i <;> (rw [denote_exp]; exact FinT.trigger _)
  case EXP_Bool b => cases b <;> (rw [denote_exp]; exact .ret _)
  all_goals first
    | (exfalso; revert h; simp [Equiv.Corr.atomD4, Equiv.Corr.atomD]; done)
    | (cases t <;> rw [denote_exp] <;> first | exact FinT.raise _ | exact FinT.EOU _ | exact .ret _)
termination_by sizeOf e
theorem finT_atomL (gl : List global_id) : (fs : List (dtyp × exp dtyp)) → Equiv.Corr.atomD4L gl fs = true →
    FinT (map_monad (fun te => denote_exp (some te.1) te.2) fs)
  | [], _ => .ret _
  | (t, e) :: r, h => by
    simp only [Equiv.Corr.atomD4L, Bool.and_eq_true] at h
    exact .bind (finT_atom gl (some t) e h.1.2) fun _ => .bind (finT_atomL gl r h.2) fun _ => .ret _
termination_by fs => sizeOf fs
end

/-- An event of `CFGEtop` outside `CallE` is not a call. -/
theorem NFin.vis_inr {X Y : Type} {n : Nat} (e : MCFGEtop Y) (k : Y → CFGtop X) (h : ∀ y, NFin n (k y)) :
    NFin n (Vis (.inr1 e : CFGEtop Y) k) := .vis _ _ (fun _ h => nomatch h) h

theorem NFin.map_monad0 {A B : Type} (f : A → CFGtop B) :
    (l : List A) → (∀ a ∈ l, NFin 0 (f a)) → NFin 0 (map_monad f l)
  | [], _ => .ret _ _
  | a :: l, h => by
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact .bind0 (h a (List.mem_cons_self ..)) (fun _ =>
      .bind0 (NFin.map_monad0 f l fun b hb => h b (List.mem_cons_of_mem _ hb)) (fun _ => .ret 0 _))

theorem NFin.raise {X : Type} (m : string) : NFin 0 (raise m : CFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact .vis_inr _ _ fun y => nomatch y

theorem NFin.raiseUB {X : Type} (m : string) : NFin 0 (raiseUB m : CFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact .vis_inr _ _ fun y => nomatch y

theorem NFin.raiseLLVM {X : Type} (x : exc) : NFin 0 (raiseLLVM x : CFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raiseLLVM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact .vis_inr _ _ fun y => nomatch y

/-- `apply_attrs` (call-site argument and return attributes) has no call event. -/
theorem nfin_apply_attrs (attrs : List param_attr) (msg : string) (t : dtyp) (v : dvalue) :
    NFin 0 (apply_attrs attrs msg t v : CFGtop dvalue) := by
  unfold apply_attrs
  refine .bind0 (NFin.EOU _ 0) (fun v => .bind0 ?_ (fun _ => .ret 0 _))
  unfold assert_attrs_dereferenceable
  split
  · unfold assert_dereferenceable
    repeat' split
    all_goals first
      | exact .ret 0 _
      | exact .raiseUB _
      | exact .raise _
      | (simp only [Vellvm.Semantics.LLVMEvents.load, ITree.trigger, ITree.bind_eq, bind_vis, bind_ret_l,
          ITree.pure_eq]
         exact .vis_inr _ _ fun _ => .ret 0 _)
  · exact .ret 0 _

/-- `check_call_return` has no call event. -/
theorem nfin_check_call_return (fa : List fn_attr) (ra : List param_attr)
    (rng : Option (List (int_syntax × int_syntax))) (loc : string) (dt : dtyp) (args : List dvalue)
    (res : exc ⊕ dvalue) :
    NFin 0 (check_call_return fa ra rng loc dt args res : CFGtop (exc ⊕ dvalue)) := by
  unfold check_call_return
  refine .bind0 (NFin.EOU _ 0) (fun _ => ?_)
  cases res
  · exact .ret 0 _
  · exact .bind0 (nfin_apply_attrs _ _ _ _) (fun _ => .ret 0 _)

/-- The call arguments of F4 (`tatomD4` atoms, any attributes) have no call event. -/
theorem nfin_call_args (gl : List global_id) (args : List ((dtyp × exp dtyp) × List param_attr))
    (h : ∀ a ∈ args, Equiv.Corr.tatomD4 gl a.1 = true) (msg : string) :
    NFin 0 (denote_call_args args msg) := by
  unfold denote_call_args
  refine NFin.map_monad0 _ args fun ⟨⟨t, op⟩, attrs⟩ ha => ?_
  have hop : Equiv.Corr.atomD4 gl op = true := by
    have := h _ ha; simp only [Equiv.Corr.tatomD4, Bool.and_eq_true] at this; exact this.2
  refine .bind0 (NFin.withCall (finT_atom gl _ op hop)) (fun v => .bind0 (nfin_apply_attrs _ _ _ _)
    (fun _ => .ret 0 _))

/-- **The call instruction of F4 has at most one call event, on every path, and all paths are
finite** (for a callee `@f` and no operand bundles, which `callOkD4` gives). -/
theorem nfin_call_instr_of (gl : List global_id) (id : instr_id) (dt : dtyp) (f : global_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hargs : ∀ a ∈ args, Equiv.Corr.tatomD4 gl a.1 = true) :
    NFin 1 (denote_instr ((id, INSTR_Call (dt, EXP_Ident (ID_Global f)) args anns []), md) va) := by
  simp only [denote_instr, Equiv.Sim.Call.operand_bundles_nil, ITree.bind_eq, bind_ret_l]
  refine NFin.bind (n := 0) (m := 1) (nfin_call_args gl args hargs _) (fun vs => ?_) (by omega)
  split
  · simp only [Vellvm.Semantics.LLVMEvents.intrinsic, ITree.trigger, bind_vis, bind_ret_l]
    refine (NFin.vis_inr _ _ fun r => ?_).mono (Nat.zero_le 1)
    refine .bind0 (nfin_check_call_return _ _ _ _ _ _ _) (fun res' => ?_)
    rcases res' with e | d
    · refine .bind0 (.raiseLLVM _) fun rv => ?_
      split
      · exact .ret 0 _
      · simp only [Vellvm.Semantics.LLVMEvents.lwrite, ITree.trigger]
        exact .vis_inr _ _ fun _ => .ret 0 _
    · refine .bind0 (.ret 0 _) fun rv => ?_
      split
      · exact .ret 0 _
      · simp only [Vellvm.Semantics.LLVMEvents.lwrite, ITree.trigger]
        exact .vis_inr _ _ fun _ => .ret 0 _
  · rw [Equiv.Sim.Call.denote_exp'_global, bind_vis]
    refine .vis_inr _ _ fun fv => ?_
    rw [bind_ret_l]
    show NFin 1 (ITree.bind (Vis _ Ret) _)
    rw [bind_vis]
    refine .call _ _ fun r => ?_
    rw [bind_ret_l]
    refine .bind0 (nfin_check_call_return _ _ _ _ _ _ _) (fun res' => ?_)
    rcases res' with e | d
    · refine .bind0 (.raiseLLVM _) fun rv => ?_
      split
      · exact .ret 0 _
      · simp only [Vellvm.Semantics.LLVMEvents.lwrite, ITree.trigger]
        exact .vis_inr _ _ fun _ => .ret 0 _
    · refine .bind0 (.ret 0 _) fun rv => ?_
      split
      · exact .ret 0 _
      · simp only [Vellvm.Semantics.LLVMEvents.lwrite, ITree.trigger]
        exact .vis_inr _ _ fun _ => .ret 0 _


/-- `nfin_call_instr_of` at every call that `instrOkD4` accepts. -/
theorem nfin_call_instr {fr : Bool} {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {id : instr_id} {dt : dtyp} {fe : exp dtyp} {args : List ((dtyp × exp dtyp) × List param_attr)}
    {anns : List (annotation dtyp)} {obs : List (operand_bundle dtyp)}
    (hok : Equiv.Corr.instrOkD4 fr names libs gl ha (id, INSTR_Call (dt, fe) args anns obs) = true)
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) :
    NFin 1 (denote_instr ((id, INSTR_Call (dt, fe) args anns obs), md) va) := by
  simp only [Equiv.Corr.instrOkD4] at hok
  unfold Equiv.Corr.callOkD4 at hok
  split at hok
  · rename_i dt' f args' anns' obs' heq
    cases heq
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, rfl⟩, hargs⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
    exact nfin_call_instr_of gl id dt f args anns md va fun a ha => (hargs a ha).1
  · cases hok

/-- **`nwalk_call_instr`**: for every step relation that moves to subtrees (as `NStep` does),
every walk from an F4 call instruction's tree is finite and meets at most one call node, from any
state. This is the `NWalkOneCall` leaf of `VNormRunner`. -/
theorem nwalk_call_instr {σ : Type} {S : CFGtop Unit × σ → Nat → CFGtop Unit × σ → Prop}
    (hS : SubtreeStep S) {fr : Bool} {names libs : List function_id} {gl : List global_id}
    {ha : Bool} {id : instr_id} {dt : dtyp} {fe : exp dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)}
    (hok : Equiv.Corr.instrOkD4 fr names libs gl ha (id, INSTR_Call (dt, fe) args anns obs) = true)
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (s : σ) :
    WalkLe S 1 (denote_instr ((id, INSTR_Call (dt, fe) args anns obs), md) va, s) :=
  walkLe_of_nfin hS (nfin_call_instr hok md va) s

end CallTree

end Equiv.Whole.NWalkCall
