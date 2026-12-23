import Equiv.Whole.GlueF4
import Equiv.Whole.RunHypF3Reach

/-!
# `PrefixLockLocalsStep`, layer 4: trees whose runs keep the locals stack's tail

The tail `s.2.1.2` of Vellvm's locals stack changes only at a stack push or
pop (`handle_stack`'s `StackPush`/`StackPop`); every other event of `MCFGEtop`, including an
intrinsic after the intrinsics layer (`handle_intrinsics`: a pure result, `va_*` loads/stores, or
the memory handler), keeps it. A call event (`CallE`) runs a callee and is excluded.

* `KeepTail e`: every returning run of the handler `interp_vellvm_h e` keeps the tail.
* `NFM t`: a finite `MCFGtop` tree whose events have `KeepTail`; `tail_interp_state` runs it.
* `NFE t`: a finite `MCFGtop` tree without push/pop or global-write events (`isFrame e = false`).
* `NF t`: a finite `CFGtop` tree without call events, each event of which keeps the tail through
  the intrinsics layer. `NF.withCall` lifts `NFE`; `NF.ev` is the event rule.
* **`vrun_tail`**: a returning `VRun` of an `NF` tree keeps the tail.
-/

namespace Equiv.Whole.PrefixLockLocalsTree

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Sim.VInstr (TauTo VRun)
open Equiv.Whole.RunHypF3 (TauTo.ret_ret TauTo.tau_inv TauTo.not_vis_ret)

set_option autoImplicit false

/-- The handler of `e` keeps the locals stack's tail on every run that returns. -/
def KeepTail {Y : Type} (e : MCFGEtop Y) : Prop :=
  ∀ (s s' : FusedS) (y : Y), TauTo (interp_vellvm_h e s) (Ret (s', y)) → s'.2.1.2 = s.2.1.2

/-- A finite `MCFGtop` tree whose events all keep the tail. -/
inductive NFM {X : Type} : MCFGtop X → Prop where
  | ret (r : X) : NFM (Ret r)
  | tau {t : MCFGtop X} : NFM t → NFM (Tau t)
  | vis {Y : Type} (e : MCFGEtop Y) (k : Y → MCFGtop X) : KeepTail e → (∀ y, NFM (k y)) → NFM (Vis e k)

theorem NFM.bind {X Y : Type} {t : MCFGtop X} {k : X → MCFGtop Y}
    (ht : NFM t) (hk : ∀ x, NFM (k x)) : NFM (ITree.bind t k) := by
  induction ht with
  | ret r => rw [bind_ret_l]; exact hk r
  | tau _ ih => rw [bind_tau]; exact .tau ih
  | vis e k' he _ ih => rw [bind_vis]; exact .vis _ _ he ih

theorem tail_interp_state {X : Type} {u : MCFGtop X} (h : NFM u) :
    ∀ (s s1 : FusedS) (v : X), TauTo (interp_state interp_vellvm_h u s) (Ret (s1, v)) → s1.2.1.2 = s.2.1.2 := by
  induction h with
  | ret r =>
    intro s s1 v hr; rw [interp_state_ret] at hr; cases TauTo.ret_ret hr; rfl
  | tau _ ih =>
    intro s s1 v hr; rw [interp_state_tau] at hr; exact ih s s1 v (TauTo.tau_inv hr)
  | vis e k he _ ih =>
    intro s s1 v hr
    rw [interp_state_vis] at hr
    obtain ⟨⟨s2, y⟩, h1, h2⟩ := Equiv.Whole.RunHypF3Reach.TauTo_bind_ret_inv hr
    rw [ih y s2 s1 v (TauTo.tau_inv h2)]
    exact he s s2 y h1


section Handlers
open Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
set_option linter.unusedSimpArgs false

theorem keep_bind_pure {X Y : Type} {t : MCFGbot X} {f : X → FusedS × Y} {s' : FusedS} {y : Y}
    (h : TauTo (ITree.bind t (fun x => Ret (f x))) (Ret (s', y))) : ∃ x, f x = (s', y) := by
  obtain ⟨x, -, h2⟩ := Equiv.Whole.RunHypF3Reach.TauTo_bind_ret_inv h
  exact ⟨x, TauTo.ret_ret h2⟩

theorem keepTail_ext {Y : Type} (e : ExternalCallE Y) : KeepTail (.inl1 e : MCFGEtop Y) := by
  intro s s' y hr
  simp only [interp_vellvm_h, case_, fused_trigger, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keep_bind_pure hr; cases hx; rfl

theorem keepTail_intr {Y : Type} (e : IntrinsicE Y) : KeepTail (.inr1 (.inl1 e) : MCFGEtop Y) := by
  intro s s' y hr
  obtain ⟨m, rest⟩ := s
  simp only [interp_vellvm_h, case_, fused_intrinsic, on_mem, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keep_bind_pure hr; cases hx; rfl

theorem keepTail_glob {Y : Type} (e : GlobalE Y) : KeepTail (.inr1 (.inr1 (.inl1 e)) : MCFGEtop Y) := by
  intro s s' y hr
  obtain ⟨m, ls, g⟩ := s
  simp only [interp_vellvm_h, case_, fused_global, on_genv, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keep_bind_pure hr; cases hx; rfl

theorem keepTail_local {Y : Type} (e : LocalE Y) : KeepTail (.inr1 (.inr1 (.inr1 (.inl1 (.inl1 e)))) : MCFGEtop Y) := by
  intro s s' y hr
  obtain ⟨m, ⟨env, stk⟩, g⟩ := s
  simp only [interp_vellvm_h, case_, fused_local, on_ls, handle_local_stack, ITree.bind_eq, ITree.pure_eq,
    bind_bind, bind_ret_l] at hr
  obtain ⟨x, hx⟩ := keep_bind_pure hr; cases hx; rfl

theorem keepTail_raise (x : exc) :
    KeepTail (.inr1 (.inr1 (.inr1 (.inl1 (.inr1 (StackE.StackRaise x))))) : MCFGEtop Unit) := by
  intro s s' y hr
  obtain ⟨m, ⟨env, stk⟩, g⟩ := s
  simp only [interp_vellvm_h, case_, fused_stack, on_ls, handle_stack, ITree.bind_eq, ITree.pure_eq,
    bind_bind, bind_ret_l] at hr
  cases TauTo.ret_ret hr; rfl

theorem keepTail_getExc :
    KeepTail (.inr1 (.inr1 (.inr1 (.inl1 (.inr1 StackE.StackGetExc)))) : MCFGEtop (Option exc)) := by
  intro s s' y hr
  obtain ⟨m, ⟨env, stk⟩, g⟩ := s
  simp only [interp_vellvm_h, case_, fused_stack, on_ls, handle_stack, ITree.bind_eq, ITree.pure_eq,
    bind_bind, bind_ret_l] at hr
  cases TauTo.ret_ret hr; rfl

theorem keepTail_mem {Y : Type} (e : MemoryE Y) :
    KeepTail (.inr1 (.inr1 (.inr1 (.inr1 (.inl1 e)))) : MCFGEtop Y) := by
  intro s s' y hr
  obtain ⟨m, rest⟩ := s
  simp only [interp_vellvm_h, case_, fused_memory, on_mem, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keep_bind_pure hr; cases hx; rfl

/-- Draw, OOM, LLVM exceptions, UB, debug and failure events keep the whole state. -/
theorem keepTail_rest {Y : Type} (e : (DrawE +' OOME +' LLVMExcE +' UBE +' DebugE +' FailureE) Y) :
    KeepTail (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 e)))) : MCFGEtop Y) := by
  intro s s' y hr
  rcases e with e | e | e | e | e | e <;>
  simp only [interp_vellvm_h, case_, fused_draw, fused_trigger, ITree.bind_eq, ITree.pure_eq] at hr <;>
  (obtain ⟨x, hx⟩ := keep_bind_pure hr; cases hx; rfl)

end Handlers

/-- The events that push or pop a local frame, and global writes. `NF` trees do not need to
exclude global writes (they keep the tail), but no expression or instruction denotation has one,
and excluding them lets `PrefixLockLibCallIo` read `NFE` trees as keeping the global environment
too. -/
def isFrame {Y : Type} : MCFGEtop Y → Bool
  | .inr1 (.inr1 (.inr1 (.inl1 (.inr1 e)))) => match e with
    | .StackPush _ => true
    | .StackPop => true
    | _ => false
  | .inr1 (.inr1 (.inl1 g)) => match g with
    | .GlobalWrite _ _ => true
    | _ => false
  | _ => false

section CFG
set_option linter.unusedSimpArgs false
open Vellvm.Semantics.Handlers.Intrinsics

/-- The intrinsics layer's handler on `e`. -/
abbrev IH {Y : Type} (e : MCFGEtop Y) : MCFGtop Y :=
  interp_intrinsics_h (E := ExternalCallE)
    (F := GlobalE +' (LocalE +' StackE) +' MemoryE +' DrawE +' OOME +' LLVMExcE +' UBE +' DebugE +' FailureE) e

/-- A finite `CFGtop` tree without call, push/pop or global-write events (`isFrame e = false`);
its events keep the tail after the intrinsics layer (`nfm_IH`). -/
inductive NF {X : Type} : CFGtop X → Prop where
  | ret (r : X) : NF (Ret r)
  | tau {t : CFGtop X} : NF t → NF (Tau t)
  | vis {Y : Type} (e : MCFGEtop Y) (k : Y → CFGtop X) : isFrame e = false → (∀ y, NF (k y)) → NF (Vis (.inr1 e) k)

theorem NF.bind {X Y : Type} {t : CFGtop X} {k : X → CFGtop Y}
    (ht : NF t) (hk : ∀ x, NF (k x)) : NF (ITree.bind t k) := by
  induction ht with
  | ret r => rw [bind_ret_l]; exact hk r
  | tau _ ih => rw [bind_tau]; exact .tau ih
  | vis e k' he _ ih => rw [bind_vis]; exact .vis _ _ he ih

theorem NFM.trig {Y : Type} (e : MCFGEtop Y) (he : KeepTail e) : NFM (Vis e (fun y => Ret y) : MCFGtop Y) :=
  .vis e _ he fun y => .ret y

theorem NFM.eou {X : Type} (r : Vellvm.Semantics.EOU.EOU X) :
    NFM (Vellvm.Semantics.LLVMEvents.EOU_to_itree r : MCFGtop X) := by
  cases r <;>
    first
    | exact .ret _
    | (simp only [Vellvm.Semantics.LLVMEvents.EOU_to_itree, Vellvm.Semantics.LLVMEvents.raise, Vellvm.Semantics.LLVMEvents.raiseOOM, Vellvm.Semantics.LLVMEvents.raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast',
        ITree.trigger, bind_vis]
       exact .vis _ _ (keepTail_rest _) fun y => nomatch y)

theorem NFM.raise {X : Type} (m : string) : NFM (Vellvm.Semantics.LLVMEvents.raise m : MCFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact .vis _ _ (keepTail_rest _) fun y => nomatch y

theorem NFM.raiseUB {X : Type} (m : string) : NFM (Vellvm.Semantics.LLVMEvents.raiseUB m : MCFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact .vis _ _ (keepTail_rest _) fun y => nomatch y

theorem NFM.mem {X : Type} (e : MemoryE X) : NFM (ITree.trigger e : MCFGtop X) :=
  .vis _ _ (keepTail_mem e) fun y => .ret y

open Vellvm.Semantics.IntrinsicsDefinitions in
theorem nfm_intr {Y : Type} (e : IntrinsicE Y) : NFM (IH (.inr1 (.inl1 e))) := by
  cases e with
  | Intrinsic t f args va =>
    simp only [IH, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h, case_, handle_intrinsics]
    simp only [named_intrinsic_semantics]
    cases lookup_intrinsic f with
    | none => exact NFM.trig _ (keepTail_intr _)
    | some fam =>
      cases fam <;> simp only [intrinsic_semantics, pure_base_to_semantic, pure_to_semantic]
      all_goals first
        | exact NFM.trig _ (keepTail_intr _)
        | exact NFM.eou _
        | skip
      · simp only [llvm_va_start]
        split
        · split
          · exact NFM.raiseUB _
          · simp only [store, ITree.bind_eq, ITree.pure_eq]
            exact NFM.bind (NFM.mem _) fun _ => .ret _
        · exact NFM.raise _
      · exact .ret _
      · simp only [llvm_va_copy]
        split
        · simp only [store, load, ITree.bind_eq, ITree.pure_eq]
          exact NFM.bind (NFM.mem _) fun _ => NFM.bind (NFM.mem _) fun _ => .ret _
        · exact NFM.raise _

set_option linter.unusedSimpArgs false in
/-- Every event of `MCFGEtop` but a stack push or pop is handled by the intrinsics layer into a
tree whose events keep the tail. -/
theorem nfm_IH {Y : Type} (e : MCFGEtop Y) (h : isFrame e = false) : NFM (IH e) := by
  rcases e with e | e | e | (e | e) | e | e
  · exact NFM.trig _ (keepTail_ext e)
  · exact nfm_intr e
  · exact NFM.trig _ (keepTail_glob e)
  · exact NFM.trig _ (keepTail_local e)
  · cases e with
    | StackPush => simp [isFrame] at h
    | StackPop => simp [isFrame] at h
    | StackRaise x => exact NFM.trig _ (keepTail_raise x)
    | StackGetExc => exact NFM.trig _ keepTail_getExc
  · exact NFM.trig _ (keepTail_mem e)
  · exact NFM.trig _ (keepTail_rest e)

theorem nfm_intr_mrec (ctx : CallE ~> CFGtop) {X : Type} {t : CFGtop X} (h : NF t) :
    NFM (interp_intrinsics (interp_mrec ctx t)) := by
  induction h with
  | ret r => simp only [interp_intrinsics, interp_mrec_ret, interp_ret]; exact .ret r
  | tau _ ih => simp only [interp_intrinsics, interp_mrec_tau, interp_tau] at ih ⊢; exact .tau ih
  | vis e k he _ ih =>
    simp only [interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau] at ih ⊢
    exact NFM.bind (nfm_IH e he) fun y => .tau (.tau (ih y))

/-- **A run of an `NF` tree that returns keeps the locals stack's tail.** -/
theorem vrun_tail (ctx : CallE ~> CFGtop) {X : Type} {t : CFGtop X} (h : NF t) (s s1 : FusedS) (v : X)
    (hr : TauTo (VRun ctx t s) (Ret (s1, v))) : s1.2.1.2 = s.2.1.2 :=
  tail_interp_state (nfm_intr_mrec ctx h) s s1 v hr


theorem NF.ev {X Y : Type} (e : MCFGEtop Y) (he : isFrame e = false) (k : Y → CFGtop X) (hk : ∀ y, NF (k y)) :
    NF (Vis (.inr1 e) k) := .vis e k he hk

/-- A finite `MCFGtop` tree without stack push or pop events. -/
inductive NFE {X : Type} : MCFGtop X → Prop where
  | ret (r : X) : NFE (Ret r)
  | tau {t : MCFGtop X} : NFE t → NFE (Tau t)
  | vis {Y : Type} (e : MCFGEtop Y) (k : Y → MCFGtop X) : isFrame e = false → (∀ y, NFE (k y)) → NFE (Vis e k)

theorem NFE.bind {X Y : Type} {t : MCFGtop X} {k : X → MCFGtop Y}
    (ht : NFE t) (hk : ∀ x, NFE (k x)) : NFE (ITree.bind t k) := by
  induction ht with
  | ret r => rw [bind_ret_l]; exact hk r
  | tau _ ih => rw [bind_tau]; exact .tau ih
  | vis e k' he _ ih => rw [bind_vis]; exact .vis _ _ he ih

theorem NF.withCall {X : Type} {t : MCFGtop X} (h : NFE t) : NF (withCall t : CFGtop X) := by
  induction h with
  | ret r => simp only [Vellvm.Semantics.LLVMEvents.withCall, translate_ret]; exact .ret r
  | tau _ ih => simp only [Vellvm.Semantics.LLVMEvents.withCall, translate_tau] at ih ⊢; exact .tau ih
  | vis e k he _ ih =>
    simp only [Vellvm.Semantics.LLVMEvents.withCall, translate_vis] at ih ⊢; exact .ev e he _ ih

end CFG
end Equiv.Whole.PrefixLockLocalsTree
