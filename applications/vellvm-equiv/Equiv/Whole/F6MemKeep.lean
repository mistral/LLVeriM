import Equiv.Whole.PrefixLockLocalsPhis
import Equiv.Whole.RelF4Walk

/-!
# Generic memory-keeping trees

The tool behind `opKeepsMem`,
`stepBytes_jump` and the memory-keeping arms of `stepBytes_instr` (`F6MemTypingStep.lean`).
It is the pattern of `PrefixLockLocalsTree` (`NF`/`NFM`/`vrun_tail`), with Vellvm's memory state
`s.1` in place of the locals stack's tail.

* `isKept e`: `e` is not an intrinsic and is not a memory event other than `Load` and `Conv`. Every
  global, local, stack, external, draw and failure event keeps `s.1` (their handlers act on the
  other components); a `Load` keeps it (`RelF4.load_keeps`); a `Conv` keeps it
  (`keepsSame_convert_impure`: `inttoptr`/`ptrtoint` only read the state).
* `NKM t`: a finite `MCFGtop` tree whose events keep `s.1` (`KeepMem`); `mem_interp_state` runs it.
* `NKE t` (`MCFGtop`) and `NKF t` (`CFGtop`, no call event): finite trees of `isKept` events.
  `NKF.withCall` lifts `NKE`.
* **`vrun_keepMem`**: a returning `VRun` of an `NKF` tree keeps `s.1`.
* `NKE.denote_exp`: every expression (all of F6's operations, including `inttoptr`, `ptrtoint` and
  `icmp` on pointers); `NKF.denote_terminator` (every terminator but `invoke`), `NKF.denote_phis`.
-/

namespace Equiv.Whole.F6MemKeep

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
open Equiv.Whole.PrefixLockLocalsTree (IH keep_bind_pure)
open Equiv.Whole.RelF4 (KeepsSame)

set_option autoImplicit false

/-! ## Memory computations that keep the state -/

section MemM

theorem KeepsSame.pure {X : Type} (x : X) : KeepsSame (pure x : memM X) := by
  intro s s' y h; cases h; rfl

theorem KeepsSame.ub {X : Type} (e) : KeepsSame (Vellvm.Semantics.Interfaces.Memory.memS.Mub e : memM X) := by
  intro s s' y h; cases h

theorem KeepsSame.err {X : Type} (e) : KeepsSame (Vellvm.Semantics.Interfaces.Memory.memS.Merr e : memM X) := by
  intro s s' y h; cases h

theorem KeepsSame.bind' {X Y : Type} {c : memM X} {k : X → memM Y} (hc : KeepsSame c)
    (hk : ∀ x, KeepsSame (k x)) : KeepsSame (c >>= k) := KeepsSame.bind hc hk

theorem KeepsSame.map {A B : Type} {f : A → memM B} (hf : ∀ a, KeepsSame (f a)) :
    ∀ l : List A, KeepsSame (Vellvm.Utils.ListUtil.map_monad f l)
  | [] => KeepsSame.pure _
  | a :: l => KeepsSame.bind (hf a) fun _ => KeepsSame.bind (KeepsSame.map hf l) fun _ => KeepsSame.pure _

theorem KeepsSame.fmap {X Y : Type} {c : memM X} {f : X → Y} (hc : KeepsSame c) : KeepsSame (f <$> c) :=
  KeepsSame.bind hc fun _ => KeepsSame.pure _

macro "keeps_same" : tactic => `(tactic| (
  repeat (first
    | exact KeepsSame.pure _ | exact KeepsSame.ub _ | exact KeepsSame.err _
    | exact Equiv.Whole.RelF4.KeepsSame.lift _
    | (refine KeepsSame.fmap ?_)
    | (refine KeepsSame.map (fun _ => ?_) _)
    | (refine KeepsSame.bind' ?_ fun _ => ?_)
    | (refine Equiv.Whole.RelF4.KeepsSame.bind ?_ fun _ => ?_)
    | split)))

theorem keepsSame_convert_impure_base (c t v t') : KeepsSame (convert_impure_base c t v t') := by
  unfold convert_impure_base assert_inttoptr_types_ok; keeps_same

theorem keepsSame_convert_impure (c t v t') : KeepsSame (convert_impure c t v t') := by
  unfold convert_impure
  repeat (first
    | exact KeepsSame.pure _ | exact KeepsSame.err _ | exact Equiv.Whole.RelF4.KeepsSame.lift _
    | exact keepsSame_convert_impure_base _ _ _ _
    | (refine KeepsSame.fmap ?_)
    | (refine KeepsSame.map (fun _ => ?_) _)
    | (refine KeepsSame.bind' ?_ fun _ => ?_)
    | split)

theorem keepsSame_load (t : dtyp) (a : dvalue) : KeepsSame (handle_memoryM (Load t a)) :=
  fun s s' v h => (Equiv.Whole.RelF4.load_keeps t a s s' v h).1

theorem keepsSame_conv (c t v t') : KeepsSame (handle_memoryM (Conv c t v t')) :=
  keepsSame_convert_impure c t v t'

end MemM

/-! ## Events that keep the memory state -/

/-- The handler of `e` keeps Vellvm's memory state `s.1` on every run that returns. -/
def KeepMem {Y : Type} (e : MCFGEtop Y) : Prop :=
  ∀ (s s' : FusedS) (y : Y), TauTo (interp_vellvm_h e s) (Ret (s', y)) → s'.1 = s.1

/-- A finite `MCFGtop` tree whose events all keep `s.1`. -/
inductive NKM {X : Type} : MCFGtop X → Prop where
  | ret (r : X) : NKM (Ret r)
  | tau {t : MCFGtop X} : NKM t → NKM (Tau t)
  | vis {Y : Type} (e : MCFGEtop Y) (k : Y → MCFGtop X) : KeepMem e → (∀ y, NKM (k y)) → NKM (Vis e k)

theorem NKM.bind {X Y : Type} {t : MCFGtop X} {k : X → MCFGtop Y}
    (ht : NKM t) (hk : ∀ x, NKM (k x)) : NKM (ITree.bind t k) := by
  induction ht with
  | ret r => rw [bind_ret_l]; exact hk r
  | tau _ ih => rw [bind_tau]; exact .tau ih
  | vis e k' he _ ih => rw [bind_vis]; exact .vis _ _ he ih

theorem NKM.trig {Y : Type} (e : MCFGEtop Y) (he : KeepMem e) : NKM (Vis e (fun y => Ret y) : MCFGtop Y) :=
  .vis e _ he fun y => .ret y

theorem mem_interp_state {X : Type} {u : MCFGtop X} (h : NKM u) :
    ∀ (s s1 : FusedS) (v : X), TauTo (interp_state interp_vellvm_h u s) (Ret (s1, v)) → s1.1 = s.1 := by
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

/-- An `EOU` computation as a tree returns only its `raise_ret` value. -/
theorem eou_tauTo_ret {X : Type} {r : Vellvm.Semantics.EOU.EOU X} {a : X}
    (h : TauTo (Vellvm.Semantics.LLVMEvents.EOU_to_itree r : MCFGbot X) (Ret a)) :
    r = .raise_ret a := by
  cases r with
  | raise_ret x => exact congrArg _ (TauTo.ret_ret h)
  | _ =>
    simp only [Vellvm.Semantics.LLVMEvents.EOU_to_itree, Vellvm.Semantics.LLVMEvents.raise,
      Vellvm.Semantics.LLVMEvents.raiseOOM, Vellvm.Semantics.LLVMEvents.raiseUB,
      Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h
    exact (TauTo.not_vis_ret h).elim

theorem keepMem_ext {Y : Type} (e : ExternalCallE Y) : KeepMem (.inl1 e : MCFGEtop Y) := by
  intro s s' y hr
  simp only [interp_vellvm_h, case_, fused_trigger, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keep_bind_pure hr; cases hx; rfl

theorem keepMem_glob {Y : Type} (e : GlobalE Y) : KeepMem (.inr1 (.inr1 (.inl1 e)) : MCFGEtop Y) := by
  intro s s' y hr
  obtain ⟨m, ls, g⟩ := s
  simp only [interp_vellvm_h, case_, fused_global, on_genv, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keep_bind_pure hr; cases hx; rfl

theorem keepMem_local {Y : Type} (e : LocalE Y) : KeepMem (.inr1 (.inr1 (.inr1 (.inl1 (.inl1 e)))) : MCFGEtop Y) := by
  intro s s' y hr
  obtain ⟨m, ls, g⟩ := s
  simp only [interp_vellvm_h, case_, fused_local, on_ls, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keep_bind_pure hr; cases hx; rfl

theorem keepMem_stack {Y : Type} (e : StackE Y) : KeepMem (.inr1 (.inr1 (.inr1 (.inl1 (.inr1 e)))) : MCFGEtop Y) := by
  intro s s' y hr
  obtain ⟨m, ls, g⟩ := s
  simp only [interp_vellvm_h, case_, fused_stack, on_ls, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keep_bind_pure hr; cases hx; rfl

theorem keepMem_rest {Y : Type} (e : (DrawE +' OOME +' LLVMExcE +' UBE +' DebugE +' FailureE) Y) :
    KeepMem (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 e)))) : MCFGEtop Y) := by
  intro s s' y hr
  rcases e with e | e | e | e | e | e <;>
  simp only [interp_vellvm_h, case_, fused_draw, fused_trigger, ITree.bind_eq, ITree.pure_eq] at hr <;>
  (obtain ⟨x, hx⟩ := keep_bind_pure hr; cases hx; rfl)

/-- A memory event whose handler keeps the state (`KeepsSame`) keeps `s.1`. -/
theorem keepMem_mem {Y : Type} (e : MemoryE Y) (he : KeepsSame (handle_memoryM e)) :
    KeepMem (.inr1 (.inr1 (.inr1 (.inr1 (.inl1 e)))) : MCFGEtop Y) := by
  intro s s' y hr
  obtain ⟨m, rest⟩ := s
  simp only [interp_vellvm_h, case_, fused_memory, on_mem, Vellvm.Semantics.Handlers.Memory.handle_memory,
    ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨⟨m', r⟩, h1, h2⟩ := Equiv.Whole.RunHypF3Reach.TauTo_bind_ret_inv hr
  cases TauTo.ret_ret h2
  rw [Equiv.Ops.memM_interp_eq_runMemE] at h1
  exact he m m' r (eou_tauTo_ret h1)

end Handlers

/-! ## Trees of memory-keeping events -/

/-- The events whose handler keeps the memory state: anything but an intrinsic or a memory event
other than `Load`/`Conv`. -/
def isKept {Y : Type} : MCFGEtop Y → Bool
  | .inr1 (.inl1 _) => false
  | .inr1 (.inr1 (.inr1 (.inr1 (.inl1 e)))) => match e with
    | .Load _ _ => true
    | .Conv _ _ _ _ => true
    | _ => false
  | _ => true

section CFG
set_option linter.unusedSimpArgs false
open Vellvm.Semantics.Handlers.Intrinsics

/-- Every `isKept` event is handled by the intrinsics layer into a tree that keeps `s.1`. -/
theorem nkm_IH {Y : Type} (e : MCFGEtop Y) (h : isKept e = true) : NKM (IH e) := by
  rcases e with e | e | e | (e | e) | e | e
  · exact NKM.trig _ (keepMem_ext e)
  · simp [isKept] at h
  · exact NKM.trig _ (keepMem_glob e)
  · exact NKM.trig _ (keepMem_local e)
  · exact NKM.trig _ (keepMem_stack e)
  · cases e with
    | Load t a => exact NKM.trig _ (keepMem_mem _ (keepsSame_load t a))
    | Conv c t v t' => exact NKM.trig _ (keepMem_mem _ (keepsSame_conv c t v t'))
    | _ => simp [isKept] at h
  · exact NKM.trig _ (keepMem_rest e)

/-- A finite `CFGtop` tree without call events, all of whose events are `isKept`. -/
inductive NKF {X : Type} : CFGtop X → Prop where
  | ret (r : X) : NKF (Ret r)
  | tau {t : CFGtop X} : NKF t → NKF (Tau t)
  | vis {Y : Type} (e : MCFGEtop Y) (k : Y → CFGtop X) : isKept e = true → (∀ y, NKF (k y)) → NKF (Vis (.inr1 e) k)

theorem NKF.bind {X Y : Type} {t : CFGtop X} {k : X → CFGtop Y}
    (ht : NKF t) (hk : ∀ x, NKF (k x)) : NKF (ITree.bind t k) := by
  induction ht with
  | ret r => rw [bind_ret_l]; exact hk r
  | tau _ ih => rw [bind_tau]; exact .tau ih
  | vis e k' he _ ih => rw [bind_vis]; exact .vis _ _ he ih

theorem NKF.ev {X Y : Type} (e : MCFGEtop Y) (he : isKept e = true) (k : Y → CFGtop X) (hk : ∀ y, NKF (k y)) :
    NKF (Vis (.inr1 e) k) := .vis e k he hk

theorem nkm_intr_mrec (ctx : CallE ~> CFGtop) {X : Type} {t : CFGtop X} (h : NKF t) :
    NKM (interp_intrinsics (interp_mrec ctx t)) := by
  induction h with
  | ret r => simp only [interp_intrinsics, interp_mrec_ret, interp_ret]; exact .ret r
  | tau _ ih => simp only [interp_intrinsics, interp_mrec_tau, interp_tau] at ih ⊢; exact .tau ih
  | vis e k he _ ih =>
    simp only [interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau] at ih ⊢
    exact NKM.bind (nkm_IH e he) fun y => .tau (.tau (ih y))

/-- **A run of an `NKF` tree that returns keeps Vellvm's memory state.** -/
theorem vrun_keepMem (ctx : CallE ~> CFGtop) {X : Type} {t : CFGtop X} (h : NKF t) (s s1 : FusedS) (v : X)
    (hr : TauTo (VRun ctx t s) (Ret (s1, v))) : s1.1 = s.1 :=
  mem_interp_state (nkm_intr_mrec ctx h) s s1 v hr

/-- A finite `MCFGtop` tree of `isKept` events. -/
inductive NKE {X : Type} : MCFGtop X → Prop where
  | ret (r : X) : NKE (Ret r)
  | tau {t : MCFGtop X} : NKE t → NKE (Tau t)
  | vis {Y : Type} (e : MCFGEtop Y) (k : Y → MCFGtop X) : isKept e = true → (∀ y, NKE (k y)) → NKE (Vis e k)

theorem NKE.bind {X Y : Type} {t : MCFGtop X} {k : X → MCFGtop Y}
    (ht : NKE t) (hk : ∀ x, NKE (k x)) : NKE (ITree.bind t k) := by
  induction ht with
  | ret r => rw [bind_ret_l]; exact hk r
  | tau _ ih => rw [bind_tau]; exact .tau ih
  | vis e k' he _ ih => rw [bind_vis]; exact .vis _ _ he ih

theorem NKF.withCall {X : Type} {t : MCFGtop X} (h : NKE t) : NKF (withCall t : CFGtop X) := by
  induction h with
  | ret r => simp only [Vellvm.Semantics.LLVMEvents.withCall, translate_ret]; exact .ret r
  | tau _ ih => simp only [Vellvm.Semantics.LLVMEvents.withCall, translate_tau] at ih ⊢; exact .tau ih
  | vis e k he _ ih =>
    simp only [Vellvm.Semantics.LLVMEvents.withCall, translate_vis] at ih ⊢; exact .ev e he _ ih

end CFG

/-! ## Expressions -/

theorem NKE.raise {X : Type} (m : string) : NKE (Vellvm.Semantics.LLVMEvents.raise m : MCFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact .vis _ _ rfl fun y => nomatch y

theorem NKE.eou {X : Type} (r : Vellvm.Semantics.EOU.EOU X) :
    NKE (Vellvm.Semantics.LLVMEvents.EOU_to_itree r : MCFGtop X) := by
  cases r <;>
    first
    | exact .ret _
    | (simp only [Vellvm.Semantics.LLVMEvents.EOU_to_itree, Vellvm.Semantics.LLVMEvents.raise, Vellvm.Semantics.LLVMEvents.raiseOOM, Vellvm.Semantics.LLVMEvents.raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast',
        ITree.trigger, bind_vis]
       exact .vis _ _ rfl fun y => nomatch y)

theorem NKE.map_monad {A B : Type} (f : A → MCFGtop B) :
    (l : List A) → (∀ a ∈ l, NKE (f a)) → NKE (Vellvm.Utils.ListUtil.map_monad f l)
  | [], _ => .ret _
  | a :: l, h => by
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact .bind (h a (List.mem_cons_self ..)) fun _ =>
      .bind (NKE.map_monad f l fun b hb => h b (List.mem_cons_of_mem _ hb)) fun _ => .ret _

theorem NKE.gread (i : raw_id) : NKE (gread i : MCFGtop dvalue) := .vis _ _ rfl fun y => .ret y

theorem NKE.lookup_id (i : ident) : NKE (lookup_id i) := by
  cases i <;> exact .vis _ _ rfl fun y => .ret y

theorem NKE.draw (dt : dtyp) : NKE (draw dt : MCFGtop dvalue) := .vis _ _ rfl fun y => .ret y

theorem NKE.convert (ct : Vellvm.Syntax.LLVMAst.conversion_type) (t1 : dtyp) (v : dvalue) (t2 : dtyp) :
    NKE (Vellvm.Semantics.Operations.Conversion.convert ct t1 v t2) := by
  cases ct <;> simp only [Vellvm.Semantics.Operations.Conversion.convert]
  · split
    · exact .ret _
    · split
      · exact NKE.eou _
      · exact NKE.raise _
  · exact NKE.eou _
  · exact .vis _ _ rfl fun y => .ret y

section Freeze

theorem NKE.fmap_pure {X Y : Type} (f : X → Y) (x : X) : NKE (f <$> (pure x : MCFGtop X)) := by
  first
  | exact .ret _
  | (simp only [Functor.map, ITree.pure_eq]; exact .ret _)
  | (simp; exact .ret _)
open Vellvm.Semantics.Operations.Freeze

theorem NKE.freeze_base (dt : dtyp) (v : dvalue_base) :
    NKE (Vellvm.Semantics.Operations.Freeze.freeze_base dt v : MCFGtop dvalue) := by
  unfold Vellvm.Semantics.Operations.Freeze.freeze_base
  split
  · exact NKE.draw _
  · split
    · exact .bind (NKE.draw _) fun _ => .ret _
    · exact NKE.fmap_pure _ _
  · exact NKE.fmap_pure _ _

mutual
theorem NKE.freeze_h : (dv : dvalue) → (dt : dtyp) → NKE (freeze.freeze_h (E := MCFGEtop) dv dt)
  | .DVALUE_Base v, dt => by rw [freeze.freeze_h]; exact NKE.freeze_base dt v
  | .DVALUE_Struct _ fields, dt => by
    cases dt <;> simp only [freeze.freeze_h] <;>
      first | exact NKE.raise _ | exact .bind (NKE.freeze_fields fields _ []) fun _ => .ret _
  | .DVALUE_Array _ elts, dt => by
    cases dt <;> simp only [freeze.freeze_h] <;>
      first | exact NKE.raise _ | exact .bind (NKE.freeze_elts _ elts []) fun _ => .ret _
theorem NKE.freeze_fields : (dvs : List dvalue) → (dts : List dtyp) → (acc : List dvalue) →
    NKE (freeze.freeze_fields (E := MCFGEtop) dvs dts acc)
  | [], [], acc => by rw [freeze.freeze_fields]; exact .ret _
  | v :: vs, t :: ts, acc => by
    rw [freeze.freeze_fields]
    exact .bind (NKE.freeze_h v t) fun _ => NKE.freeze_fields vs ts _
  | [], _ :: _, acc => by simp only [freeze.freeze_fields]; exact NKE.raise _
  | _ :: _, [], acc => by simp only [freeze.freeze_fields]; exact NKE.raise _
theorem NKE.freeze_elts : (t : dtyp) → (dvs : List dvalue) → (acc : List dvalue) →
    NKE (freeze.freeze_elts (E := MCFGEtop) t dvs acc)
  | t, [], acc => by rw [freeze.freeze_elts]; exact .ret _
  | t, v :: vs, acc => by
    rw [freeze.freeze_elts]
    exact .bind (NKE.freeze_h v t) fun _ => NKE.freeze_elts t vs _
end

theorem NKE.freeze (dt : dtyp) (dv : dvalue) :
    NKE (Vellvm.Semantics.Operations.Freeze.freeze dt dv : MCFGtop dvalue) := by
  rw [Vellvm.Semantics.Operations.Freeze.freeze]; exact NKE.freeze_h dv dt

end Freeze

section Exp

private theorem sizeOf_snd_lt_of_mem {α β : Type} [SizeOf α] [SizeOf β] {x : α × β}
    {l : List (α × β)} (h : x ∈ l) : sizeOf x.2 < sizeOf l := by
  have h1 := List.sizeOf_lt_of_mem h
  have h2 : sizeOf x.2 < sizeOf x := by cases x; simp_wf; omega
  omega

/-- **Every expression's denotation keeps the memory state** (its events are `isKept`: reads,
draws, failures, and `Conv` for `inttoptr`/`ptrtoint`). -/
theorem NKE.denote_exp (top : Option dtyp) (o : exp dtyp) : NKE (denote_exp top o) := by
  cases o with
  | EXP_Ident i => rw [Vellvm.Semantics.Denotation.denote_exp]; exact NKE.lookup_id i
  | EXP_BlockAddress f b => rw [Vellvm.Semantics.Denotation.denote_exp]; exact NKE.gread _
  | EXP_Integer x => cases top <;> rw [Vellvm.Semantics.Denotation.denote_exp] <;> first | exact NKE.raise _ | exact NKE.eou _
  | EXP_Float x => cases top <;> rw [Vellvm.Semantics.Denotation.denote_exp] <;> first | exact NKE.raise _ | exact NKE.eou _
  | EXP_Bool b => cases b <;> rw [Vellvm.Semantics.Denotation.denote_exp] <;> exact .ret _
  | EXP_Null => rw [Vellvm.Semantics.Denotation.denote_exp]; exact .ret _
  | EXP_Zero_initializer => cases top <;> rw [Vellvm.Semantics.Denotation.denote_exp] <;> first | exact NKE.raise _ | exact NKE.eou _
  | EXP_Cstring es =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.map_monad _ es fun te _ => NKE.denote_exp _ te.2) fun _ => .ret _
  | EXP_Undef => cases top <;> rw [Vellvm.Semantics.Denotation.denote_exp] <;> exact .ret _
  | EXP_Poison => cases top <;> rw [Vellvm.Semantics.Denotation.denote_exp] <;> exact .ret _
  | EXP_Struct es =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.map_monad _ es fun te _ => NKE.denote_exp _ te.2) fun _ => .ret _
  | EXP_Packed_struct es =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.eou _) fun _ =>
      .bind (NKE.map_monad _ es fun te _ => NKE.denote_exp _ te.2) fun _ => .ret _
  | EXP_Array es =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.map_monad _ es fun te _ => NKE.denote_exp _ te.2) fun _ => .ret _
  | EXP_Vector es =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.map_monad _ es fun te _ => NKE.denote_exp _ te.2) fun _ => .ret _
  | OP_IBinop iop dt op1 op2 =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.denote_exp _ op1) fun _ => .bind (NKE.denote_exp _ op2) fun _ => NKE.eou _
  | OP_ICmp ss cmp dt op1 op2 =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.denote_exp _ op1) fun _ => .bind (NKE.denote_exp _ op2) fun _ => NKE.eou _
  | OP_FBinop fop fm dt op1 op2 =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.denote_exp _ op1) fun _ => .bind (NKE.denote_exp _ op2) fun _ => NKE.eou _
  | OP_Fneg fm p =>
    obtain ⟨dt, op⟩ := p
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.denote_exp _ op) fun _ => NKE.eou _
  | OP_FCmp fcmp fm dt op1 op2 =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.denote_exp _ op1) fun _ => .bind (NKE.denote_exp _ op2) fun _ => NKE.eou _
  | OP_Conversion ct dt1 op dt2 =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.denote_exp _ op) fun _ => NKE.convert _ _ _ _
  | OP_GetElementPtr fl dt1 p idxs =>
    obtain ⟨dt2, pv⟩ := p
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.denote_exp _ pv) fun _ =>
      .bind (NKE.map_monad _ idxs fun te _ => NKE.denote_exp _ te.2) fun _ => NKE.eou _
  | OP_ExtractElement p1 p2 =>
    obtain ⟨d1, e1⟩ := p1; obtain ⟨d2, e2⟩ := p2
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.denote_exp _ e1) fun _ => .bind (NKE.denote_exp _ e2) fun _ => NKE.eou _
  | OP_InsertElement p1 p2 p3 =>
    obtain ⟨d1, e1⟩ := p1; obtain ⟨d2, e2⟩ := p2; obtain ⟨d3, e3⟩ := p3
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.denote_exp _ e1) fun _ =>
      .bind (.bind (NKE.denote_exp _ e2) fun _ => NKE.eou _) fun _ =>
        .bind (NKE.denote_exp _ e3) fun _ => NKE.eou _
  | OP_ShuffleVector p1 p2 p3 =>
    obtain ⟨d1, e1⟩ := p1; obtain ⟨d2, e2⟩ := p2; obtain ⟨d3, e3⟩ := p3
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.denote_exp _ e1) fun _ =>
      .bind (NKE.denote_exp _ e2) fun _ => .bind (NKE.denote_exp _ e3) fun _ => NKE.eou _
  | OP_ExtractValue p1 idxs =>
    obtain ⟨d1, e1⟩ := p1
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.denote_exp _ e1) fun _ => NKE.eou _
  | OP_InsertValue p1 p2 idxs =>
    obtain ⟨d1, e1⟩ := p1; obtain ⟨d2, e2⟩ := p2
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.denote_exp _ e1) fun _ => .bind (NKE.denote_exp _ e2) fun _ => NKE.eou _
  | OP_Select fm p1 p2 p3 =>
    obtain ⟨d1, e1⟩ := p1; obtain ⟨d2, e2⟩ := p2; obtain ⟨d3, e3⟩ := p3
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.denote_exp _ e1) fun _ =>
      .bind (NKE.denote_exp _ e2) fun _ => .bind (NKE.denote_exp _ e3) fun _ => NKE.eou _
  | EXP_Metadata md =>
    cases md with
    | METADATA_Const p =>
      obtain ⟨d1, e1⟩ := p
      rw [Vellvm.Semantics.Denotation.denote_exp]
      exact NKE.denote_exp _ e1
    | _ => rw [Vellvm.Semantics.Denotation.denote_exp] <;> exact .ret _
  | EXP_Asm => rw [Vellvm.Semantics.Denotation.denote_exp]; exact NKE.raise _
  | EXP_Splat p =>
    obtain ⟨d1, e1⟩ := p
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.eou _) fun szt => .bind (NKE.denote_exp _ e1) fun _ => .ret _
  | OP_Freeze p =>
    obtain ⟨d1, e1⟩ := p
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NKE.denote_exp _ e1) fun _ => NKE.freeze _ _
termination_by sizeOf o
decreasing_by
  all_goals
    simp_wf <;> first
      | omega
      | (have := sizeOf_snd_lt_of_mem ‹_ ∈ _›; omega)

end Exp

/-! ## Terminators and φs -/

section Term

theorem NKF.denote_exp' (top : Option dtyp) (o : exp dtyp) : NKF (denote_exp' top o) :=
  NKF.withCall (NKE.denote_exp top o)

theorem NKF.raise {X : Type} (m : string) : NKF (Vellvm.Semantics.LLVMEvents.raise m : CFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact NKF.ev _ rfl _ fun y => nomatch y

theorem NKF.raiseUB {X : Type} (m : string) : NKF (Vellvm.Semantics.LLVMEvents.raiseUB m : CFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact NKF.ev _ rfl _ fun y => nomatch y

theorem NKF.raiseLLVM {X : Type} (x : exc) : NKF (Vellvm.Semantics.LLVMEvents.raiseLLVM x : CFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raiseLLVM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact NKF.ev _ rfl _ fun y => nomatch y

theorem NKF.eou {X : Type} (r : Vellvm.Semantics.EOU.EOU X) :
    NKF (Vellvm.Semantics.LLVMEvents.EOU_to_itree r : CFGtop X) := by
  cases r <;>
    first
    | exact .ret _
    | (simp only [Vellvm.Semantics.LLVMEvents.EOU_to_itree, Vellvm.Semantics.LLVMEvents.raise, Vellvm.Semantics.LLVMEvents.raiseOOM, Vellvm.Semantics.LLVMEvents.raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast',
        ITree.trigger, bind_vis]
       exact NKF.ev _ rfl _ fun y => nomatch y)

theorem NKF.map_monad {A B : Type} (f : A → CFGtop B) :
    (l : List A) → (∀ a ∈ l, NKF (f a)) → NKF (Vellvm.Utils.ListUtil.map_monad f l)
  | [], _ => .ret _
  | a :: l, h => by
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact .bind (h a (List.mem_cons_self ..)) fun _ =>
      .bind (NKF.map_monad f l fun b hb => h b (List.mem_cons_of_mem _ hb)) fun _ => .ret _

/-- **Every non-`invoke` terminator denotes an `NKF` tree.** -/
theorem NKF.denote_terminator (t : (instr_id × terminator dtyp) × List (metadata dtyp))
    (ht : ∀ a b c d e f, t.1.2 ≠ TERM_Invoke a b c d e f) : NKF (denote_terminator t) := by
  obtain ⟨⟨iid, tm⟩, md⟩ := t
  cases tm with
  | TERM_Ret p =>
    obtain ⟨dt, op⟩ := p
    simp only [Vellvm.Semantics.Denotation.denote_terminator]
    exact .bind (NKF.denote_exp' _ _) fun _ => .ret _
  | TERM_Ret_void => simp only [Vellvm.Semantics.Denotation.denote_terminator]; exact .ret _
  | TERM_Br p b1 b2 =>
    obtain ⟨dt, op⟩ := p
    simp only [Vellvm.Semantics.Denotation.denote_terminator]
    refine .bind (NKF.denote_exp' _ _) fun v => ?_
    split
    · split <;> exact .ret _
    · exact NKF.raiseUB _
    · exact NKF.raise _
  | TERM_Br_1 b => simp only [Vellvm.Semantics.Denotation.denote_terminator]; exact .ret _
  | TERM_Switch p db ds =>
    obtain ⟨dt, e⟩ := p
    simp only [Vellvm.Semantics.Denotation.denote_terminator]
    refine .bind (NKF.denote_exp' _ _) fun v => ?_
    split
    · exact NKF.raiseUB _
    · exact .bind (NKF.eou _) fun _ => .ret _
  | TERM_Unreachable => simp only [Vellvm.Semantics.Denotation.denote_terminator]; exact NKF.raiseUB _
  | TERM_Invoke a b c d e f => exact absurd rfl (ht a b c d e f)
  | TERM_Resume p =>
    obtain ⟨dt, e⟩ := p
    simp only [Vellvm.Semantics.Denotation.denote_terminator]
    refine .bind (NKF.denote_exp' _ _) fun v => ?_
    exact NKF.raiseLLVM _
  | TERM_IndirectBr p brs fn =>
    obtain ⟨dt, e⟩ := p
    simp only [Vellvm.Semantics.Denotation.denote_terminator]
    refine .bind (NKF.denote_exp' _ _) fun v => ?_
    split
    · exact NKF.raiseUB _
    · split
      · exact NKF.raise _
      · refine .bind (NKF.map_monad _ brs fun b _ =>
          .bind (NKF.ev _ rfl _ fun y => .ret y) fun _ => .ret _) fun _ => ?_
        split
        · exact NKF.raise _
        · split
          · exact .ret _
          · exact NKF.raiseUB _

/-- One `φ`: its operand's expression, or a `raise` when the predecessor is not listed. -/
theorem NKF.denote_phi (bid : block_id) (p : (local_id × phi dtyp) × List (metadata dtyp)) :
    NKF (denote_phi bid p) := by
  obtain ⟨⟨id, ⟨_, dt, args⟩⟩, md⟩ := p
  simp only [Vellvm.Semantics.Denotation.denote_phi, ITree.bind_eq, ITree.pure_eq]
  cases Vellvm.Utils.Assoc.assoc bid args with
  | some op => exact .bind (NKF.denote_exp' _ _) fun _ => .ret _
  | none => exact NKF.raise _

/-- A block's `φ`s: the operands, then one `lwrite` per `φ`. -/
theorem NKF.denote_phis (bid : block_id) (phis : List ((local_id × phi dtyp) × List (metadata dtyp))) :
    NKF (denote_phis bid phis) := by
  simp only [Vellvm.Semantics.Denotation.denote_phis, ITree.bind_eq, ITree.pure_eq]
  exact .bind (NKF.map_monad _ _ fun p _ => NKF.denote_phi bid p) fun _ =>
    .bind (NKF.map_monad _ _ fun _ _ => NKF.ev _ rfl _ fun _ => .ret _) fun _ => .ret _

end Term

/-! ## Instructions that keep the memory -/

section Instr
set_option linter.unusedSimpArgs false

/-- The instructions whose denotation keeps the memory: `op`, `comment` and `load`. -/
def keptInstr (i : (instr_id × instr dtyp) × List (metadata dtyp)) : Bool :=
  match i.1.2 with
  | INSTR_Op _ | INSTR_Comment _ | INSTR_Load _ _ _ => true
  | _ => false

/-- Splitting tactic for `NKF` goals. -/
macro "nkf_tac" : tactic => `(tactic| repeat (first
    | assumption
    | exact NKF.ret _
    | exact NKF.eou _
    | exact NKF.raise _
    | exact NKF.raiseUB _
    | exact NKF.raiseLLVM _
    | exact NKF.denote_exp' _ _
    | exact NKF.ev _ rfl _ fun y => .ret _
    | (apply NKF.map_monad; intro _ _)
    | (intro _)
    | (apply NKF.bind)
    | split))

theorem NKF.assert_deref (b : Bool) (n : _) (v : dvalue) (m : string) :
    NKF (Vellvm.Semantics.Attributes.assert_dereferenceable (E := CFGEtop) b n v m) := by
  unfold Vellvm.Semantics.Attributes.assert_dereferenceable
  split
  · split
    · exact .ret _
    · simp only [load, ITree.bind_eq, ITree.pure_eq]
      exact .bind (NKF.ev _ rfl _ fun y => .ret y) fun _ => .ret _
  · exact NKF.raiseUB _
  · exact NKF.raise _

theorem NKF.loadDeref (md : List (metadata dtyp)) (v : dvalue) (m : string) :
    NKF (Vellvm.Semantics.Attributes.assert_load_dereferenceable (E := CFGEtop) md v m) := by
  unfold Vellvm.Semantics.Attributes.assert_load_dereferenceable
  split
  · exact NKF.assert_deref _ _ _ _
  · exact .ret _

/-- **`op`, `comment` and `load` keep the memory**: their denotations are `NKF` trees. -/
theorem NKF.instr (i : (instr_id × instr dtyp) × List (metadata dtyp)) (va : Option ptr)
    (hi : keptInstr i = true) : NKF (denote_instr i va) := by
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins <;> simp only [keptInstr, Bool.false_eq_true] at hi <;>
    cases id <;> simp only [denote_instr, Vellvm.Semantics.LLVMEvents.lwrite,
      Vellvm.Semantics.LLVMEvents.load, ITree.trigger, ITree.bind_eq, ITree.pure_eq]
  all_goals nkf_tac
  all_goals first
    | exact NKF.loadDeref _ _ _
    | skip
  all_goals nkf_tac

end Instr

end Equiv.Whole.F6MemKeep
