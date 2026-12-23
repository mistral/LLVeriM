import Equiv.Whole.PrefixLockLocalsTree
import Equiv.Whole.GlueF4
import Equiv.Whole.GlueExamples

/-!
# A returning run of `puts`/`putchar` keeps the locals stack's tail

`libBody_tail` is the helper for `libCallStep_io_locals`.

`PrefixLockLocalsTree.vrun_tail` covers `TauTo` runs of finite trees. A library call to `puts` or
`putchar` differs in two ways: its run crosses an `IO_stdout` event (an `OutTo` run, `GlueF4`), and
`puts` loops (`ITree.iter`), so its tree is not finite. This file:

* `OutToN`: `OutTo` with its number of nodes; `OutToN.bind_ret_inv` splits a returning run of a
  `bind` (`OutTo.bind_ret_inv` is the uncounted form).
* `KeepTailO e`/`NFMO`/`tail_interp_state_out`: `PrefixLockLocalsTree`'s `KeepTail`/`NFM`/
  `tail_interp_state` over `OutTo` runs; the external, memory and failure-like events keep the tail.
* `NFO t`/`vrun_tail_out`: a finite `CFGtop` tree whose events keep the tail on output runs.
* `TailO ctx t`: every returning output run of `VRun ctx t` keeps the tail. It holds of `NFO` trees,
  is closed under `bind` and `<$>`, and under `ITree.iter` (`TailO.iter`, by strong induction on the
  run's node count: each round's `Tau` makes the rest of the run shorter).
* **`libBody_tail`**: `puts_denotation`/`putchar_denotation`'s returning output runs keep the tail.
-/

namespace Equiv.Whole.PrefixLockLibBodyTail

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Semantics.Handlers.Intrinsics
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Sim.VInstr (VRun VRun_bind VRun_ret VRun_tau)
open Equiv.Whole.GlueF4 (OutTo)
open Equiv.Whole.PrefixLockLocalsTree (IH)
open Equiv.Whole.GlueExamples (ret_inj' tau_inj' ret_ne_tau tau_ne_ret ret_ne_vis tau_ne_vis)

set_option autoImplicit false

/-- An output run from `Ret a` stays at `Ret a` (`PrefixLockCallSideKV.OutTo_from_ret`, restated here so
that this file does not import `PrefixLockCallSideKV`, which imports `PrefixLockLocalsStep`). -/
private theorem OutTo_from_ret {X : Type} {a : X} {u : MCFGbot X} {w : Equiv.Out}
    (h : OutTo (Ret a) w u) : u = Ret a := by
  generalize ht : (Ret a : MCFGbot X) = t at h
  cases h with
  | refl => rfl
  | tau => exact absurd ht (ret_ne_tau _ _)
  | out => exact absurd ht (ret_ne_vis _ _ _)

/-! ## Output runs with a node count -/

/-- `OutTo` with its number of nodes. -/
inductive OutToN {X : Type} : Nat → MCFGbot X → Equiv.Out → MCFGbot X → Prop where
  | refl (t : MCFGbot X) : OutToN 0 t {} t
  | tau {n : Nat} {t u : MCFGbot X} {w : Equiv.Out} : OutToN n t w u → OutToN (n + 1) (Tau t) w u
  | out {n : Nat} {bs : List Vellvm.Semantics.VellvmIntegers.int8} {k : Unit → MCFGbot X}
      {w : Equiv.Out} {u : MCFGbot X} :
      OutToN n (k ()) w u → OutToN (n + 1) (Vis (.inl1 (IO_stdout bs)) k) ({ out := Equiv.V.bytes bs } ++ w) u

theorem OutToN.of_OutTo {X : Type} {t u : MCFGbot X} {w : Equiv.Out} (h : OutTo t w u) :
    ∃ n, OutToN n t w u := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | tau _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, .tau h⟩
  | out _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, .out h⟩

theorem OutToN.toOutTo {X : Type} {n : Nat} {t u : MCFGbot X} {w : Equiv.Out} (h : OutToN n t w u) :
    OutTo t w u := by
  induction h with
  | refl => exact .refl _
  | tau _ ih => exact .tau ih
  | out _ ih => exact .out ih

private theorem tree_cases {E : Type → Type} {A : Type} (t : itree E A) :
    (∃ a, t = Ret a) ∨ (∃ t', t = Tau t') ∨ (∃ (X : Type) (e : E X) (k : X → itree E A), t = Vis e k) := by
  rw [← go_observe t]
  cases observe t with
  | RetF a => exact .inl ⟨a, rfl⟩
  | TauF t' => exact .inr (.inl ⟨t', rfl⟩)
  | VisF e k => exact .inr (.inr ⟨_, e, k, rfl⟩)

/-- **A returning output run of a `bind`** runs the first tree to a `Ret`, then the continuation,
in no more nodes. -/
theorem OutToN.bind_ret_inv {A B : Type} {n : Nat} {t : MCFGbot A} {k : A → MCFGbot B}
    {w : Equiv.Out} {r : B} (h : OutToN n (ITree.bind t k) w (Ret r)) :
    ∃ a n1 n2 w1 w2, OutToN n1 t w1 (Ret a) ∧ OutToN n2 (k a) w2 (Ret r) ∧ n1 + n2 ≤ n := by
  generalize hb : ITree.bind t k = u at h
  generalize hr : (Ret r : MCFGbot B) = v at h
  induction h generalizing t with
  | refl u0 =>
    subst hr
    rcases tree_cases t with ⟨a, rfl⟩ | ⟨t', rfl⟩ | ⟨X, e, k', rfl⟩
    · rw [bind_ret_l] at hb; exact ⟨a, 0, 0, {}, {}, .refl _, hb ▸ .refl _, Nat.le_refl _⟩
    · rw [bind_tau] at hb; exact absurd hb (tau_ne_ret _ _)
    · rw [bind_vis] at hb; exact absurd hb.symm (ret_ne_vis _ _ _)
  | @tau n0 t0 u0 w0 h' ih =>
    rcases tree_cases t with ⟨a, rfl⟩ | ⟨t', rfl⟩ | ⟨X, e, k', rfl⟩
    · rw [bind_ret_l] at hb; subst hr
      exact ⟨a, 0, n0 + 1, {}, w0, .refl _, hb ▸ OutToN.tau h', by omega⟩
    · rw [bind_tau] at hb
      obtain ⟨a, n1, n2, w1, w2, h1, h2, hle⟩ := ih (tau_inj' hb) hr
      exact ⟨a, n1 + 1, n2, w1, w2, .tau h1, h2, by omega⟩
    · rw [bind_vis] at hb; exact absurd hb.symm (tau_ne_vis _ _ _)
  | @out n0 bs k0 w0 u0 h' ih =>
    rcases tree_cases t with ⟨a, rfl⟩ | ⟨t', rfl⟩ | ⟨X, e, k', rfl⟩
    · rw [bind_ret_l] at hb; subst hr
      exact ⟨a, 0, n0 + 1, {}, _, .refl _, hb ▸ OutToN.out h', by omega⟩
    · rw [bind_tau] at hb; exact absurd hb (tau_ne_vis _ _ _)
    · rw [bind_vis] at hb
      have h2 := congrArg observe hb
      simp only [observe_Vis] at h2
      cases h2
      obtain ⟨a, n1, n2, w1, w2, h1, h2, hle⟩ := ih rfl hr
      exact ⟨a, n1 + 1, n2, _, w2, .out h1, h2, by omega⟩

/-- A returning output run of a `bind`, uncounted. -/
theorem OutTo.bind_ret_inv {A B : Type} {t : MCFGbot A} {k : A → MCFGbot B} {w : Equiv.Out} {r : B}
    (h : OutTo (ITree.bind t k) w (Ret r)) :
    ∃ a w1 w2, OutTo t w1 (Ret a) ∧ OutTo (k a) w2 (Ret r) := by
  obtain ⟨n, hn⟩ := OutToN.of_OutTo h
  obtain ⟨a, _, _, w1, w2, h1, h2, -⟩ := OutToN.bind_ret_inv hn
  exact ⟨a, w1, w2, h1.toOutTo, h2.toOutTo⟩

theorem OutTo.tau_ret_inv {X : Type} {t : MCFGbot X} {w : Equiv.Out} {r : X}
    (h : OutTo (Tau t) w (Ret r)) : OutTo t w (Ret r) := by
  generalize ht : (Tau t : MCFGbot X) = t' at h
  cases h with
  | refl => exact absurd ht (tau_ne_ret _ _)
  | tau h => cases tau_inj' ht; exact h
  | out => exact absurd ht (tau_ne_vis _ _ _)

theorem OutToN.tau_ret_inv {X : Type} {n : Nat} {t : MCFGbot X} {w : Equiv.Out} {r : X}
    (h : OutToN n (Tau t) w (Ret r)) : ∃ m, n = m + 1 ∧ OutToN m t w (Ret r) := by
  generalize ht : (Tau t : MCFGbot X) = t' at h
  cases h with
  | refl => exact absurd ht (tau_ne_ret _ _)
  | tau h => cases tau_inj' ht; exact ⟨_, rfl, h⟩
  | out => exact absurd ht (tau_ne_vis _ _ _)

theorem OutTo.ret_ret {X : Type} {a b : X} {w : Equiv.Out} (h : OutTo (Ret a : MCFGbot X) w (Ret b)) :
    a = b := (ret_inj' (OutTo_from_ret h)).symm

/-! ## Handlers on output runs -/

/-- The handler of `e` keeps the locals stack's tail on every output run that returns. -/
def KeepTailO {Y : Type} (e : MCFGEtop Y) : Prop :=
  ∀ (s s' : FusedS) (y : Y) (w : Equiv.Out), OutTo (interp_vellvm_h e s) w (Ret (s', y)) → s'.2.1.2 = s.2.1.2

/-- A finite `MCFGtop` tree whose events all keep the tail on output runs. -/
inductive NFMO {X : Type} : MCFGtop X → Prop where
  | ret (r : X) : NFMO (Ret r)
  | tau {t : MCFGtop X} : NFMO t → NFMO (Tau t)
  | vis {Y : Type} (e : MCFGEtop Y) (k : Y → MCFGtop X) : KeepTailO e → (∀ y, NFMO (k y)) → NFMO (Vis e k)

theorem NFMO.bind {X Y : Type} {t : MCFGtop X} {k : X → MCFGtop Y}
    (ht : NFMO t) (hk : ∀ x, NFMO (k x)) : NFMO (ITree.bind t k) := by
  induction ht with
  | ret r => rw [bind_ret_l]; exact hk r
  | tau _ ih => rw [bind_tau]; exact .tau ih
  | vis e k' he _ ih => rw [bind_vis]; exact .vis _ _ he ih

theorem NFMO.trig {Y : Type} (e : MCFGEtop Y) (he : KeepTailO e) : NFMO (Vis e (fun y => Ret y) : MCFGtop Y) :=
  .vis e _ he fun y => .ret y

theorem tail_interp_state_out {X : Type} {u : MCFGtop X} (h : NFMO u) :
    ∀ (s s1 : FusedS) (v : X) (w : Equiv.Out),
      OutTo (interp_state interp_vellvm_h u s) w (Ret (s1, v)) → s1.2.1.2 = s.2.1.2 := by
  induction h with
  | ret r =>
    intro s s1 v w hr; rw [interp_state_ret] at hr; cases OutTo.ret_ret hr; rfl
  | tau _ ih =>
    intro s s1 v w hr; rw [interp_state_tau] at hr; exact ih s s1 v w (OutTo.tau_ret_inv hr)
  | vis e k he _ ih =>
    intro s s1 v w hr
    rw [interp_state_vis] at hr
    obtain ⟨⟨s2, y⟩, w1, w2, h1, h2⟩ := OutTo.bind_ret_inv hr
    rw [ih y s2 s1 v w2 (OutTo.tau_ret_inv h2)]
    exact he s s2 y w1 h1

section Handlers
set_option linter.unusedSimpArgs false

theorem keepO_bind_pure {X Y : Type} {t : MCFGbot X} {f : X → FusedS × Y} {s' : FusedS} {y : Y}
    {w : Equiv.Out} (h : OutTo (ITree.bind t (fun x => Ret (f x))) w (Ret (s', y))) : ∃ x, f x = (s', y) := by
  obtain ⟨x, _, _, _, h2⟩ := OutTo.bind_ret_inv h
  exact ⟨x, OutTo.ret_ret h2⟩

theorem keepTailO_ext {Y : Type} (e : ExternalCallE Y) : KeepTailO (.inl1 e : MCFGEtop Y) := by
  intro s s' y w hr
  simp only [interp_vellvm_h, case_, fused_trigger, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keepO_bind_pure hr; cases hx; rfl

theorem keepTailO_mem {Y : Type} (e : MemoryE Y) :
    KeepTailO (.inr1 (.inr1 (.inr1 (.inr1 (.inl1 e)))) : MCFGEtop Y) := by
  intro s s' y w hr
  obtain ⟨m, rest⟩ := s
  simp only [interp_vellvm_h, case_, fused_memory, on_mem, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keepO_bind_pure hr; cases hx; rfl

/-- Draw, OOM, LLVM exceptions, UB, debug and failure events keep the whole state. -/
theorem keepTailO_rest {Y : Type} (e : (DrawE +' OOME +' LLVMExcE +' UBE +' DebugE +' FailureE) Y) :
    KeepTailO (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 e)))) : MCFGEtop Y) := by
  intro s s' y w hr
  rcases e with e | e | e | e | e | e <;>
  simp only [interp_vellvm_h, case_, fused_draw, fused_trigger, ITree.bind_eq, ITree.pure_eq] at hr <;>
  (obtain ⟨x, hx⟩ := keepO_bind_pure hr; cases hx; rfl)

end Handlers

/-! ## Finite trees on output runs -/

/-- A finite `CFGtop` tree without call events, whose events keep the tail on output runs after
the intrinsics layer. -/
inductive NFO {X : Type} : CFGtop X → Prop where
  | ret (r : X) : NFO (Ret r)
  | tau {t : CFGtop X} : NFO t → NFO (Tau t)
  | vis {Y : Type} (e : MCFGEtop Y) (k : Y → CFGtop X) : NFMO (IH e) → (∀ y, NFO (k y)) → NFO (Vis (.inr1 e) k)

theorem NFO.bind {X Y : Type} {t : CFGtop X} {k : X → CFGtop Y}
    (ht : NFO t) (hk : ∀ x, NFO (k x)) : NFO (ITree.bind t k) := by
  induction ht with
  | ret r => rw [bind_ret_l]; exact hk r
  | tau _ ih => rw [bind_tau]; exact .tau ih
  | vis e k' he _ ih => rw [bind_vis]; exact .vis _ _ he ih

theorem nfmo_intr_mrec (ctx : CallE ~> CFGtop) {X : Type} {t : CFGtop X} (h : NFO t) :
    NFMO (interp_intrinsics (interp_mrec ctx t)) := by
  induction h with
  | ret r => simp only [interp_intrinsics, interp_mrec_ret, interp_ret]; exact .ret r
  | tau _ ih => simp only [interp_intrinsics, interp_mrec_tau, interp_tau] at ih ⊢; exact .tau ih
  | vis e k he _ ih =>
    simp only [interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau] at ih ⊢
    exact NFMO.bind he fun y => .tau (.tau (ih y))

/-- **A returning output run of an `NFO` tree keeps the locals stack's tail.** -/
theorem vrun_tail_out (ctx : CallE ~> CFGtop) {X : Type} {t : CFGtop X} (h : NFO t) (s s1 : FusedS) (v : X)
    (w : Equiv.Out) (hr : OutTo (VRun ctx t s) w (Ret (s1, v))) : s1.2.1.2 = s.2.1.2 :=
  tail_interp_state_out (nfmo_intr_mrec ctx h) s s1 v w hr

theorem NFO.ext {X Y : Type} (e : ExternalCallE Y) (k : Y → CFGtop X) (hk : ∀ y, NFO (k y)) :
    NFO (Vis (.inr1 (.inl1 e)) k) := .vis _ k (NFMO.trig _ (keepTailO_ext e)) hk

theorem NFO.raise {X : Type} (m : string) : NFO (Vellvm.Semantics.LLVMEvents.raise m : CFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact .vis _ _ (NFMO.trig _ (keepTailO_rest _)) fun y => nomatch y

theorem NFO.raiseUB {X : Type} (m : string) : NFO (Vellvm.Semantics.LLVMEvents.raiseUB m : CFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact .vis _ _ (NFMO.trig _ (keepTailO_rest _)) fun y => nomatch y

theorem NFO.eou {X : Type} (r : Vellvm.Semantics.EOU.EOU X) :
    NFO (Vellvm.Semantics.LLVMEvents.EOU_to_itree r : CFGtop X) := by
  cases r <;>
    first
    | exact .ret _
    | (simp only [Vellvm.Semantics.LLVMEvents.EOU_to_itree, Vellvm.Semantics.LLVMEvents.raise,
        Vellvm.Semantics.LLVMEvents.raiseOOM, Vellvm.Semantics.LLVMEvents.raiseUB,
        Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
       exact .vis _ _ (NFMO.trig _ (keepTailO_rest _)) fun y => nomatch y)

theorem NFO.i8_str_index (p : ptr) (idx : Z) : NFO (Vellvm.Semantics.Libraries.i8_str_index p idx) := by
  unfold Vellvm.Semantics.Libraries.i8_str_index
  simp only [Vellvm.Semantics.LLVMEvents.load, ITree.trigger, ITree.bind_eq, bind_vis, bind_ret_l]
  refine NFO.bind (NFO.eou _) fun _ => NFO.bind (NFO.eou _) fun _ => ?_
  refine .vis _ _ (NFMO.trig _ (keepTailO_mem _)) fun d => ?_
  split
  · exact .ret _
  · exact NFO.raise _

/-! ## Returning output runs of `VRun` -/

/-- Every returning output run of `VRun ctx t` keeps the locals stack's tail. -/
def TailO (ctx : CallE ~> CFGtop) {X : Type} (t : CFGtop X) : Prop :=
  ∀ (s s1 : FusedS) (v : X) (w : Equiv.Out), OutTo (VRun ctx t s) w (Ret (s1, v)) → s1.2.1.2 = s.2.1.2

theorem TailO.of_NFO (ctx : CallE ~> CFGtop) {X : Type} {t : CFGtop X} (h : NFO t) : TailO ctx t :=
  vrun_tail_out ctx h

theorem TailO.bind {ctx : CallE ~> CFGtop} {X Y : Type} {t : CFGtop X} {k : X → CFGtop Y}
    (ht : TailO ctx t) (hk : ∀ x, TailO ctx (k x)) : TailO ctx (ITree.bind t k) := by
  intro s s1 v w h
  rw [VRun_bind] at h
  obtain ⟨⟨s2, x⟩, w1, w2, h1, h2⟩ := OutTo.bind_ret_inv h
  rw [hk x s2 s1 v w2 h2, ht s s2 x w1 h1]

theorem TailO.map {ctx : CallE ~> CFGtop} {X Y : Type} {t : CFGtop X} (f : X → Y)
    (ht : TailO ctx t) : TailO ctx (f <$> t) :=
  TailO.bind (k := fun x => Ret (f x)) ht fun _ => TailO.of_NFO ctx (.ret _)

/-- **An iteration keeps the tail** when every round does: strong induction on the run's node
count, since the `Tau` before each further round shortens the rest of the run. -/
theorem TailO.iter {ctx : CallE ~> CFGtop} {I R : Type} {body : I → CFGtop (I ⊕ R)}
    (hb : ∀ i, TailO ctx (body i)) (i : I) : TailO ctx (ITree.iter body i) := by
  intro s s1 v w h
  obtain ⟨n, hn⟩ := OutToN.of_OutTo h
  clear h
  induction n using Nat.strongRecOn generalizing i s w with
  | ind n ih =>
  rw [iter_step, VRun_bind] at hn
  obtain ⟨⟨s2, lr⟩, n1, n2, w1, w2, h1, h2, hle⟩ := OutToN.bind_ret_inv hn
  have e1 := hb i s s2 lr w1 h1.toOutTo
  cases lr with
  | inl i' =>
    simp only [iter_k_inl, VRun_tau] at h2
    obtain ⟨m, rfl, hm⟩ := OutToN.tau_ret_inv h2
    rw [ih m (by omega) i' s2 w2 hm, e1]
  | inr r =>
    simp only [iter_k_inr, VRun_ret] at h2
    cases OutTo.ret_ret h2.toOutTo
    exact e1

/-! ## `puts` and `putchar` -/

theorem tailO_puts (ctx : CallE ~> CFGtop) (cc : cconv) (dt : dtyp) (args : List (dtyp × dvalue)) :
    TailO ctx (Vellvm.Semantics.Libraries.puts_denotation cc dt args) := by
  unfold Vellvm.Semantics.Libraries.puts_denotation
  dsimp only
  split
  · refine TailO.map _ ?_
    split
    · simp only [ITree.bind_eq, ITree.pure_eq]
      refine TailO.bind (TailO.of_NFO ctx (NFO.i8_str_index _ _)) fun c => ?_
      refine TailO.bind (TailO.iter (fun i => ?_) _) fun bytes => ?_
      · refine TailO.of_NFO ctx ?_
        obtain ⟨⟨c, bytes⟩, off⟩ := i
        dsimp only
        split
        · exact .ret _
        · exact NFO.bind (NFO.i8_str_index _ _) fun _ => .ret _
      · refine TailO.of_NFO ctx ?_
        simp only [Vellvm.Semantics.LLVMEvents.io_stdout, ITree.trigger, bind_vis]
        exact NFO.ext _ _ fun _ => by rw [bind_ret_l]; exact .ret _
    · exact TailO.of_NFO ctx (NFO.raiseUB _)
  · exact TailO.of_NFO ctx (NFO.raise _)

theorem tailO_putchar (ctx : CallE ~> CFGtop) (cc : cconv) (dt : dtyp) (args : List (dtyp × dvalue)) :
    TailO ctx (Vellvm.Semantics.Libraries.putchar_denotation cc dt args) := by
  unfold Vellvm.Semantics.Libraries.putchar_denotation
  dsimp only
  split
  · refine TailO.map _ (TailO.of_NFO ctx ?_)
    split
    · split
      · simp only [Vellvm.Semantics.LLVMEvents.io_stdout, ITree.trigger, ITree.bind_eq, ITree.pure_eq, bind_vis]
        exact NFO.ext _ _ fun _ => by rw [bind_ret_l]; exact .ret _
      · exact NFO.raiseUB _
    · exact NFO.raiseUB _
  · exact TailO.of_NFO ctx (NFO.raise _)

/-- **A returning run of `puts`/`putchar` keeps the locals stack's tail** (helper
for `libCallStep_io_locals`). The run may cross the call's
`IO_stdout` event, hence `OutTo`. -/
theorem libBody_tail (ctx : CallE ~> CFGtop) {ld : function_denotation}
    (hld : ld = Vellvm.Semantics.Libraries.puts_denotation ∨
      ld = Vellvm.Semantics.Libraries.putchar_denotation)
    (cc : cconv) (dt : dtyp) (args : List (dtyp × dvalue)) {s s' : FusedS} {w : Equiv.Out}
    {y : exc ⊕ dvalue}
    (h : Equiv.Whole.GlueF4.OutTo (VRun ctx (ld cc dt args) s) w (Ret (s', y))) :
    s'.2.1.2 = s.2.1.2 := by
  rcases hld with rfl | rfl
  · exact tailO_puts ctx cc dt args s s' y w h
  · exact tailO_putchar ctx cc dt args s s' y w h

end Equiv.Whole.PrefixLockLibBodyTail
