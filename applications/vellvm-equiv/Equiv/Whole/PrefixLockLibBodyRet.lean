import Equiv.Whole.PrefixLockLibBodyTail
import Equiv.Whole.RelF3

/-!
# The result of a `puts`/`putchar` body carries no aid

Value-level companion of `PrefixLockLibBodyTail.libBody_tail`: on every returning output run
of `VRun ctx (ld cc dt args)` with `ld` one of `puts_denotation` / `putchar_denotation`, a
returned value (`.inr v`) is an `i8` constant, so `dvAids v = []`. It is one ingredient of
`libIoTop_stmt` (`UBFreeF4VecPadOnlyLib`): the value written by the call's `callPost` is
aid-free.

`RetO ctx P t` says that every returning output run of `VRun ctx t` returns a value satisfying
`P`. It is closed under `bind` (only the continuation matters; the first tree needs `RetO` of
any `Q` that the continuation uses, e.g. `True`), so the `iter` loop of `puts` needs no
induction. `raise`/`raiseUB` satisfy every `P`: their continuation domain is `Empty`.

`libBody_top` (same premises) is the top-frame companion of `libBody_tail`: the body keeps
`s.2.1.1`, the caller's top frame. It reuses `libBody_tail`'s pattern with the invariant
`s'.2 = s.2` (only the memory changes), so it is a near-copy of that file's `KeepO`/`TailO`
machinery (`KeepSO`/`StO`).
-/

namespace Equiv.Whole.PrefixLockLibBodyRet

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Semantics.Handlers.Intrinsics
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Sim.VInstr (VRun VRun_bind VRun_ret)
open Equiv.Whole.GlueF4 (OutTo)
open Equiv.Whole.PrefixLockLibBodyTail (OutTo.bind_ret_inv OutTo.ret_ret)

set_option autoImplicit false

/-- Every returning output run of `VRun ctx t` returns a value satisfying `P`. -/
def RetO (ctx : CallE ~> CFGtop) {X : Type} (P : X → Prop) (t : CFGtop X) : Prop :=
  ∀ (s s1 : FusedS) (v : X) (w : Equiv.Out), OutTo (VRun ctx t s) w (Ret (s1, v)) → P v

theorem RetO.true (ctx : CallE ~> CFGtop) {X : Type} (t : CFGtop X) : RetO ctx (fun _ => True) t :=
  fun _ _ _ _ _ => trivial

theorem RetO.ret (ctx : CallE ~> CFGtop) {X : Type} {P : X → Prop} {r : X} (hr : P r) :
    RetO ctx P (Ret r) := by
  intro s s1 v w h
  rw [VRun_ret] at h
  cases OutTo.ret_ret h
  exact hr

theorem RetO.bind {ctx : CallE ~> CFGtop} {X Y : Type} {Q : X → Prop} {P : Y → Prop}
    {t : CFGtop X} {k : X → CFGtop Y}
    (ht : RetO ctx Q t) (hk : ∀ x, Q x → RetO ctx P (k x)) : RetO ctx P (ITree.bind t k) := by
  intro s s1 v w h
  rw [VRun_bind] at h
  obtain ⟨⟨s2, x⟩, w1, w2, h1, h2⟩ := OutTo.bind_ret_inv h
  exact hk x (ht s s2 x w1 h1) s2 s1 v w2 h2

theorem RetO.map {ctx : CallE ~> CFGtop} {X Y : Type} {Q : X → Prop} {P : Y → Prop}
    {t : CFGtop X} (f : X → Y) (ht : RetO ctx Q t) (hf : ∀ x, Q x → P (f x)) :
    RetO ctx P (f <$> t) :=
  RetO.bind (k := fun x => Ret (f x)) ht fun x hx => RetO.ret ctx (hf x hx)

theorem RetO.raise (ctx : CallE ~> CFGtop) {X : Type} {P : X → Prop} (m : string) :
    RetO ctx P (Vellvm.Semantics.LLVMEvents.raise m : CFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raise, Vellvm.Utils.ITreeUtil.trigger_cast']
  exact RetO.bind (RetO.true ctx _) fun x _ => nomatch x

theorem RetO.raiseUB (ctx : CallE ~> CFGtop) {X : Type} {P : X → Prop} (m : string) :
    RetO ctx P (Vellvm.Semantics.LLVMEvents.raiseUB m : CFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast']
  exact RetO.bind (RetO.true ctx _) fun x _ => nomatch x

/-- The postcondition of a library body: a returned value carries no aid. -/
def NoAidR (y : exc ⊕ dvalue) : Prop := ∀ v, y = .inr v → Equiv.Whole.RelF3.dvAids v = []

theorem noAidR_inr {v : dvalue} (h : Equiv.Whole.RelF3.dvAids v = []) : NoAidR (.inr v) := by
  intro v' hv; cases hv; exact h

theorem retO_puts (ctx : CallE ~> CFGtop) (cc : cconv) (dt : dtyp) (args : List (dtyp × dvalue)) :
    RetO ctx NoAidR (Vellvm.Semantics.Libraries.puts_denotation cc dt args) := by
  unfold Vellvm.Semantics.Libraries.puts_denotation
  dsimp only
  split
  · refine RetO.map (Q := fun v => Equiv.Whole.RelF3.dvAids v = []) _ ?_ fun _ hx => noAidR_inr hx
    split
    · simp only [ITree.bind_eq, ITree.pure_eq]
      refine RetO.bind (RetO.true ctx _) fun _ _ => ?_
      refine RetO.bind (RetO.true ctx _) fun _ _ => ?_
      refine RetO.bind (RetO.true ctx _) fun _ _ => ?_
      exact RetO.ret ctx rfl
    · exact RetO.raiseUB ctx _
  · exact RetO.raise ctx _

theorem retO_putchar (ctx : CallE ~> CFGtop) (cc : cconv) (dt : dtyp) (args : List (dtyp × dvalue)) :
    RetO ctx NoAidR (Vellvm.Semantics.Libraries.putchar_denotation cc dt args) := by
  unfold Vellvm.Semantics.Libraries.putchar_denotation
  dsimp only
  split
  · refine RetO.map (Q := fun v => Equiv.Whole.RelF3.dvAids v = []) _ ?_ fun _ hx => noAidR_inr hx
    split
    · split
      · simp only [ITree.bind_eq, ITree.pure_eq]
        exact RetO.bind (RetO.true ctx _) fun _ _ => RetO.ret ctx rfl
      · exact RetO.raiseUB ctx _
    · exact RetO.raiseUB ctx _
  · exact RetO.raise ctx _

/-- **A returning run of `puts`/`putchar` returns an aid-free value** (an `i8` constant). Same
premises as `PrefixLockLibBodyTail.libBody_tail`, so one run gives both the kept tail and the
aid-free result. Ingredient of `libIoTop_stmt`. -/
theorem libBody_ret_noAid (ctx : CallE ~> CFGtop) {ld : function_denotation}
    (hld : ld = Vellvm.Semantics.Libraries.puts_denotation ∨
      ld = Vellvm.Semantics.Libraries.putchar_denotation)
    (cc : cconv) (dt : dtyp) (args : List (dtyp × dvalue)) {s s' : FusedS} {w : Equiv.Out}
    {y : exc ⊕ dvalue}
    (h : Equiv.Whole.GlueF4.OutTo (VRun ctx (ld cc dt args) s) w (Ret (s', y))) :
    ∀ v, y = .inr v → Equiv.Whole.RelF3.dvAids v = [] := by
  rcases hld with rfl | rfl
  · exact retO_puts ctx cc dt args s s' y w h
  · exact retO_putchar ctx cc dt args s s' y w h

/-! ## The top frame: `libBody_top`

The same pattern as `PrefixLockLibBodyTail`, with the invariant `s'.2 = s.2` (frames and globals
all kept) instead of the tail alone: the events of `puts`/`putchar` (external `IO_stdout`, memory
`load`, and failure-like events) touch only the memory component. -/

open Equiv.Whole.PrefixLockLibBodyTail (OutToN OutToN.of_OutTo OutToN.toOutTo OutToN.bind_ret_inv
  OutToN.tau_ret_inv OutTo.tau_ret_inv keepO_bind_pure)
open Equiv.Whole.PrefixLockLocalsTree (IH)
open Equiv.Sim.VInstr (VRun_tau)

/-- The handler of `e` keeps everything but the memory on every output run that returns. -/
def KeepSO {Y : Type} (e : MCFGEtop Y) : Prop :=
  ∀ (s s' : FusedS) (y : Y) (w : Equiv.Out), OutTo (interp_vellvm_h e s) w (Ret (s', y)) → s'.2 = s.2

/-- A finite `MCFGtop` tree whose events all satisfy `KeepSO`. -/
inductive NFMS {X : Type} : MCFGtop X → Prop where
  | ret (r : X) : NFMS (Ret r)
  | tau {t : MCFGtop X} : NFMS t → NFMS (Tau t)
  | vis {Y : Type} (e : MCFGEtop Y) (k : Y → MCFGtop X) : KeepSO e → (∀ y, NFMS (k y)) → NFMS (Vis e k)

theorem NFMS.bind {X Y : Type} {t : MCFGtop X} {k : X → MCFGtop Y}
    (ht : NFMS t) (hk : ∀ x, NFMS (k x)) : NFMS (ITree.bind t k) := by
  induction ht with
  | ret r => rw [bind_ret_l]; exact hk r
  | tau _ ih => rw [bind_tau]; exact .tau ih
  | vis e k' he _ ih => rw [bind_vis]; exact .vis _ _ he ih

theorem NFMS.trig {Y : Type} (e : MCFGEtop Y) (he : KeepSO e) : NFMS (Vis e (fun y => Ret y) : MCFGtop Y) :=
  .vis e _ he fun y => .ret y

theorem st_interp_state_out {X : Type} {u : MCFGtop X} (h : NFMS u) :
    ∀ (s s1 : FusedS) (v : X) (w : Equiv.Out),
      OutTo (interp_state interp_vellvm_h u s) w (Ret (s1, v)) → s1.2 = s.2 := by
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

theorem keepSO_ext {Y : Type} (e : ExternalCallE Y) : KeepSO (.inl1 e : MCFGEtop Y) := by
  intro s s' y w hr
  simp only [interp_vellvm_h, case_, fused_trigger, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keepO_bind_pure hr; cases hx; rfl

theorem keepSO_mem {Y : Type} (e : MemoryE Y) :
    KeepSO (.inr1 (.inr1 (.inr1 (.inr1 (.inl1 e)))) : MCFGEtop Y) := by
  intro s s' y w hr
  obtain ⟨m, rest⟩ := s
  simp only [interp_vellvm_h, case_, fused_memory, on_mem, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keepO_bind_pure hr; cases hx; rfl

theorem keepSO_rest {Y : Type} (e : (DrawE +' OOME +' LLVMExcE +' UBE +' DebugE +' FailureE) Y) :
    KeepSO (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 e)))) : MCFGEtop Y) := by
  intro s s' y w hr
  rcases e with e | e | e | e | e | e <;>
  simp only [interp_vellvm_h, case_, fused_draw, fused_trigger, ITree.bind_eq, ITree.pure_eq] at hr <;>
  (obtain ⟨x, hx⟩ := keepO_bind_pure hr; cases hx; rfl)

end Handlers

/-- A finite `CFGtop` tree without call events whose events keep all but the memory. -/
inductive NFS {X : Type} : CFGtop X → Prop where
  | ret (r : X) : NFS (Ret r)
  | tau {t : CFGtop X} : NFS t → NFS (Tau t)
  | vis {Y : Type} (e : MCFGEtop Y) (k : Y → CFGtop X) : NFMS (IH e) → (∀ y, NFS (k y)) → NFS (Vis (.inr1 e) k)

theorem NFS.bind {X Y : Type} {t : CFGtop X} {k : X → CFGtop Y}
    (ht : NFS t) (hk : ∀ x, NFS (k x)) : NFS (ITree.bind t k) := by
  induction ht with
  | ret r => rw [bind_ret_l]; exact hk r
  | tau _ ih => rw [bind_tau]; exact .tau ih
  | vis e k' he _ ih => rw [bind_vis]; exact .vis _ _ he ih

theorem nfms_intr_mrec (ctx : CallE ~> CFGtop) {X : Type} {t : CFGtop X} (h : NFS t) :
    NFMS (interp_intrinsics (interp_mrec ctx t)) := by
  induction h with
  | ret r => simp only [interp_intrinsics, interp_mrec_ret, interp_ret]; exact .ret r
  | tau _ ih => simp only [interp_intrinsics, interp_mrec_tau, interp_tau] at ih ⊢; exact .tau ih
  | vis e k he _ ih =>
    simp only [interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau] at ih ⊢
    exact NFMS.bind he fun y => .tau (.tau (ih y))

theorem NFS.ext {X Y : Type} (e : ExternalCallE Y) (k : Y → CFGtop X) (hk : ∀ y, NFS (k y)) :
    NFS (Vis (.inr1 (.inl1 e)) k) := .vis _ k (NFMS.trig _ (keepSO_ext e)) hk

theorem NFS.raise {X : Type} (m : string) : NFS (Vellvm.Semantics.LLVMEvents.raise m : CFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact .vis _ _ (NFMS.trig _ (keepSO_rest _)) fun y => nomatch y

theorem NFS.raiseUB {X : Type} (m : string) : NFS (Vellvm.Semantics.LLVMEvents.raiseUB m : CFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact .vis _ _ (NFMS.trig _ (keepSO_rest _)) fun y => nomatch y

theorem NFS.eou {X : Type} (r : Vellvm.Semantics.EOU.EOU X) :
    NFS (Vellvm.Semantics.LLVMEvents.EOU_to_itree r : CFGtop X) := by
  cases r <;>
    first
    | exact .ret _
    | (simp only [Vellvm.Semantics.LLVMEvents.EOU_to_itree, Vellvm.Semantics.LLVMEvents.raise,
        Vellvm.Semantics.LLVMEvents.raiseOOM, Vellvm.Semantics.LLVMEvents.raiseUB,
        Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
       exact .vis _ _ (NFMS.trig _ (keepSO_rest _)) fun y => nomatch y)

theorem NFS.i8_str_index (p : ptr) (idx : Z) : NFS (Vellvm.Semantics.Libraries.i8_str_index p idx) := by
  unfold Vellvm.Semantics.Libraries.i8_str_index
  simp only [Vellvm.Semantics.LLVMEvents.load, ITree.trigger, ITree.bind_eq, bind_vis, bind_ret_l]
  refine NFS.bind (NFS.eou _) fun _ => NFS.bind (NFS.eou _) fun _ => ?_
  refine .vis _ _ (NFMS.trig _ (keepSO_mem _)) fun d => ?_
  split
  · exact .ret _
  · exact NFS.raise _

/-- Every returning output run of `VRun ctx t` keeps all but the memory. -/
def StO (ctx : CallE ~> CFGtop) {X : Type} (t : CFGtop X) : Prop :=
  ∀ (s s1 : FusedS) (v : X) (w : Equiv.Out), OutTo (VRun ctx t s) w (Ret (s1, v)) → s1.2 = s.2

theorem StO.of_NFS (ctx : CallE ~> CFGtop) {X : Type} {t : CFGtop X} (h : NFS t) : StO ctx t :=
  st_interp_state_out (nfms_intr_mrec ctx h)

theorem StO.bind {ctx : CallE ~> CFGtop} {X Y : Type} {t : CFGtop X} {k : X → CFGtop Y}
    (ht : StO ctx t) (hk : ∀ x, StO ctx (k x)) : StO ctx (ITree.bind t k) := by
  intro s s1 v w h
  rw [VRun_bind] at h
  obtain ⟨⟨s2, x⟩, w1, w2, h1, h2⟩ := OutTo.bind_ret_inv h
  rw [hk x s2 s1 v w2 h2, ht s s2 x w1 h1]

theorem StO.map {ctx : CallE ~> CFGtop} {X Y : Type} {t : CFGtop X} (f : X → Y)
    (ht : StO ctx t) : StO ctx (f <$> t) :=
  StO.bind (k := fun x => Ret (f x)) ht fun _ => StO.of_NFS ctx (.ret _)

theorem StO.iter {ctx : CallE ~> CFGtop} {I R : Type} {body : I → CFGtop (I ⊕ R)}
    (hb : ∀ i, StO ctx (body i)) (i : I) : StO ctx (ITree.iter body i) := by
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

theorem stO_puts (ctx : CallE ~> CFGtop) (cc : cconv) (dt : dtyp) (args : List (dtyp × dvalue)) :
    StO ctx (Vellvm.Semantics.Libraries.puts_denotation cc dt args) := by
  unfold Vellvm.Semantics.Libraries.puts_denotation
  dsimp only
  split
  · refine StO.map _ ?_
    split
    · simp only [ITree.bind_eq, ITree.pure_eq]
      refine StO.bind (StO.of_NFS ctx (NFS.i8_str_index _ _)) fun c => ?_
      refine StO.bind (StO.iter (fun i => ?_) _) fun bytes => ?_
      · refine StO.of_NFS ctx ?_
        obtain ⟨⟨c, bytes⟩, off⟩ := i
        dsimp only
        split
        · exact .ret _
        · exact NFS.bind (NFS.i8_str_index _ _) fun _ => .ret _
      · refine StO.of_NFS ctx ?_
        simp only [Vellvm.Semantics.LLVMEvents.io_stdout, ITree.trigger, bind_vis]
        exact NFS.ext _ _ fun _ => by rw [bind_ret_l]; exact .ret _
    · exact StO.of_NFS ctx (NFS.raiseUB _)
  · exact StO.of_NFS ctx (NFS.raise _)

theorem stO_putchar (ctx : CallE ~> CFGtop) (cc : cconv) (dt : dtyp) (args : List (dtyp × dvalue)) :
    StO ctx (Vellvm.Semantics.Libraries.putchar_denotation cc dt args) := by
  unfold Vellvm.Semantics.Libraries.putchar_denotation
  dsimp only
  split
  · refine StO.map _ (StO.of_NFS ctx ?_)
    split
    · split
      · simp only [Vellvm.Semantics.LLVMEvents.io_stdout, ITree.trigger, ITree.bind_eq, ITree.pure_eq, bind_vis]
        exact NFS.ext _ _ fun _ => by rw [bind_ret_l]; exact .ret _
      · exact NFS.raiseUB _
    · exact NFS.raiseUB _
  · exact StO.of_NFS ctx (NFS.raise _)

/-- **A returning run of `puts`/`putchar` keeps the top frame** (`s.2.1.1`, whose `stack_vars`
are the caller's top locals): the top-frame companion of `libBody_tail`, same premises. Ingredient
of `libIoTop_stmt` (part A′). -/
theorem libBody_top (ctx : CallE ~> CFGtop) {ld : function_denotation}
    (hld : ld = Vellvm.Semantics.Libraries.puts_denotation ∨
      ld = Vellvm.Semantics.Libraries.putchar_denotation)
    (cc : cconv) (dt : dtyp) (args : List (dtyp × dvalue)) {s s' : FusedS} {w : Equiv.Out}
    {y : exc ⊕ dvalue}
    (h : Equiv.Whole.GlueF4.OutTo (VRun ctx (ld cc dt args) s) w (Ret (s', y))) :
    s'.2.1.1 = s.2.1.1 := by
  rcases hld with rfl | rfl
  · rw [stO_puts ctx cc dt args s s' y w h]
  · rw [stO_putchar ctx cc dt args s s' y w h]

end Equiv.Whole.PrefixLockLibBodyRet
