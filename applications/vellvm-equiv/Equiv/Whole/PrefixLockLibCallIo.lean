import Equiv.Whole.PrefixLockLibBodyTail

/-!
# Layer 4: `NF` trees keep the locals stack's tail and the globals on output runs

Helper for `PrefixLockLocalsStep.libCallStep_io_locals`.
`PrefixLockLocalsTree.vrun_tail` reads `NF` trees
over `TauTo` runs, and keeps the tail only. A `puts`/`putchar` call instruction runs its arguments,
operand bundles, callee read, result checks and result write (all `NF`) inside an `OutTo` run
(the call emits `IO_stdout`), and its callee is read from the global environment, so the steps
before the call must keep that environment too. `NF` trees have no global writes
(`PrefixLockLocalsTree.isFrame`), so:

* `KeepTG e`: every returning output run of the handler `interp_vellvm_h e` keeps the tail
  `s.2.1.2` and the global environment `s.2.2`; it holds of every event with `isFrame e = false`
  after the intrinsics layer (`nfmg_IH`).
* **`vrun_tailg`**: a returning output run of an `NF` tree keeps the tail and the globals.
-/

namespace Equiv.Whole.PrefixLockLibCallIo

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
open Equiv.Whole.PrefixLockLocalsTree (IH NF isFrame)
open Equiv.Whole.PrefixLockLibBodyTail (OutTo.bind_ret_inv OutTo.tau_ret_inv OutTo.ret_ret keepO_bind_pure)

set_option autoImplicit false

/-- The handler of `e` keeps the locals stack's tail and the global environment on every output
run that returns. -/
def KeepTG {Y : Type} (e : MCFGEtop Y) : Prop :=
  ∀ (s s' : FusedS) (y : Y) (w : Equiv.Out), OutTo (interp_vellvm_h e s) w (Ret (s', y)) →
    s'.2.1.2 = s.2.1.2 ∧ s'.2.2 = s.2.2

/-- A finite `MCFGtop` tree whose events all have `KeepTG`. -/
inductive NFMG {X : Type} : MCFGtop X → Prop where
  | ret (r : X) : NFMG (Ret r)
  | tau {t : MCFGtop X} : NFMG t → NFMG (Tau t)
  | vis {Y : Type} (e : MCFGEtop Y) (k : Y → MCFGtop X) : KeepTG e → (∀ y, NFMG (k y)) → NFMG (Vis e k)

theorem NFMG.bind {X Y : Type} {t : MCFGtop X} {k : X → MCFGtop Y}
    (ht : NFMG t) (hk : ∀ x, NFMG (k x)) : NFMG (ITree.bind t k) := by
  induction ht with
  | ret r => rw [bind_ret_l]; exact hk r
  | tau _ ih => rw [bind_tau]; exact .tau ih
  | vis e k' he _ ih => rw [bind_vis]; exact .vis _ _ he ih

theorem NFMG.trig {Y : Type} (e : MCFGEtop Y) (he : KeepTG e) : NFMG (Vis e (fun y => Ret y) : MCFGtop Y) :=
  .vis e _ he fun y => .ret y

theorem tg_interp_state {X : Type} {u : MCFGtop X} (h : NFMG u) :
    ∀ (s s1 : FusedS) (v : X) (w : Equiv.Out),
      OutTo (interp_state interp_vellvm_h u s) w (Ret (s1, v)) → s1.2.1.2 = s.2.1.2 ∧ s1.2.2 = s.2.2 := by
  induction h with
  | ret r =>
    intro s s1 v w hr; rw [interp_state_ret] at hr; cases OutTo.ret_ret hr; exact ⟨rfl, rfl⟩
  | tau _ ih =>
    intro s s1 v w hr; rw [interp_state_tau] at hr; exact ih s s1 v w (OutTo.tau_ret_inv hr)
  | vis e k he _ ih =>
    intro s s1 v w hr
    rw [interp_state_vis] at hr
    obtain ⟨⟨s2, y⟩, w1, w2, h1, h2⟩ := OutTo.bind_ret_inv hr
    obtain ⟨a1, a2⟩ := ih y s2 s1 v w2 (OutTo.tau_ret_inv h2)
    obtain ⟨b1, b2⟩ := he s s2 y w1 h1
    exact ⟨a1.trans b1, a2.trans b2⟩

/-- An event with no answer (`Empty`: a failure, UB or exception) is not a step of `OutTo`
(`PrefixLockCallPostLocals.not_outTo_exc`, generalised; that file imports `PrefixLockLocalsStep`). -/
theorem not_outTo_empty {X : Type} (e : MCFGEbot Empty) (k : Empty → MCFGbot X) {w : Equiv.Out} {a : X} :
    ¬ OutTo (Vis e k : MCFGbot X) w (Ret a) := by
  intro h
  generalize ht : (Vis e k : MCFGbot X) = t at h
  cases h with
  | refl => exact Equiv.Whole.GlueExamples.ret_ne_vis _ _ _ ht.symm
  | tau => exact Equiv.Whole.GlueExamples.vis_ne_tau _ _ _ ht
  | out =>
    have := congrArg ITree.observe ht
    simp at this
    exact (cast this.1.symm ()).elim

section Handlers
open Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
set_option linter.unusedSimpArgs false

theorem keepTG_ext {Y : Type} (e : ExternalCallE Y) : KeepTG (.inl1 e : MCFGEtop Y) := by
  intro s s' y w hr
  simp only [interp_vellvm_h, case_, fused_trigger, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keepO_bind_pure hr; cases hx; exact ⟨rfl, rfl⟩

theorem keepTG_intr {Y : Type} (e : IntrinsicE Y) : KeepTG (.inr1 (.inl1 e) : MCFGEtop Y) := by
  intro s s' y w hr
  obtain ⟨m, rest⟩ := s
  simp only [interp_vellvm_h, case_, fused_intrinsic, on_mem, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keepO_bind_pure hr; cases hx; exact ⟨rfl, rfl⟩

theorem keepTG_gread (i : raw_id) :
    KeepTG (.inr1 (.inr1 (.inl1 (GlobalRead i))) : MCFGEtop dvalue) := by
  intro s s' y w hr
  obtain ⟨m, ls, g⟩ := s
  simp only [interp_vellvm_h, case_, fused_global, on_genv, Vellvm.Semantics.Handlers.handle_global_debug,
    Vellvm.Semantics.Handlers.handle_global, Vellvm.Semantics.Handlers.update_globals_ref,
    ITree.bind_eq, ITree.pure_eq, ITree.stateT_bind_app, ITree.stateT_pure_app, bind_bind, bind_ret_l] at hr
  obtain ⟨⟨g', r⟩, w1, w2, h1, h2⟩ := OutTo.bind_ret_inv hr
  have h2' := OutTo.ret_ret h2
  cases h2'
  split at h1
  · cases OutTo.ret_ret h1; exact ⟨rfl, rfl⟩
  · simp only [Vellvm.Semantics.LLVMEvents.raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger,
      bind_vis] at h1
    exact (not_outTo_empty _ _ h1).elim

theorem keepTG_local {Y : Type} (e : LocalE Y) : KeepTG (.inr1 (.inr1 (.inr1 (.inl1 (.inl1 e)))) : MCFGEtop Y) := by
  intro s s' y w hr
  obtain ⟨m, ⟨env, stk⟩, g⟩ := s
  simp only [interp_vellvm_h, case_, fused_local, on_ls, handle_local_stack, ITree.bind_eq, ITree.pure_eq,
    bind_bind, bind_ret_l] at hr
  obtain ⟨x, hx⟩ := keepO_bind_pure hr; cases hx; exact ⟨rfl, rfl⟩

theorem keepTG_raise (x : exc) :
    KeepTG (.inr1 (.inr1 (.inr1 (.inl1 (.inr1 (StackE.StackRaise x))))) : MCFGEtop Unit) := by
  intro s s' y w hr
  obtain ⟨m, ⟨env, stk⟩, g⟩ := s
  simp only [interp_vellvm_h, case_, fused_stack, on_ls, handle_stack, ITree.bind_eq, ITree.pure_eq,
    bind_bind, bind_ret_l] at hr
  cases OutTo.ret_ret hr; exact ⟨rfl, rfl⟩

theorem keepTG_getExc :
    KeepTG (.inr1 (.inr1 (.inr1 (.inl1 (.inr1 StackE.StackGetExc)))) : MCFGEtop (Option exc)) := by
  intro s s' y w hr
  obtain ⟨m, ⟨env, stk⟩, g⟩ := s
  simp only [interp_vellvm_h, case_, fused_stack, on_ls, handle_stack, ITree.bind_eq, ITree.pure_eq,
    bind_bind, bind_ret_l] at hr
  cases OutTo.ret_ret hr; exact ⟨rfl, rfl⟩

theorem keepTG_mem {Y : Type} (e : MemoryE Y) :
    KeepTG (.inr1 (.inr1 (.inr1 (.inr1 (.inl1 e)))) : MCFGEtop Y) := by
  intro s s' y w hr
  obtain ⟨m, rest⟩ := s
  simp only [interp_vellvm_h, case_, fused_memory, on_mem, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keepO_bind_pure hr; cases hx; exact ⟨rfl, rfl⟩

theorem keepTG_rest {Y : Type} (e : (DrawE +' OOME +' LLVMExcE +' UBE +' DebugE +' FailureE) Y) :
    KeepTG (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 e)))) : MCFGEtop Y) := by
  intro s s' y w hr
  rcases e with e | e | e | e | e | e <;>
  simp only [interp_vellvm_h, case_, fused_draw, fused_trigger, ITree.bind_eq, ITree.pure_eq] at hr <;>
  (obtain ⟨x, hx⟩ := keepO_bind_pure hr; cases hx; exact ⟨rfl, rfl⟩)

end Handlers

section CFG
set_option linter.unusedSimpArgs false
open Vellvm.Semantics.Handlers.Intrinsics

theorem NFMG.eou {X : Type} (r : Vellvm.Semantics.EOU.EOU X) :
    NFMG (Vellvm.Semantics.LLVMEvents.EOU_to_itree r : MCFGtop X) := by
  cases r <;>
    first
    | exact .ret _
    | (simp only [Vellvm.Semantics.LLVMEvents.EOU_to_itree, Vellvm.Semantics.LLVMEvents.raise, Vellvm.Semantics.LLVMEvents.raiseOOM, Vellvm.Semantics.LLVMEvents.raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast',
        ITree.trigger, bind_vis]
       exact .vis _ _ (keepTG_rest _) fun y => nomatch y)

theorem NFMG.raise {X : Type} (m : string) : NFMG (Vellvm.Semantics.LLVMEvents.raise m : MCFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact .vis _ _ (keepTG_rest _) fun y => nomatch y

theorem NFMG.raiseUB {X : Type} (m : string) : NFMG (Vellvm.Semantics.LLVMEvents.raiseUB m : MCFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact .vis _ _ (keepTG_rest _) fun y => nomatch y

theorem NFMG.mem {X : Type} (e : MemoryE X) : NFMG (ITree.trigger e : MCFGtop X) :=
  .vis _ _ (keepTG_mem e) fun y => .ret y

open Vellvm.Semantics.IntrinsicsDefinitions in
theorem nfmg_intr {Y : Type} (e : IntrinsicE Y) : NFMG (IH (.inr1 (.inl1 e))) := by
  cases e with
  | Intrinsic t f args va =>
    simp only [IH, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h, case_, handle_intrinsics]
    simp only [named_intrinsic_semantics]
    cases lookup_intrinsic f with
    | none => exact NFMG.trig _ (keepTG_intr _)
    | some fam =>
      cases fam <;> simp only [intrinsic_semantics, pure_base_to_semantic, pure_to_semantic]
      all_goals first
        | exact NFMG.trig _ (keepTG_intr _)
        | exact NFMG.eou _
        | skip
      · simp only [llvm_va_start]
        split
        · split
          · exact NFMG.raiseUB _
          · simp only [store, ITree.bind_eq, ITree.pure_eq]
            exact NFMG.bind (NFMG.mem _) fun _ => .ret _
        · exact NFMG.raise _
      · exact .ret _
      · simp only [llvm_va_copy]
        split
        · simp only [store, load, ITree.bind_eq, ITree.pure_eq]
          exact NFMG.bind (NFMG.mem _) fun _ => NFMG.bind (NFMG.mem _) fun _ => .ret _
        · exact NFMG.raise _

/-- Every event of `MCFGEtop` but a stack push or pop or a global write is handled by the
intrinsics layer into a tree whose events keep the tail and the globals. -/
theorem nfmg_IH {Y : Type} (e : MCFGEtop Y) (h : isFrame e = false) : NFMG (IH e) := by
  rcases e with e | e | e | (e | e) | e | e
  · exact NFMG.trig _ (keepTG_ext e)
  · exact nfmg_intr e
  · cases e with
    | GlobalWrite => simp [isFrame] at h
    | GlobalRead i => exact NFMG.trig _ (keepTG_gread i)
  · exact NFMG.trig _ (keepTG_local e)
  · cases e with
    | StackPush => simp [isFrame] at h
    | StackPop => simp [isFrame] at h
    | StackRaise x => exact NFMG.trig _ (keepTG_raise x)
    | StackGetExc => exact NFMG.trig _ keepTG_getExc
  · exact NFMG.trig _ (keepTG_mem e)
  · exact NFMG.trig _ (keepTG_rest e)

theorem nfmg_intr_mrec (ctx : CallE ~> CFGtop) {X : Type} {t : CFGtop X} (h : NF t) :
    NFMG (interp_intrinsics (interp_mrec ctx t)) := by
  induction h with
  | ret r => simp only [interp_intrinsics, interp_mrec_ret, interp_ret]; exact .ret r
  | tau _ ih => simp only [interp_intrinsics, interp_mrec_tau, interp_tau] at ih ⊢; exact .tau ih
  | vis e k he _ ih =>
    simp only [interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau] at ih ⊢
    exact NFMG.bind (nfmg_IH e he) fun y => .tau (.tau (ih y))

/-- **A returning output run of an `NF` tree keeps the locals stack's tail and the globals.** -/
theorem vrun_tailg (ctx : CallE ~> CFGtop) {X : Type} {t : CFGtop X} (h : NF t) (s s1 : FusedS) (v : X)
    (w : Equiv.Out) (hr : OutTo (VRun ctx t s) w (Ret (s1, v))) : s1.2.1.2 = s.2.1.2 ∧ s1.2.2 = s.2.2 :=
  tg_interp_state (nfmg_intr_mrec ctx h) s s1 v w hr

end CFG

section Call
open Equiv.Whole.PrefixLockLibBodyTail (TailO TailO.bind TailO.of_NFO NFO tailO_puts tailO_putchar)

/-- `NF` trees keep the tail on output runs (`vrun_tailg`'s first half). -/
theorem TailO.of_NF (ctx : CallE ~> CFGtop) {X : Type} {t : CFGtop X} (h : NF t) : TailO ctx t :=
  fun s s1 v w hr => (vrun_tailg ctx h s s1 v w hr).1

/-- Every returning output run of `VRun ctx t` **from a global environment satisfying `G`** keeps
the locals stack's tail. -/
def TailIn (ctx : CallE ~> CFGtop) (G : Vellvm.Semantics.Handlers.Global.global_env → Prop) {X : Type}
    (t : CFGtop X) : Prop :=
  ∀ (s s1 : FusedS) (v : X) (w : Equiv.Out), G s.2.2 → OutTo (VRun ctx t s) w (Ret (s1, v)) →
    s1.2.1.2 = s.2.1.2

theorem TailIn.of_TailO {ctx : CallE ~> CFGtop} {G : Vellvm.Semantics.Handlers.Global.global_env → Prop}
    {X : Type} {t : CFGtop X} (h : TailO ctx t) : TailIn ctx G t :=
  fun s s1 v w _ hr => h s s1 v w hr

/-- An `NF` prefix keeps the globals, so `G` still holds after it. -/
theorem TailIn.bind_nf {ctx : CallE ~> CFGtop} {G : Vellvm.Semantics.Handlers.Global.global_env → Prop}
    {X Y : Type} {t : CFGtop X} {k : X → CFGtop Y} (ht : NF t) (hk : ∀ x, TailIn ctx G (k x)) :
    TailIn ctx G (ITree.bind t k) := by
  intro s s1 v w hG h
  rw [VRun_bind] at h
  obtain ⟨⟨s2, x⟩, w1, w2, h1, h2⟩ := OutTo.bind_ret_inv h
  obtain ⟨e1, e2⟩ := vrun_tailg ctx ht s s2 x w1 h1
  rw [hk x s2 s1 v w2 (e2 ▸ hG) h2, e1]

/-- **A direct call of a global bound to `puts`/`putchar`'s denotation**, then a tail-keeping
continuation, keeps the tail: the callee read returns the bound address (`G`), the call runs
`check_callee` and the library body (`libBody_tail`). -/
theorem TailIn.lib_call {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {Y : Type}
    {G : Vellvm.Semantics.Handlers.Global.global_env → Prop} (x : raw_id) (dt : dtyp) (cc : cconv)
    (vs : List (dtyp × dvalue)) {K : exc ⊕ dvalue → CFGtop Y} (hK : ∀ r, TailO (mcfg_ctx F) (K r))
    (hG : ∀ g, G g → ∃ fv ld, RM.find x g = some fv ∧ lookup_defn fv F = some ld ∧
      (ld = Vellvm.Semantics.Libraries.puts_denotation ∨ ld = Vellvm.Semantics.Libraries.putchar_denotation)) :
    TailIn (mcfg_ctx F) G (ITree.bind (Vis (Equiv.Sim.VInstr.glE (GlobalRead x)) Ret)
      (fun fv => ITree.bind (Vis (.inl1 (Call dt cc fv vs)) Ret) K)) := by
  intro s s1 v w hg h
  obtain ⟨fv, ld, hfv, hld, hld'⟩ := hG _ hg
  simp only [bind_vis, bind_ret_l] at h
  rw [Equiv.Sim.VInstr.VRun_gread _ _ _ _ fv hfv] at h
  have h := OutTo.tau_ret_inv (OutTo.tau_ret_inv (OutTo.tau_ret_inv h))
  rw [Equiv.Sim.VInstr.VRun_call_event] at h
  have h := OutTo.tau_ret_inv h
  rw [Vellvm.Semantics.Denotation.mcfg_ctx_internal F dt cc fv vs ld hld] at h
  have hb : TailO (mcfg_ctx F) (ITree.bind (ITree.bind (EOU_to_itree (Vellvm.Semantics.Attributes.check_callee fv))
      (fun _ => ld cc dt vs)) K) := by
    refine TailO.bind (TailO.bind (TailO.of_NFO _ (Equiv.Whole.PrefixLockLibBodyTail.NFO.eou _)) fun _ => ?_) hK
    rcases hld' with rfl | rfl
    · exact tailO_puts _ cc dt vs
    · exact tailO_putchar _ cc dt vs
  exact hb s s1 v w h

end Call
end Equiv.Whole.PrefixLockLibCallIo
