import Equiv.Whole.F6
import Equiv.Whole.F6MemKeep
import Equiv.Bridge.MemLemmas
import Equiv.Whole.PrefixLockLocalsStep
import Equiv.Whole.PrefixLockRetResume

/-!
# Helpers for `stepBytes_ret` and `stepBytes_io`

* **`CallersPost x`**: every caller on `x`'s stack resumes with `callPost` (the rest of
  `denote_instr`'s `call`). True at `@main`'s entry (no caller) and kept by every `VStep6`: only a
  pinned call (`CallPin`) pushes a caller, and its continuation is `callPost`.
* **`NKF.callPost`**: `callPost`'s tree keeps the memory (`check_call_return`, `raiseLLVM`, a local
  write).
* **`vrun_keepMemO`/`MemO`/`MemIn`** (for `stepBytes_io`): `F6MemKeep`'s `NKM`/`vrun_keepMem` over
  output runs (`GlueF4.OutTo`: a `puts`/`putchar` call emits `IO_stdout`), the pattern of
  `PrefixLockLibBodyTail`'s `TailO` and `PrefixLockLibCallIo`'s `TailIn` with `s.1` in place of the
  locals stack's tail. `MemO.iter` covers `puts`'s loop; `memIn_lib_call` a direct call of a global
  bound to `puts`/`putchar`.
-/

namespace Equiv.Whole.F6MemTyping

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Whole.RunHypF3 (FTab VPos VStep)
open Equiv.Whole.F6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- Every caller of `x` resumes with `callPost`. -/
def CallersPost (x : VPos) : Prop :=
  ∀ c ∈ x.callers, ∃ (id : instr_id) (dt : dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)), c.kV = Equiv.Sim.Call.callPost id dt anns md

theorem callersPost_step {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep6 q F x y)
    (hx : CallersPost x) : CallersPost y := by
  obtain ⟨⟨hS, -, hP⟩ | ⟨hL, -⟩, -⟩ := h
  · cases hS with
    | instr => exact hx
    | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hcall =>
      obtain ⟨id, dt', argsE, anns, obs, md, dvs, dfg', b0', -, -, -, -, hy⟩ := hP i c hc hcall
      have hcs := congrArg VPos.callers hy
      simp only at hcs
      intro c' hc'
      simp only at hc'
      rw [hcs] at hc'
      rcases List.mem_cons.1 hc' with rfl | h
      · exact ⟨id, dt', anns, md, rfl⟩
      · exact hx c' h
    | jump => exact hx
    | ret fr c cs =>
      intro c' h
      exact hx c' (List.mem_cons_of_mem _ h)
  · cases hL <;> exact hx

theorem callersPost_steps {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VSteps6 q F x y)
    (hx : CallersPost x) : CallersPost y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (callersPost_step h1 hx)

/-- **Every caller of a reached F6 position resumes with `callPost`.** -/
theorem Reach6.callersPost {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (hx : Reach6 p F x) :
    CallersPost x := by
  obtain ⟨fv, a, s0, x0, -, ⟨df, b0, bs, vs, σ1, σ2, va, -, -, -, -, -, -, -, rfl⟩, hs, -⟩ := hx
  exact callersPost_steps hs fun c hc => nomatch hc

/-- **`callPost` keeps the memory.** -/
theorem NKF.callPost (id : instr_id) (dt : dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (y : exc ⊕ dvalue) :
    F6MemKeep.NKF (Equiv.Sim.Call.callPost id dt anns md y) := by
  unfold Equiv.Sim.Call.callPost Vellvm.Semantics.Attributes.check_call_return
    Vellvm.Semantics.Attributes.apply_attrs Vellvm.Semantics.Attributes.assert_attrs_dereferenceable
  simp only [lwrite, ITree.trigger, ITree.bind_eq, ITree.pure_eq]
  open F6MemKeep in nkf_tac
  all_goals first
    | exact F6MemKeep.NKF.assert_deref _ _ _ _
    | skip
  open F6MemKeep in nkf_tac

/-! ## Output runs that keep the memory (`stepBytes_io`) -/

section IoKeep
open ITree
open Equiv.Whole.GlueF4 (OutTo)
open Equiv.Whole.PrefixLockLibBodyTail (OutToN OutTo.bind_ret_inv OutTo.tau_ret_inv OutTo.ret_ret
  keepO_bind_pure OutToN.bind_ret_inv OutToN.tau_ret_inv)
open Equiv.Sim.VInstr (VRun VRun_bind VRun_ret VRun_tau)
open Equiv.Whole.PrefixLockLocalsTree (IH)
open Equiv.Whole.F6MemKeep (NKF isKept)
open Equiv.Whole.RelF4 (KeepsSame)
open Vellvm.Semantics.TopLevel Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps

/-- The handler of `e` keeps Vellvm's memory state `s.1` on every output run that returns. -/
def KeepMemO {Y : Type} (e : MCFGEtop Y) : Prop :=
  ∀ (s s' : FusedS) (y : Y) (w : Equiv.Out), OutTo (interp_vellvm_h e s) w (Ret (s', y)) → s'.1 = s.1

/-- A finite `MCFGtop` tree whose events all keep `s.1` on output runs. -/
inductive NKMO {X : Type} : MCFGtop X → Prop where
  | ret (r : X) : NKMO (Ret r)
  | tau {t : MCFGtop X} : NKMO t → NKMO (Tau t)
  | vis {Y : Type} (e : MCFGEtop Y) (k : Y → MCFGtop X) : KeepMemO e → (∀ y, NKMO (k y)) → NKMO (Vis e k)

theorem NKMO.bind {X Y : Type} {t : MCFGtop X} {k : X → MCFGtop Y}
    (ht : NKMO t) (hk : ∀ x, NKMO (k x)) : NKMO (ITree.bind t k) := by
  induction ht with
  | ret r => rw [bind_ret_l]; exact hk r
  | tau _ ih => rw [bind_tau]; exact .tau ih
  | vis e k' he _ ih => rw [bind_vis]; exact .vis _ _ he ih

theorem NKMO.trig {Y : Type} (e : MCFGEtop Y) (he : KeepMemO e) : NKMO (Vis e (fun y => Ret y) : MCFGtop Y) :=
  .vis e _ he fun y => .ret y

theorem mem_interp_state_out {X : Type} {u : MCFGtop X} (h : NKMO u) :
    ∀ (s s1 : FusedS) (v : X) (w : Equiv.Out),
      OutTo (interp_state interp_vellvm_h u s) w (Ret (s1, v)) → s1.1 = s.1 := by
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
open Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
set_option linter.unusedSimpArgs false

/-- An `EOU` computation as a tree returns, on an output run, only its `raise_ret` value. -/
theorem eou_outTo_ret {X : Type} {r : Vellvm.Semantics.EOU.EOU X} {a : X} {w : Equiv.Out}
    (h : OutTo (Vellvm.Semantics.LLVMEvents.EOU_to_itree r : MCFGbot X) w (Ret a)) :
    r = .raise_ret a := by
  cases r with
  | raise_ret x => exact congrArg _ (OutTo.ret_ret h)
  | _ =>
    simp only [Vellvm.Semantics.LLVMEvents.EOU_to_itree, Vellvm.Semantics.LLVMEvents.raise,
      Vellvm.Semantics.LLVMEvents.raiseOOM, Vellvm.Semantics.LLVMEvents.raiseUB,
      Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h
    exact (Equiv.Whole.PrefixLockLibCallIo.not_outTo_empty _ _ h).elim

theorem keepMemO_ext {Y : Type} (e : ExternalCallE Y) : KeepMemO (.inl1 e : MCFGEtop Y) := by
  intro s s' y w hr
  simp only [interp_vellvm_h, case_, fused_trigger, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keepO_bind_pure hr; cases hx; rfl

theorem keepMemO_glob {Y : Type} (e : GlobalE Y) : KeepMemO (.inr1 (.inr1 (.inl1 e)) : MCFGEtop Y) := by
  intro s s' y w hr
  obtain ⟨m, ls, g⟩ := s
  simp only [interp_vellvm_h, case_, fused_global, on_genv, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keepO_bind_pure hr; cases hx; rfl

theorem keepMemO_local {Y : Type} (e : LocalE Y) :
    KeepMemO (.inr1 (.inr1 (.inr1 (.inl1 (.inl1 e)))) : MCFGEtop Y) := by
  intro s s' y w hr
  obtain ⟨m, ls, g⟩ := s
  simp only [interp_vellvm_h, case_, fused_local, on_ls, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keepO_bind_pure hr; cases hx; rfl

theorem keepMemO_stack {Y : Type} (e : StackE Y) :
    KeepMemO (.inr1 (.inr1 (.inr1 (.inl1 (.inr1 e)))) : MCFGEtop Y) := by
  intro s s' y w hr
  obtain ⟨m, ls, g⟩ := s
  simp only [interp_vellvm_h, case_, fused_stack, on_ls, ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨x, hx⟩ := keepO_bind_pure hr; cases hx; rfl

theorem keepMemO_rest {Y : Type} (e : (DrawE +' OOME +' LLVMExcE +' UBE +' DebugE +' FailureE) Y) :
    KeepMemO (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 e)))) : MCFGEtop Y) := by
  intro s s' y w hr
  rcases e with e | e | e | e | e | e <;>
  simp only [interp_vellvm_h, case_, fused_draw, fused_trigger, ITree.bind_eq, ITree.pure_eq] at hr <;>
  (obtain ⟨x, hx⟩ := keepO_bind_pure hr; cases hx; rfl)

/-- A memory event whose handler keeps the state (`KeepsSame`) keeps `s.1` on output runs. -/
theorem keepMemO_mem {Y : Type} (e : MemoryE Y) (he : KeepsSame (handle_memoryM e)) :
    KeepMemO (.inr1 (.inr1 (.inr1 (.inr1 (.inl1 e)))) : MCFGEtop Y) := by
  intro s s' y w hr
  obtain ⟨m, rest⟩ := s
  simp only [interp_vellvm_h, case_, fused_memory, on_mem, Vellvm.Semantics.Handlers.Memory.handle_memory,
    ITree.bind_eq, ITree.pure_eq] at hr
  obtain ⟨⟨m', r⟩, w1, w2, h1, h2⟩ := OutTo.bind_ret_inv hr
  cases OutTo.ret_ret h2
  rw [Equiv.Ops.memM_interp_eq_runMemE] at h1
  exact he m m' r (eou_outTo_ret h1)

end Handlers

section CFG
set_option linter.unusedSimpArgs false
open Vellvm.Semantics.Handlers.Intrinsics

theorem nkmo_IH {Y : Type} (e : MCFGEtop Y) (h : isKept e = true) : NKMO (IH e) := by
  rcases e with e | e | e | (e | e) | e | e
  · exact NKMO.trig _ (keepMemO_ext e)
  · simp [isKept] at h
  · exact NKMO.trig _ (keepMemO_glob e)
  · exact NKMO.trig _ (keepMemO_local e)
  · exact NKMO.trig _ (keepMemO_stack e)
  · cases e with
    | Load t a => exact NKMO.trig _ (keepMemO_mem _ (F6MemKeep.keepsSame_load t a))
    | Conv c t v t' => exact NKMO.trig _ (keepMemO_mem _ (F6MemKeep.keepsSame_conv c t v t'))
    | _ => simp [isKept] at h
  · exact NKMO.trig _ (keepMemO_rest e)

theorem nkmo_intr_mrec (ctx : CallE ~> CFGtop) {X : Type} {t : CFGtop X} (h : NKF t) :
    NKMO (interp_intrinsics (interp_mrec ctx t)) := by
  induction h with
  | ret r => simp only [interp_intrinsics, interp_mrec_ret, interp_ret]; exact .ret r
  | tau _ ih => simp only [interp_intrinsics, interp_mrec_tau, interp_tau] at ih ⊢; exact .tau ih
  | vis e k he _ ih =>
    simp only [interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau] at ih ⊢
    exact NKMO.bind (nkmo_IH e he) fun y => .tau (.tau (ih y))

/-- **A returning output run of an `NKF` tree keeps Vellvm's memory state.** -/
theorem vrun_keepMemO (ctx : CallE ~> CFGtop) {X : Type} {t : CFGtop X} (h : NKF t) (s s1 : FusedS) (v : X)
    (w : Equiv.Out) (hr : OutTo (VRun ctx t s) w (Ret (s1, v))) : s1.1 = s.1 :=
  mem_interp_state_out (nkmo_intr_mrec ctx h) s s1 v w hr

end CFG

/-! ### `NKF` pieces of a call instruction and of the library bodies -/

section Pieces
open Vellvm.Semantics.Attributes

theorem NKF.apply_attrs (attrs : List param_attr) (m : string) (dt : dtyp) (v : dvalue) :
    NKF (apply_attrs (E := CFGEtop) attrs m dt v) := by
  simp only [Vellvm.Semantics.Attributes.apply_attrs, ITree.bind_eq, ITree.pure_eq]
  refine .bind (F6MemKeep.NKF.eou _) fun v => .bind ?_ fun _ => .ret _
  unfold assert_attrs_dereferenceable
  split
  · exact F6MemKeep.NKF.assert_deref _ _ _ _
  · exact .ret _

theorem NKF.denote_call_args (args : List (texp dtyp × List param_attr)) (m : string) :
    NKF (denote_call_args args m) :=
  F6MemKeep.NKF.map_monad _ args fun a _ => by
    obtain ⟨⟨t, op⟩, attrs⟩ := a
    exact .bind (F6MemKeep.NKF.denote_exp' _ _) fun v => .bind (NKF.apply_attrs _ _ _ _) fun _ => .ret _

theorem NKF.assume_checks (c : assume_bundle_check CFGEtop)
    (hc : c ∈ (assume_bundle_checks (E := CFGEtop)).map Prod.snd) (loc : string) (vs : List dvalue) :
    NKF (c loc vs) := by
  simp only [assume_bundle_checks, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    simp only [assume_nonnull, assume_noundef, assume_align, assume_dereferenceable,
      assume_violated, assume_malformed] <;>
    repeat' (first
      | exact .ret _
      | exact F6MemKeep.NKF.raiseUB _
      | exact F6MemKeep.NKF.raise _
      | exact F6MemKeep.NKF.assert_deref _ _ _ _
      | split)

theorem NKF.denote_operand_bundles (loc : string) (f : exp dtyp) (obs : List (operand_bundle dtyp)) :
    NKF (denote_operand_bundles loc f obs) := by
  unfold Vellvm.Semantics.Denotation.denote_operand_bundles
  refine .bind (F6MemKeep.NKF.map_monad _ obs fun ob _ => ?_) fun _ => .ret _
  refine .bind (F6MemKeep.NKF.map_monad _ _ fun o _ => ?_) fun vs => ?_
  · cases o with
    | SSA_value p => exact F6MemKeep.NKF.denote_exp' _ _
    | Metadata_string _ => exact .ret _
  · split
    · rename_i c hc
      exact NKF.assume_checks c (Equiv.Whole.PrefixLockLocalsStep.bundle_check_mem hc) _ _
    · exact .ret _

theorem NKF.check_call_return (fa : List fn_attr) (ra : List param_attr)
    (rg : Option (List (int_syntax × int_syntax))) (loc : string) (t : dtyp) (args : List dvalue)
    (res : exc ⊕ dvalue) : NKF (check_call_return (E := CFGEtop) fa ra rg loc t args res) := by
  unfold Vellvm.Semantics.Attributes.check_call_return
  simp only [ITree.bind_eq, ITree.pure_eq]
  refine .bind (F6MemKeep.NKF.eou _) fun _ => ?_
  split
  · exact .ret _
  · exact .bind (NKF.apply_attrs _ _ _ _) fun _ => .ret _

theorem NKF.i8_str_index (p : ptr) (idx : Z) : NKF (Vellvm.Semantics.Libraries.i8_str_index p idx) := by
  unfold Vellvm.Semantics.Libraries.i8_str_index
  simp only [Vellvm.Semantics.LLVMEvents.load, ITree.trigger, ITree.bind_eq, bind_vis, bind_ret_l]
  refine F6MemKeep.NKF.bind (F6MemKeep.NKF.eou _) fun _ => F6MemKeep.NKF.bind (F6MemKeep.NKF.eou _) fun _ => ?_
  refine F6MemKeep.NKF.ev _ rfl _ fun d => ?_
  split
  · exact .ret _
  · exact F6MemKeep.NKF.raise _

end Pieces

/-! ### Returning output runs of `VRun` that keep the memory -/

/-- Every returning output run of `VRun ctx t` keeps Vellvm's memory state. -/
def MemO (ctx : CallE ~> CFGtop) {X : Type} (t : CFGtop X) : Prop :=
  ∀ (s s1 : FusedS) (v : X) (w : Equiv.Out), OutTo (VRun ctx t s) w (Ret (s1, v)) → s1.1 = s.1

theorem MemO.of_NKF (ctx : CallE ~> CFGtop) {X : Type} {t : CFGtop X} (h : NKF t) : MemO ctx t :=
  vrun_keepMemO ctx h

theorem MemO.bind {ctx : CallE ~> CFGtop} {X Y : Type} {t : CFGtop X} {k : X → CFGtop Y}
    (ht : MemO ctx t) (hk : ∀ x, MemO ctx (k x)) : MemO ctx (ITree.bind t k) := by
  intro s s1 v w h
  rw [VRun_bind] at h
  obtain ⟨⟨s2, x⟩, w1, w2, h1, h2⟩ := OutTo.bind_ret_inv h
  rw [hk x s2 s1 v w2 h2, ht s s2 x w1 h1]

theorem MemO.map {ctx : CallE ~> CFGtop} {X Y : Type} {t : CFGtop X} (f : X → Y)
    (ht : MemO ctx t) : MemO ctx (f <$> t) :=
  MemO.bind (k := fun x => Ret (f x)) ht fun _ => MemO.of_NKF ctx (.ret _)

/-- An iteration keeps the memory when every round does (`PrefixLockLibBodyTail.TailO.iter`). -/
theorem MemO.iter {ctx : CallE ~> CFGtop} {I R : Type} {body : I → CFGtop (I ⊕ R)}
    (hb : ∀ i, MemO ctx (body i)) (i : I) : MemO ctx (ITree.iter body i) := by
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

theorem memO_puts (ctx : CallE ~> CFGtop) (cc : cconv) (dt : dtyp) (args : List (dtyp × dvalue)) :
    MemO ctx (Vellvm.Semantics.Libraries.puts_denotation cc dt args) := by
  unfold Vellvm.Semantics.Libraries.puts_denotation
  dsimp only
  split
  · refine MemO.map _ ?_
    split
    · simp only [ITree.bind_eq, ITree.pure_eq]
      refine MemO.bind (MemO.of_NKF ctx (NKF.i8_str_index _ _)) fun c => ?_
      refine MemO.bind (MemO.iter (fun i => ?_) _) fun bytes => ?_
      · refine MemO.of_NKF ctx ?_
        obtain ⟨⟨c, bytes⟩, off⟩ := i
        dsimp only
        split
        · exact .ret _
        · exact F6MemKeep.NKF.bind (NKF.i8_str_index _ _) fun _ => .ret _
      · refine MemO.of_NKF ctx ?_
        simp only [Vellvm.Semantics.LLVMEvents.io_stdout, ITree.trigger, bind_vis]
        exact F6MemKeep.NKF.ev _ rfl _ fun _ => by rw [bind_ret_l]; exact .ret _
    · exact MemO.of_NKF ctx (F6MemKeep.NKF.raiseUB _)
  · exact MemO.of_NKF ctx (F6MemKeep.NKF.raise _)

theorem memO_putchar (ctx : CallE ~> CFGtop) (cc : cconv) (dt : dtyp) (args : List (dtyp × dvalue)) :
    MemO ctx (Vellvm.Semantics.Libraries.putchar_denotation cc dt args) := by
  unfold Vellvm.Semantics.Libraries.putchar_denotation
  dsimp only
  split
  · refine MemO.map _ (MemO.of_NKF ctx ?_)
    split
    · split
      · simp only [Vellvm.Semantics.LLVMEvents.io_stdout, ITree.trigger, ITree.bind_eq, ITree.pure_eq,
          bind_vis]
        exact F6MemKeep.NKF.ev _ rfl _ fun _ => by rw [bind_ret_l]; exact .ret _
      · exact F6MemKeep.NKF.raiseUB _
    · exact F6MemKeep.NKF.raiseUB _
  · exact MemO.of_NKF ctx (F6MemKeep.NKF.raise _)

/-- Every returning output run of `VRun ctx t` from a global environment satisfying `G` keeps the
memory. -/
def MemIn (ctx : CallE ~> CFGtop) (G : Vellvm.Semantics.Handlers.Global.global_env → Prop) {X : Type}
    (t : CFGtop X) : Prop :=
  ∀ (s s1 : FusedS) (v : X) (w : Equiv.Out), G s.2.2 → OutTo (VRun ctx t s) w (Ret (s1, v)) → s1.1 = s.1

/-- A prefix that is `NF` (keeps the globals, so `G` still holds after it) and `NKF` (keeps the
memory). -/
theorem MemIn.bind_nf {ctx : CallE ~> CFGtop} {G : Vellvm.Semantics.Handlers.Global.global_env → Prop}
    {X Y : Type} {t : CFGtop X} {k : X → CFGtop Y} (ht : Equiv.Whole.PrefixLockLocalsTree.NF t)
    (ht' : NKF t) (hk : ∀ x, MemIn ctx G (k x)) : MemIn ctx G (ITree.bind t k) := by
  intro s s1 v w hG h
  rw [VRun_bind] at h
  obtain ⟨⟨s2, x⟩, w1, w2, h1, h2⟩ := OutTo.bind_ret_inv h
  have e2 := (Equiv.Whole.PrefixLockLibCallIo.vrun_tailg ctx ht s s2 x w1 h1).2
  rw [hk x s2 s1 v w2 (e2 ▸ hG) h2, vrun_keepMemO ctx ht' s s2 x w1 h1]

/-- **A direct call of a global bound to `puts`/`putchar`'s denotation**, then a memory-keeping
continuation, keeps the memory (`PrefixLockLibCallIo.TailIn.lib_call` with `s.1`). -/
theorem MemIn.lib_call {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {Y : Type}
    {G : Vellvm.Semantics.Handlers.Global.global_env → Prop} (x : raw_id) (dt : dtyp) (cc : cconv)
    (vs : List (dtyp × dvalue)) {K : exc ⊕ dvalue → CFGtop Y} (hK : ∀ r, MemO (mcfg_ctx F) (K r))
    (hG : ∀ g, G g → ∃ fv ld, Vellvm.Syntax.RawIdMaps.RM.find x g = some fv ∧ lookup_defn fv F = some ld ∧
      (ld = Vellvm.Semantics.Libraries.puts_denotation ∨ ld = Vellvm.Semantics.Libraries.putchar_denotation)) :
    MemIn (mcfg_ctx F) G (ITree.bind (Vis (Equiv.Sim.VInstr.glE (GlobalRead x)) Ret)
      (fun fv => ITree.bind (Vis (.inl1 (Call dt cc fv vs)) Ret) K)) := by
  intro s s1 v w hg h
  obtain ⟨fv, ld, hfv, hld, hld'⟩ := hG _ hg
  simp only [bind_vis, bind_ret_l] at h
  rw [Equiv.Sim.VInstr.VRun_gread _ _ _ _ fv hfv] at h
  have h := OutTo.tau_ret_inv (OutTo.tau_ret_inv (OutTo.tau_ret_inv h))
  rw [Equiv.Sim.VInstr.VRun_call_event] at h
  have h := OutTo.tau_ret_inv h
  rw [Vellvm.Semantics.Denotation.mcfg_ctx_internal F dt cc fv vs ld hld] at h
  have hb : MemO (mcfg_ctx F) (ITree.bind (ITree.bind
      (EOU_to_itree (Vellvm.Semantics.Attributes.check_callee fv)) (fun _ => ld cc dt vs)) K) := by
    refine MemO.bind (MemO.bind (MemO.of_NKF _ (F6MemKeep.NKF.eou _)) fun _ => ?_) hK
    rcases hld' with rfl | rfl
    · exact memO_puts _ cc dt vs
    · exact memO_putchar _ cc dt vs
  exact hb s s1 v w h

end IoKeep

end Equiv.Whole.F6MemTyping
