import Equiv.Sim.VDenote
import Equiv.Sim.VMem
import Equiv.Sim.VLaws

/-!
# The F0 instruction and block layer, Vellvm side

Equations for one step of Vellvm's denotation of an F0 block (`Equiv/Fragment.lean`: pure integer
operations on atom operands, phis, `ret`/`br`/`switch`/`unreachable`), for an **arbitrary** call
handler `ctx`, memory, frame, stack and global environment, under the interpreters of
`interp_mcfg` (`VRun ctx t s := interp_mcfg (interp_mrec ctx t) s`, the layers of
`TopLevel.interpreter` below `denote_mcfg`'s `mrec`).

The lemmas are stated for any `Runner R O`: an interpretation of `CFGtop R` trees from a state
`FusedS` that commutes with `Tau`, answers local reads and writes from the frame and keeps
undefined behaviour. `VRunner ctx R` is `VRun ctx` (the run of a function body under `@main`'s
interpreters); `Equiv/Sim/VCfg.lean`'s `excRunner` is the run of a callee's body inside its
caller, so the same lemmas serve at every call depth.

Granularity (`Equiv/Sim/LRun.lean`): one instruction per step. Each lemma says
that `VRun ctx (denote_X … >>= k) s` reaches `VRun ctx (k r) s'` after finitely many `Tau`s
(`TauTo`), where `r` and `s'` are given by a pure function of the local environment:

* atoms: `atomVal` (local read, integer/boolean literal, `undef`/`poison` as `poison_of_dtyp`),
  `VRun_atom`;
* operations: `opVal` is the `EOU` result of `eval_iop`, `eval_icmp`, `convert_pure` or
  `eval_select` on the operands' values (`VRun_op`); `VRun_instr_op` writes a value result to
  the local environment, `VRun_instr_op_ub` stops on undefined behaviour; `VRun_code` for a list
  (`codeLocals`);
* phis on entry from a predecessor `f`: all operands are read (`phiVals`), then written in order
  (`addAll`), `VRun_phis`;
* terminators: `VRun_term_ret`, `VRun_term_ret_void`, `VRun_term_br1`, `VRun_term_br`
  (`_poison`), `VRun_term_switch` (`switchTarget`, `_poison`), `VRun_term_unreachable`;
* a block: `VRun_block` (phis, then code, then the terminator remains).

`ObsV_TauTo` transports Vellvm's observation along `TauTo`; `VRun_raiseUB` and `TauTo_raiseUB_bind`
give the undefined-behaviour exits. These are tool equations, not equivalence statements.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Utils.ListUtil (map_monad)
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Equiv.Sim.VInstr

/-- `TauTo t u`: `t` is `u` under finitely many `Tau`s. -/
inductive TauTo {E : Type → Type} {R : Type} : itree E R → itree E R → Prop where
  | refl (t : itree E R) : TauTo t t
  | tau {t u : itree E R} : TauTo t u → TauTo (Tau t) u

theorem TauTo.trans {E : Type → Type} {R : Type} {t u v : itree E R} (h₁ : TauTo t u) (h₂ : TauTo u v) : TauTo t v := by
  induction h₁ with
  | refl => exact h₂
  | tau _ ih => exact .tau (ih h₂)

theorem TauTo.of_eq {E : Type → Type} {R : Type} {t u : itree E R} (h : t = u) : TauTo t u := h ▸ .refl t

/-- Binding after a tree that never returns (`trigger_cast'` of an exception) does nothing. -/
theorem bind_void {E : Type → Type} {Y Z : Type} (t : itree E Empty) (k : Y → itree E Z) :
    ITree.bind (ITree.bind t Vellvm.Utils.ITreeUtil.void_elim) k = ITree.bind t Vellvm.Utils.ITreeUtil.void_elim := by
  rw [bind_bind]; congr 1; funext x; exact nomatch x

theorem EOU_to_itree_bind {E : Type → Type} [FailureE -< E] [OOME -< E] [UBE -< E] {X Y : Type}
    (r : EOU X) (f : X → EOU Y) :
    (EOU_to_itree (r >>= f) : itree E Y) = ITree.bind (EOU_to_itree r) (fun x => EOU_to_itree (f x)) := by
  cases r <;> first
    | exact (bind_void _ _).symm
    | exact (bind_ret_l (E := E) _ (fun x => EOU_to_itree (f x))).symm

theorem withCall_EOU {T : Type} [Params] (r : EOU T) : (withCall (EOU_to_itree r) : CFGtop T) = EOU_to_itree r := by
  cases r <;> simp only [withCall, EOU_to_itree, raise, raiseOOM, raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.pure_eq, translate_ret, ITree.trigger, bind_vis, translate_vis, bind_ret_l, subevent, ReSum.resum] <;>
    (congr 1; funext x; exact nomatch x)


section VRunSec
variable [Pa : Params]
attribute [local instance] Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The interpreters of `interp_mcfg` below `denote_mcfg`'s `mrec`, for a call handler `ctx`. -/
def VRun (ctx : CallE ~> CFGtop) {R : Type} (t : CFGtop R) (s : FusedS) : MCFGbot (FusedS × R) :=
  interp_mcfg (interp_mrec ctx t) s

/-- The event of a local read, in `CFGEtop`. -/
def lrE (x : raw_id) : CFGEtop dvalue := .inr1 (.inr1 (.inr1 (.inr1 (.inl1 (.inl1 (LocalRead x))))))
/-- The event of a local write, in `CFGEtop`. -/
def lwE (x : raw_id) (v : dvalue) : CFGEtop Unit := .inr1 (.inr1 (.inr1 (.inr1 (.inl1 (.inl1 (LocalWrite x v))))))

/-- The local environment of the current frame. -/
def locals (s : FusedS) : local_env := s.2.1.1.stack_vars
/-- The state with the current frame's local environment replaced. -/
def withLocals (s : FusedS) (l : local_env) : FusedS := (s.1, ((upd_local_sf s.2.1.1 l, s.2.1.2), s.2.2))

@[simp] theorem locals_withLocals (s : FusedS) (l : local_env) : locals (withLocals s l) = l := rfl
@[simp] theorem withLocals_withLocals (s : FusedS) (l l' : local_env) :
    withLocals (withLocals s l) l' = withLocals s l' := rfl
theorem withLocals_locals (s : FusedS) : withLocals s (locals s) = s := rfl

theorem VRun_bind (ctx : CallE ~> CFGtop) {T U : Type} (t : CFGtop T) (k : T → CFGtop U) (s : FusedS) :
    VRun ctx (ITree.bind t k) s = ITree.bind (VRun ctx t s) (fun p => VRun ctx (k p.2) p.1) := by
  simp only [VRun, interp_mcfg, interp_intrinsics, interp_mrec_bind, interp_bind, interp_state_bind]

theorem VRun_ret (ctx : CallE ~> CFGtop) {T : Type} (r : T) (s : FusedS) :
    VRun ctx (Ret r) s = Ret (s, r) := by
  simp only [VRun, interp_mcfg, interp_intrinsics, interp_mrec_ret, interp_ret, interp_state_ret]

theorem VRun_read (ctx : CallE ~> CFGtop) {R : Type} (x : raw_id) (k : dvalue → CFGtop R) (s : FusedS) (v : dvalue)
    (h : Maps.lookup x (locals s) = some v) :
    VRun ctx (Vis (lrE x) k) s = Tau (Tau (Tau (VRun ctx (k v) s))) := by
  obtain ⟨m, ⟨f, stk⟩, g⟩ := s
  simp only [locals] at h
  simp only [VRun, lrE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
    interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_local, on_ls, handle_local_stack,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger]
  simp only [handle_local_debug, update_locals_ref, handle_local, h, ITree.pure_eq, ITree.bind_eq, bind_ret_l,
    ITree.stateT_bind_app, ITree.stateT_pure_app]
  rfl

theorem VRun_write (ctx : CallE ~> CFGtop) {R : Type} (x : raw_id) (v : dvalue) (k : Unit → CFGtop R) (s : FusedS) :
    VRun ctx (Vis (lwE x v) k) s = Tau (Tau (Tau (VRun ctx (k ()) (withLocals s (Maps.add x v (locals s)))))) := by
  obtain ⟨m, ⟨f, stk⟩, g⟩ := s
  simp only [VRun, lwE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
    interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_local, on_ls, handle_local_stack,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger]
  simp only [handle_local_debug, update_locals_ref, handle_local, ITree.pure_eq, ITree.bind_eq, bind_ret_l,
    ITree.stateT_bind_app, ITree.stateT_pure_app]
  rfl

theorem VRun_raiseUB (ctx : CallE ~> CFGtop) {T : Type} (m : string) (s : FusedS) :
    VRun ctx (raiseUB m : CFGtop T) s = raiseUB m := by
  simp only [VRun, raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', interp_mcfg, interp_intrinsics, interp_mrec_vis_inr,
    interp_vis, interp_state_vis, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, ITree.bind_eq, ITree.pure_eq, bind_ret_l,
    bind_vis, ITree.stateT_bind_app, ITree.stateT_pure_app, bind_bind, unfold_trigger, interp_mrec_bind,
    fused_trigger, ITree.trigger]
  congr 1; funext x; exact nomatch x

/-- A memory event, in `CFGEtop`. -/
def memE {X : Type} (e : MemoryE X) : CFGEtop X := .inr1 (.inr1 (.inr1 (.inr1 (.inr1 (.inl1 e)))))
/-- A stack event, in `CFGEtop`. -/
def stkE {X : Type} (e : StackE X) : CFGEtop X := .inr1 (.inr1 (.inr1 (.inr1 (.inl1 (.inr1 e)))))

/-- A memory event whose handler, in the current memory, returns `x` and the memory `σ'`. -/
theorem VRun_mem (ctx : CallE ~> CFGtop) {R X : Type} (e : MemoryE X) (k : X → CFGtop R) (s : FusedS)
    (σ' : state) (x : X) (h : memM_interp (E := MCFGEbot) (handle_memoryM e) s.1 = Ret (σ', x)) :
    VRun ctx (Vis (memE e) k) s = Tau (Tau (Tau (VRun ctx (k x) (σ', s.2)))) := by
  obtain ⟨m, rest⟩ := s
  simp only [VRun, memE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
    interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_memory, on_mem, handle_memory,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger]
  simp only at h
  simp only [h, ITree.pure_eq, ITree.bind_eq, bind_ret_l, ITree.stateT_bind_app, ITree.stateT_pure_app]

/-- A memory event whose handler raises undefined behaviour is that undefined behaviour. -/
theorem VRun_mem_ub (ctx : CallE ~> CFGtop) {R X : Type} (e : MemoryE X) (k : X → CFGtop R) (s : FusedS)
    (msg : string) (h : memM_interp (E := MCFGEbot) (handle_memoryM e) s.1 = raiseUB msg) :
    TauTo (VRun ctx (Vis (memE e) k) s) (raiseUB msg) := by
  obtain ⟨m, rest⟩ := s
  simp only [VRun, memE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
    interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_memory, on_mem, handle_memory,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger]
  simp only at h
  rw [h]
  exact .of_eq (bind_void _ _)

/-- The intrinsic families Vellvm's memory handler runs (`handle_intrinsicM`), for which
`named_intrinsic_semantics` is `none`. -/
def MemFam (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family) : Prop :=
  fam = .Intr_memcpy ∨ fam = .Intr_memmove ∨ fam = .Intr_memset ∨ fam = .Intr_malloc ∨ fam = .Intr_free

/-- An intrinsic event, in `CFGEtop`. -/
def intrE (e : IntrinsicE (exc ⊕ dvalue)) : CFGEtop (exc ⊕ dvalue) := .inr1 (.inr1 (.inl1 e))

set_option linter.unusedSimpArgs false in
/-- **A memory intrinsic event** goes on with `handle_intrinsicM`'s result and memory. -/
theorem VRun_intr (ctx : CallE ~> CFGtop) {R : Type} (t : dtyp) (f : string) (args : List (dtyp × dvalue))
    (va : Option _) (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family)
    (hf : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic f = some fam)
    (hfam : MemFam fam)
    (k : exc ⊕ dvalue → CFGtop R) (s : FusedS) (σ' : state) (x : exc ⊕ dvalue)
    (h : memM_interp (E := MCFGEbot) (handle_intrinsicM (Intrinsic t f args va)) s.1 = Ret (σ', x)) :
    TauTo (VRun ctx (Vis (intrE (Intrinsic t f args va)) k) s) (VRun ctx (k x) (σ', s.2)) := by
  obtain ⟨m, rest⟩ := s
  simp only [VRun, intrE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
    interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    handle_intrinsics,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_intrinsic, on_mem, handle_intrinsic,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger]
  rcases hfam with rfl | rfl | rfl | rfl | rfl <;>
  simp only [Vellvm.Semantics.IntrinsicsDefinitions.named_intrinsic_semantics, hf,
    Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_semantics] <;>
  simp only [interp_vis, interp_state_vis, interp_state_tau, interp_tau, subevent, ReSum.resum, case_,
    interp_vellvm_h, fused_intrinsic, on_mem, handle_intrinsic, Vellvm.Semantics.Handlers.E_trigger,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger] <;>
  simp only at h <;> rw [h] <;> simp only [bind_ret_l] <;> exact .tau (.tau (.tau (.refl _)))

set_option linter.unusedSimpArgs false in
/-- **A memory intrinsic event** whose handler raises undefined behaviour is that undefined
behaviour. -/
theorem VRun_intr_ub (ctx : CallE ~> CFGtop) {R : Type} (t : dtyp) (f : string) (args : List (dtyp × dvalue))
    (va : Option _) (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family)
    (hf : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic f = some fam)
    (hfam : MemFam fam)
    (k : exc ⊕ dvalue → CFGtop R) (s : FusedS) (msg : string)
    (h : memM_interp (E := MCFGEbot) (handle_intrinsicM (Intrinsic t f args va)) s.1 = raiseUB msg) :
    TauTo (VRun ctx (Vis (intrE (Intrinsic t f args va)) k) s) (raiseUB msg) := by
  obtain ⟨m, rest⟩ := s
  simp only [VRun, intrE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
    interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    handle_intrinsics,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_intrinsic, on_mem, handle_intrinsic,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger]
  rcases hfam with rfl | rfl | rfl | rfl | rfl <;>
  simp only [Vellvm.Semantics.IntrinsicsDefinitions.named_intrinsic_semantics, hf,
    Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_semantics] <;>
  simp only [interp_vis, interp_state_vis, interp_state_tau, interp_tau, subevent, ReSum.resum, case_,
    interp_vellvm_h, fused_intrinsic, on_mem, handle_intrinsic, Vellvm.Semantics.Handlers.E_trigger,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger] <;>
  simp only at h <;> rw [h] <;> exact .of_eq (bind_void _ _)

/-- A stack event whose handler, on the current frames, returns `x` and the frames `ls'`. -/
theorem VRun_stack (ctx : CallE ~> CFGtop) {R X : Type} (e : StackE X) (k : X → CFGtop R) (s : FusedS)
    (ls' : stack_frame × stack) (x : X) (h : handle_stack (E := MCFGEbot) e s.2.1 = Ret (ls', x)) :
    VRun ctx (Vis (stkE e) k) s = Tau (Tau (Tau (VRun ctx (k x) (s.1, (ls', s.2.2))))) := by
  obtain ⟨m, ls, g⟩ := s
  simp only [VRun, stkE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
    interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_stack, on_ls,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger]
  simp only at h
  simp only [h, ITree.pure_eq, ITree.bind_eq, bind_ret_l, ITree.stateT_bind_app, ITree.stateT_pure_app]

/-- A global-environment event, in `CFGEtop`. -/
def glE {X : Type} (e : GlobalE X) : CFGEtop X := .inr1 (.inr1 (.inr1 (.inl1 e)))
/-- The global environment of a state. -/
def globals (s : FusedS) : Vellvm.Semantics.Handlers.Global.global_env := s.2.2

/-- A global read of a bound global (as `lookup_id (ID_Global x)` = `gread x`, e.g. a call's
callee) returns its value and leaves the state unchanged. -/
theorem VRun_gread (ctx : CallE ~> CFGtop) {R : Type} (x : raw_id) (k : dvalue → CFGtop R) (s : FusedS)
    (v : dvalue) (h : Maps.lookup x (globals s) = some v) :
    VRun ctx (Vis (glE (GlobalRead x)) k) s = Tau (Tau (Tau (VRun ctx (k v) s))) := by
  obtain ⟨m, ls, g⟩ := s
  simp only [globals] at h
  simp only [VRun, glE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
    interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_global, on_genv,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger]
  simp only [Vellvm.Semantics.Handlers.handle_global_debug, Vellvm.Semantics.Handlers.handle_global, Vellvm.Semantics.Handlers.update_globals_ref, h, ITree.pure_eq, ITree.bind_eq,
    bind_ret_l, ITree.stateT_bind_app, ITree.stateT_pure_app]

/-- **A call's specification**: in state `s`, the call `c` (handled by `ctx`) returns `y` in state
`s'`, whatever the caller does next. -/
def CallSpec (ctx : CallE ~> CFGtop) (c : CallE (exc ⊕ dvalue)) (s : FusedS) (y : exc ⊕ dvalue)
    (s' : FusedS) : Prop :=
  ∀ {T : Type} (k : exc ⊕ dvalue → CFGtop T), TauTo (VRun ctx (ITree.bind (ctx c) k) s) (VRun ctx (k y) s')

/-- A **runner** of `CFGtop R` trees from a state: the interpreters of `interp_mcfg` below a call
handler `ctx` (`VRunner`), possibly around a context such as a function body's `run_exc` and the
rest of the caller (`excRunner`). The instruction and block lemmas below hold for any runner: they
use only these laws. -/
structure Runner (R O : Type) where
  run : CFGtop R → FusedS → MCFGbot O
  tau : ∀ (t : CFGtop R) (s : FusedS), run (Tau t) s = Tau (run t s)
  read : ∀ (x : raw_id) (k : dvalue → CFGtop R) (s : FusedS) (v : dvalue),
    Maps.lookup x (locals s) = some v → TauTo (run (Vis (lrE x) k) s) (run (k v) s)
  write : ∀ (x : raw_id) (v : dvalue) (k : Unit → CFGtop R) (s : FusedS),
    TauTo (run (Vis (lwE x v) k) s) (run (k ()) (withLocals s (Maps.add x v (locals s))))
  /-- A read of a bound global goes on with its value. -/
  gread : ∀ (x : raw_id) (k : dvalue → CFGtop R) (s : FusedS) (v : dvalue),
    Maps.lookup x (globals s) = some v → TauTo (run (Vis (glE (GlobalRead x)) k) s) (run (k v) s)
  ub : ∀ (m : string) (s : FusedS), run (raiseUB m) s = raiseUB m
  /-- The call handler. -/
  ctx : CallE ~> CFGtop
  /-- A call event goes on with the call's result, as its specification says. -/
  call : ∀ (c : CallE (exc ⊕ dvalue)) (k : exc ⊕ dvalue → CFGtop R) (s : FusedS) (y : exc ⊕ dvalue)
    (s' : FusedS), CallSpec ctx c s y s' → TauTo (run (Vis (.inl1 c) k) s) (run (k y) s')
  /-- A memory event goes on with its handler's result. -/
  mem : ∀ {X : Type} (e : MemoryE X) (k : X → CFGtop R) (s : FusedS) (σ' : state) (x : X),
    memM_interp (E := MCFGEbot) (handle_memoryM e) s.1 = Ret (σ', x) →
    TauTo (run (Vis (memE e) k) s) (run (k x) (σ', s.2))
  /-- A memory intrinsic event (`MemFam`: `llvm.memcpy`/`memmove`/`memset`, `malloc`, `free`) goes on
  with `handle_intrinsicM`'s result. -/
  intr : ∀ (t : dtyp) (f : string) (args : List (dtyp × dvalue)) (va : Option _)
    (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family),
    Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic f = some fam → MemFam fam →
    ∀ (k : exc ⊕ dvalue → CFGtop R) (s : FusedS) (σ' : state) (x : exc ⊕ dvalue),
    memM_interp (E := MCFGEbot) (handle_intrinsicM (Intrinsic t f args va)) s.1 = Ret (σ', x) →
    TauTo (run (Vis (intrE (Intrinsic t f args va)) k) s) (run (k x) (σ', s.2))
  /-- A stack event goes on with its handler's result. -/
  stack : ∀ {X : Type} (e : StackE X) (k : X → CFGtop R) (s : FusedS) (ls' : stack_frame × stack) (x : X),
    handle_stack (E := MCFGEbot) e s.2.1 = Ret (ls', x) →
    TauTo (run (Vis (stkE e) k) s) (run (k x) (s.1, (ls', s.2.2)))

theorem VRun_tau (ctx : CallE ~> CFGtop) {R : Type} (t : CFGtop R) (s : FusedS) :
    VRun ctx (Tau t) s = Tau (VRun ctx t s) := by
  simp only [VRun, interp_mcfg, interp_intrinsics, interp_mrec_tau, interp_tau, interp_state_tau]

/-- A call event is its handler's tree, one `Tau` later. -/
theorem VRun_call_event (ctx : CallE ~> CFGtop) {R : Type} (c : CallE (exc ⊕ dvalue))
    (k : exc ⊕ dvalue → CFGtop R) (s : FusedS) :
    VRun ctx (Vis (.inl1 c) k) s = Tau (VRun ctx (ITree.bind (ctx c) k) s) := by
  simp only [VRun, interp_mrec_vis_inl, interp_mcfg, interp_intrinsics, interp_tau, interp_state_tau]

/-- The runner `VRun ctx`. -/
def VRunner (ctx : CallE ~> CFGtop) (R : Type) : Runner R (FusedS × R) where
  run := VRun ctx
  tau := VRun_tau ctx
  read x k s v h := by rw [VRun_read ctx x k s v h]; exact .tau (.tau (.tau (.refl _)))
  write x v k s := by rw [VRun_write]; exact .tau (.tau (.tau (.refl _)))
  gread x k s v h := by rw [VRun_gread ctx x k s v h]; exact .tau (.tau (.tau (.refl _)))
  ub m s := VRun_raiseUB ctx m s
  ctx := ctx
  call c k s y s' h := by rw [VRun_call_event]; exact .tau (h k)
  mem e k s σ' x h := by rw [VRun_mem ctx e k s σ' x h]; exact .tau (.tau (.tau (.refl _)))
  intr t f args va fam hf hfam k s σ' x h := VRun_intr ctx t f args va fam hf hfam k s σ' x h
  stack e k s ls' x h := by rw [VRun_stack ctx e k s ls' x h]; exact .tau (.tau (.tau (.refl _)))

/-- **The memory-UB law** of a runner: a memory event whose handler raises undefined behaviour is
that undefined behaviour. A `Prop` over `Runner`, as `InstrFr.DrawLaw`, not a field: it does not
follow from `ctx = mcfg_ctx F`, which constrains only `call`
(`Whole/MemUbLawExamples.lean`, `not_memUbLaw_swap`). It holds for every runner `equiv_F3`
instantiates: `VRunner` (`memUbLaw_VRunner`, Vellvm's own `handle_memory`), and the compositions
`excRunner` (`MemUbLaw.exc`) and `bindRunner` (`MemUbLaw.bind`). -/
def MemUbLaw {R O : Type} (r : Runner R O) : Prop :=
  ∀ {X : Type} (e : MemoryE X) (k : X → CFGtop R) (s : FusedS) (msg : string),
    memM_interp (E := MCFGEbot) (handle_memoryM e) s.1 = raiseUB msg →
    TauTo (r.run (Vis (memE e) k) s) (raiseUB msg)

/-- `VRunner` has the memory-UB law (`VRun_mem_ub`). -/
theorem memUbLaw_VRunner (ctx : CallE ~> CFGtop) (R : Type) : MemUbLaw (VRunner ctx R) :=
  fun e k s msg h => VRun_mem_ub ctx e k s msg h

/-- **The intrinsic-UB law** of a runner: a memory intrinsic event (`MemFam`:
`llvm.memcpy`/`memmove`/`memset`, `malloc`, `free`) whose handler `handle_intrinsicM` raises
undefined behaviour is that undefined behaviour. A `Prop` over `Runner`, as `MemUbLaw`:
`ctx = mcfg_ctx F` does not imply it (`Whole/IntrUbLawExamples.lean`, `not_intrUbLaw_swap`).
It holds for `VRunner` (`intrUbLaw_VRunner`, from `VRun_intr_ub`) and is kept by `excRunner`
(`IntrUbLaw.exc`) and `bindRunner` (`IntrUbLaw.bind`). -/
def IntrUbLaw {R O : Type} (r : Runner R O) : Prop :=
  ∀ (t : dtyp) (f : string) (args : List (dtyp × dvalue)) (va : Option _)
    (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family),
    Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic f = some fam → MemFam fam →
    ∀ (k : exc ⊕ dvalue → CFGtop R) (s : FusedS) (msg : string),
    memM_interp (E := MCFGEbot) (handle_intrinsicM (Intrinsic t f args va)) s.1 = raiseUB msg →
    TauTo (r.run (Vis (intrE (Intrinsic t f args va)) k) s) (raiseUB msg)

/-- `VRunner` has the intrinsic-UB law (`VRun_intr_ub`). -/
theorem intrUbLaw_VRunner (ctx : CallE ~> CFGtop) (R : Type) : IntrUbLaw (VRunner ctx R) :=
  fun t f args va fam hf hfam k s msg h => VRun_intr_ub ctx t f args va fam hf hfam k s msg h

theorem VRun_EOU_ret {T U O : Type} (r : Runner U O) (v : T) (k : T → CFGtop U) (s : FusedS) :
    r.run (ITree.bind (EOU_to_itree (raise_ret v)) k) s = r.run (k v) s := by
  simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l]

theorem VRun_EOU_ub {T U O : Type} (r : Runner U O) (m : string) (k : T → CFGtop U) (s : FusedS) :
    r.run (ITree.bind (EOU_to_itree (raise_ub m)) k) s = raiseUB m := by
  have : (ITree.bind (EOU_to_itree (raise_ub m)) k : CFGtop U) = raiseUB m := bind_void _ _
  rw [this, r.ub]

/-! ## Atoms -/

/-- The value of an F0 atom operand, at the expected type, in the local environment `l`. -/
def atomVal (l : local_env) : Option dtyp → exp dtyp → Option dvalue
  | _, EXP_Ident (ID_Local x) => Maps.lookup x l
  | some dt, EXP_Integer n =>
      match denote_int_syntax_as_int dt n with
      | raise_ret v => some v
      | _ => none
  | _, EXP_Bool true => some (DVALUE_Base (DVALUE_I 1 Vellvm.Semantics.VellvmIntegers.one))
  | _, EXP_Bool false => some (DVALUE_Base (DVALUE_I 1 Vellvm.Semantics.VellvmIntegers.zero))
  | some dt, EXP_Undef => some (poison_of_dtyp dt)
  | some dt, EXP_Poison => some (poison_of_dtyp dt)
  | _, _ => none

theorem denote_exp'_local (t : Option dtyp) (x : raw_id) : denote_exp' t (EXP_Ident (ID_Local x)) = Vis (lrE x) Ret := by
  simp only [denote_exp', denote_exp, lookup_id, withCall, lread, ITree.trigger, translate_vis, translate_ret, subevent, ReSum.resum]; rfl

theorem denote_exp'_int (dt : dtyp) (n : int_syntax) :
    denote_exp' (some dt) (EXP_Integer n) = EOU_to_itree (denote_int_syntax_as_int dt n) := by
  simp only [denote_exp', denote_exp]; exact withCall_EOU _

theorem denote_exp'_true (t : Option dtyp) :
    denote_exp' t (EXP_Bool true) = Ret (DVALUE_Base (DVALUE_I 1 Vellvm.Semantics.VellvmIntegers.one)) := by
  simp only [denote_exp', denote_exp, withCall, ITree.pure_eq, translate_ret]

theorem denote_exp'_false (t : Option dtyp) :
    denote_exp' t (EXP_Bool false) = Ret (DVALUE_Base (DVALUE_I 1 Vellvm.Semantics.VellvmIntegers.zero)) := by
  simp only [denote_exp', denote_exp, withCall, ITree.pure_eq, translate_ret]

/-- `undef` (like `poison`) is Vellvm's `poison_of_dtyp`: this is `denote_exp`'s own behaviour,
not a choice made here. The LLVM2Lean side (Sim-L, `Equiv/Sim/LRun.lean`) must relate its `undef`
operand to this value through the same value relation, or the difference is an entry. -/
theorem denote_exp'_undef (dt : dtyp) : denote_exp' (some dt) EXP_Undef = Ret (poison_of_dtyp dt) := by
  simp only [denote_exp', denote_exp, withCall, ITree.pure_eq, translate_ret]

theorem denote_exp'_poison (dt : dtyp) : denote_exp' (some dt) EXP_Poison = Ret (poison_of_dtyp dt) := by
  simp only [denote_exp', denote_exp, withCall, ITree.pure_eq, translate_ret]

/-- **An atom operand evaluates to its value** (`atomVal`), after finitely many `Tau`s, with the
state unchanged. -/
theorem VRun_atom {R O : Type} (r : Runner R O) (t : Option dtyp) (e : exp dtyp) (k : dvalue → CFGtop R)
    (s : FusedS) (v : dvalue) (h : atomVal (locals s) t e = some v) :
    TauTo (r.run (ITree.bind (denote_exp' t e) k) s) (r.run (k v) s) := by
  unfold atomVal at h
  split at h
  · rw [denote_exp'_local, bind_vis]
    refine (r.read _ _ s v h).trans (.of_eq ?_)
    simp only [bind_ret_l]
  · rename_i dt n
    rw [denote_exp'_int]
    split at h
    · rename_i w hw; cases h; rw [hw, VRun_EOU_ret]; exact .refl _
    all_goals cases h
  all_goals first
    | (cases h; rw [denote_exp'_true, bind_ret_l]; exact .refl _)
    | (cases h; rw [denote_exp'_false, bind_ret_l]; exact .refl _)
    | (cases h; rw [denote_exp'_undef, bind_ret_l]; exact .refl _)
    | (cases h; rw [denote_exp'_poison, bind_ret_l]; exact .refl _)
    | cases h


/-! ## Instructions -/

theorem lwrite_eq (x : raw_id) (v : dvalue) : (lwrite x v : CFGtop Unit) = Vis (lwE x v) Ret := rfl

theorem withCall_bind {T U : Type} (t : MCFGtop T) (k : T → MCFGtop U) :
    (withCall (ITree.bind t k) : CFGtop U) = ITree.bind (withCall t) (fun x => withCall (k x)) :=
  translate_bind _ _ _

theorem withCall_EOU' {T : Type} (r : EOU T) : (withCall (EOU_to_itree r : MCFGtop T) : CFGtop T) = EOU_to_itree r :=
  withCall_EOU r

theorem denote_instr_op (id : raw_id) (op : exp dtyp) (md : List (metadata dtyp)) (va : Option _) :
    denote_instr ((IId id, INSTR_Op op), md) va =
      ITree.bind (denote_exp' none op) (fun uv => ITree.bind (lwrite id uv) (fun _ => Ret ())) := by
  simp only [denote_instr, ITree.bind_eq, ITree.pure_eq]

theorem denote_exp'_ibinop (iop : ibinop) (dt : dtyp) (a b : exp dtyp) :
    denote_exp' none (OP_IBinop iop dt a b) =
      ITree.bind (denote_exp' (some dt) a) (fun v1 => ITree.bind (denote_exp' (some dt) b) (fun v2 =>
        EOU_to_itree (eval_iop iop dt v1 v2))) := by
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, withCall_EOU]


theorem denote_exp'_icmp (ss : Bool) (c : icmp) (dt : dtyp) (a b : exp dtyp) :
    denote_exp' none (OP_ICmp ss c dt a b) =
      ITree.bind (denote_exp' (some dt) a) (fun v1 => ITree.bind (denote_exp' (some dt) b) (fun v2 =>
        EOU_to_itree (Vellvm.Semantics.Operations.Compare.eval_icmp ss c dt v1 v2))) := by
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, withCall_EOU]

theorem denote_exp'_conv (c : pure_conversion) (dt dt' : dtyp) (a : exp dtyp) :
    denote_exp' none (OP_Conversion (CONV_Pure c) dt a dt') =
      ITree.bind (denote_exp' (some dt) a) (fun v =>
        EOU_to_itree (Vellvm.Semantics.Operations.Conversion.convert_pure c dt v dt')) := by
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, Vellvm.Semantics.Operations.Conversion.convert, withCall_EOU]

theorem denote_exp'_select (fm : List fast_math) (dt dt1 dt2 : dtyp) (c a b : exp dtyp) :
    denote_exp' none (OP_Select fm (dt, c) (dt1, a) (dt2, b)) =
      ITree.bind (denote_exp' (some dt) c) (fun vc => ITree.bind (denote_exp' (some dt1) a) (fun v1 =>
        ITree.bind (denote_exp' (some dt2) b) (fun v2 =>
        EOU_to_itree (Vellvm.Semantics.Operations.Select.eval_select vc dt1 v1 v2)))) := by
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, withCall_EOU]

/-- The result of an F0 pure operation whose operands are atoms, in the local environment `l`:
the `EOU` value of `eval_iop`/`eval_icmp`/`convert_pure`/`eval_select` on the operands' values
(`none` when an operand is not an atom with a value, or for an operation outside F0). -/
def opVal (l : local_env) : exp dtyp → Option (EOU dvalue)
  | OP_IBinop iop dt a b => do
      let v1 ← atomVal l (some dt) a
      let v2 ← atomVal l (some dt) b
      pure (eval_iop iop dt v1 v2)
  | OP_ICmp ss c dt a b => do
      let v1 ← atomVal l (some dt) a
      let v2 ← atomVal l (some dt) b
      pure (Vellvm.Semantics.Operations.Compare.eval_icmp ss c dt v1 v2)
  | OP_Conversion (CONV_Pure c) dt a dt' => do
      let v ← atomVal l (some dt) a
      pure (Vellvm.Semantics.Operations.Conversion.convert_pure c dt v dt')
  | OP_Select _ (dt, c) (dt1, a) (dt2, b) => do
      let vc ← atomVal l (some dt) c
      let v1 ← atomVal l (some dt1) a
      let v2 ← atomVal l (some dt2) b
      pure (Vellvm.Semantics.Operations.Select.eval_select vc dt1 v1 v2)
  | _ => none

/-- **An F0 operation evaluates its atom operands, then is its `EOU` result** (`opVal`), after
finitely many `Tau`s, with the state unchanged. -/
theorem VRun_op {R O : Type} (r : Runner R O) (op : exp dtyp) (k : dvalue → CFGtop R)
    (s : FusedS) (res : EOU dvalue) (h : opVal (locals s) op = some res) :
    TauTo (r.run (ITree.bind (denote_exp' none op) k) s) (r.run (ITree.bind (EOU_to_itree res) k) s) := by
  unfold opVal at h
  split at h
  · rename_i iop dt a b
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v1, h1, v2, h2, rfl⟩ := h
    rw [denote_exp'_ibinop, bind_bind]
    refine (VRun_atom r _ _ _ s v1 h1).trans ?_
    rw [bind_bind]
    exact VRun_atom r _ _ _ s v2 h2
  · rename_i ss c dt a b
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v1, h1, v2, h2, rfl⟩ := h
    rw [denote_exp'_icmp, bind_bind]
    refine (VRun_atom r _ _ _ s v1 h1).trans ?_
    rw [bind_bind]
    exact VRun_atom r _ _ _ s v2 h2
  · rename_i c dt a dt'
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, h1, rfl⟩ := h
    rw [denote_exp'_conv, bind_bind]
    exact VRun_atom r _ _ _ s v h1
  · rename_i fm dt c dt1 a dt2 b
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨vc, hc, v1, h1, v2, h2, rfl⟩ := h
    rw [denote_exp'_select, bind_bind]
    refine (VRun_atom r _ _ _ s vc hc).trans ?_
    rw [bind_bind]
    refine (VRun_atom r _ _ _ s v1 h1).trans ?_
    rw [bind_bind]
    exact VRun_atom r _ _ _ s v2 h2
  · cases h

/-- **An F0 instruction `%id = op` whose result is a value writes it to the local environment.** -/
theorem VRun_instr_op {R O : Type} (r : Runner R O) (id : raw_id) (op : exp dtyp)
    (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R) (s : FusedS) (v : dvalue)
    (h : opVal (locals s) op = some (raise_ret v)) :
    TauTo (r.run (ITree.bind (denote_instr ((IId id, INSTR_Op op), md) va) k) s)
      (r.run (k ()) (withLocals s (Maps.add id v (locals s)))) := by
  rw [denote_instr_op, bind_bind]
  refine (VRun_op r op _ s _ h).trans ?_
  rw [VRun_EOU_ret, bind_bind, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

/-- **An F0 instruction whose result is undefined behaviour is undefined behaviour.** -/
theorem VRun_instr_op_ub {R O : Type} (r : Runner R O) (id : raw_id) (op : exp dtyp)
    (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R) (s : FusedS) (m : string)
    (h : opVal (locals s) op = some (raise_ub m)) :
    TauTo (r.run (ITree.bind (denote_instr ((IId id, INSTR_Op op), md) va) k) s) (raiseUB m) := by
  rw [denote_instr_op, bind_bind]
  refine (VRun_op r op _ s _ h).trans ?_
  rw [VRun_EOU_ub]; exact .refl _


/-! ## Code -/

/-- The local environment after an F0 operation `%id = op` whose result is a value (`none` if
the instruction is not such an operation, or its result is not a value). -/
def instrLocals (l : local_env) : (instr_id × instr dtyp) × List (metadata dtyp) → Option local_env
  | ((IId id, INSTR_Op op), _) =>
      match opVal l op with
      | some (raise_ret v) => some (Maps.add id v l)
      | _ => none
  | _ => none

/-- The local environment after a list of such instructions. -/
def codeLocals (l : local_env) : code dtyp → Option local_env
  | [] => some l
  | i :: c => (instrLocals l i).bind (fun l' => codeLocals l' c)

theorem VRun_instr {R O : Type} (r : Runner R O) (i : (instr_id × instr dtyp) × List (metadata dtyp))
    (va : Option _) (k : Unit → CFGtop R) (s : FusedS) (l' : local_env) (h : instrLocals (locals s) i = some l') :
    TauTo (r.run (ITree.bind (denote_instr i va) k) s) (r.run (k ()) (withLocals s l')) := by
  unfold instrLocals at h
  split at h
  · rename_i id op md
    split at h
    · rename_i v hv
      cases h
      exact VRun_instr_op r id op md va k s v hv
    · cases h
  · cases h

/-- **A block's code of F0 operations writes their values, one after the other.** -/
theorem VRun_code {R O : Type} (r : Runner R O) (c : code dtyp) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (l' : local_env) (h : codeLocals (locals s) c = some l') :
    TauTo (r.run (ITree.bind (denote_code c va) k) s) (r.run (k ()) (withLocals s l')) := by
  induction c generalizing s with
  | nil => cases h; rw [denote_code_nil, bind_ret_l]; exact .refl _
  | cons i c ih =>
    simp only [codeLocals, Option.bind_eq_some_iff] at h
    obtain ⟨l₁, h₁, h₂⟩ := h
    rw [denote_code_cons, bind_bind]
    refine (VRun_instr r i va _ s l₁ h₁).trans ?_
    have := ih (withLocals s l₁) (by simpa using h₂)
    simpa using this

/-! ## Phis -/

/-- The values of a block's phis on entry from `f`: each phi's operand for `f`, an atom, in the
local environment `l` (all read before any is written). -/
def phiVals (l : local_env) (f : block_id) : List ((local_id × phi dtyp) × List (metadata dtyp)) →
    Option (List (local_id × dvalue))
  | [] => some []
  | ((id, Phi _ dt args), _) :: ps =>
      match Vellvm.Utils.Assoc.assoc f args with
      | some op =>
          match atomVal l (some dt) op, phiVals l f ps with
          | some v, some vs => some ((id, v) :: vs)
          | _, _ => none
      | none => none

/-- The local environment after the phis' writes, in order. -/
def addAll (l : local_env) (vs : List (local_id × dvalue)) : local_env :=
  vs.foldl (fun l p => Maps.add p.1 p.2 l) l

theorem VRun_phis_read {R O : Type} (r : Runner R O) (f : block_id)
    (ps : List ((local_id × phi dtyp) × List (metadata dtyp))) (k : List (local_id × dvalue) → CFGtop R)
    (s : FusedS) (vs : List (local_id × dvalue)) (h : phiVals (locals s) f ps = some vs) :
    TauTo (r.run (ITree.bind (map_monad (denote_phi f) ps) k) s) (r.run (k vs) s) := by
  induction ps generalizing vs k with
  | nil => cases h; simp only [map_monad, ITree.pure_eq, bind_ret_l]; exact .refl _
  | cons p ps ih =>
    obtain ⟨⟨id, ⟨fm, dt, args⟩⟩, md⟩ := p
    unfold phiVals at h
    split at h
    · rename_i op hop
      split at h
      · rename_i v vs' hv hvs
        cases h
        simp only [map_monad, denote_phi, hop, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
        refine (VRun_atom r _ _ _ s v hv).trans ?_
        exact ih _ vs' hvs
      · cases h
    · cases h

theorem VRun_phis_write {R O : Type} (r : Runner R O) (vs : List (local_id × dvalue)) (k : CFGtop R)
    (s : FusedS) :
    TauTo (r.run (ITree.bind (map_monad (fun (p : local_id × dvalue) => (lwrite p.1 p.2 : CFGtop Unit)) vs) (fun _ => k)) s)
      (r.run k (withLocals s (addAll (locals s) vs))) := by
  induction vs generalizing s with
  | nil => simp only [map_monad, ITree.pure_eq, bind_ret_l, addAll, List.foldl]; exact .refl _
  | cons p vs ih =>
    simp only [map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l, lwrite_eq, bind_vis]
    refine (r.write _ _ _ s).trans ?_
    have := ih (withLocals s (Maps.add p.1 p.2 (locals s)))
    simp only [addAll, List.foldl, withLocals_withLocals, locals_withLocals] at this ⊢
    exact this

/-- **A block's phis, on entry from `f`, read their operands for `f`, then write them.** -/
theorem VRun_phis {R O : Type} (r : Runner R O) (f : block_id)
    (ps : List ((local_id × phi dtyp) × List (metadata dtyp))) (k : Unit → CFGtop R)
    (s : FusedS) (vs : List (local_id × dvalue)) (h : phiVals (locals s) f ps = some vs) :
    TauTo (r.run (ITree.bind (denote_phis f ps) k) s)
      (r.run (k ()) (withLocals s (addAll (locals s) vs))) := by
  simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  refine (VRun_phis_read r f ps _ s vs h).trans ?_
  exact VRun_phis_write r vs (k ()) s


/-! ## Terminators -/

theorem TauTo_raiseUB_bind {R T O : Type} (r : Runner R O) (m : string) (k : T → CFGtop R) (s : FusedS) :
    r.run (ITree.bind (raiseUB m : CFGtop T) k) s = raiseUB m := by
  rw [show (ITree.bind (raiseUB m : CFGtop T) k) = raiseUB m from bind_void _ _, r.ub]

/-- `ret ty op`: the function returns the operand's value. -/
theorem VRun_term_ret {R O : Type} (r : Runner R O) (iid : instr_id) (dt : dtyp) (op : exp dtyp)
    (md : List (metadata dtyp)) (k : block_id ⊕ dvalue → CFGtop R) (s : FusedS) (v : dvalue)
    (h : atomVal (locals s) (some dt) op = some v) :
    TauTo (r.run (ITree.bind (denote_terminator ((iid, TERM_Ret (dt, op)), md)) k) s) (r.run (k (.inr v)) s) := by
  simp only [denote_terminator, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  exact VRun_atom r _ _ _ s v h

/-- `ret void`. -/
theorem VRun_term_ret_void {R O : Type} (r : Runner R O) (iid : instr_id) (md : List (metadata dtyp))
    (k : block_id ⊕ dvalue → CFGtop R) (s : FusedS) :
    r.run (ITree.bind (denote_terminator ((iid, TERM_Ret_void), md)) k) s = r.run (k (.inr Vellvm.Semantics.Denotation.NONE)) s := by
  simp only [denote_terminator, ITree.pure_eq, bind_ret_l]

/-- `br label %b`: jump to `b`. -/
theorem VRun_term_br1 {R O : Type} (r : Runner R O) (iid : instr_id) (b : block_id) (md : List (metadata dtyp))
    (k : block_id ⊕ dvalue → CFGtop R) (s : FusedS) :
    r.run (ITree.bind (denote_terminator ((iid, TERM_Br_1 b), md)) k) s = r.run (k (.inl b)) s := by
  simp only [denote_terminator, ITree.pure_eq, bind_ret_l]

/-- `br i1 %c, label %b1, label %b2` on a condition with an `i1` value: jump to `b1` if it is
`1`, to `b2` otherwise. -/
theorem VRun_term_br {R O : Type} (r : Runner R O) (iid : instr_id) (dt : dtyp) (op : exp dtyp)
    (b1 b2 : block_id) (md : List (metadata dtyp)) (k : block_id ⊕ dvalue → CFGtop R) (s : FusedS)
    (c : Vellvm.Numeric.Integers.bit_int 1)
    (h : atomVal (locals s) (some dt) op = some (DVALUE_Base (DVALUE_I 1 c))) :
    TauTo (r.run (ITree.bind (denote_terminator ((iid, TERM_Br (dt, op) b1 b2), md)) k) s)
      (r.run (k (.inl (if Vellvm.Semantics.VellvmIntegers.equ c Vellvm.Semantics.VellvmIntegers.one then b1 else b2))) s) := by
  simp only [denote_terminator, ITree.bind_eq, bind_bind]
  refine (VRun_atom r _ _ _ s _ h).trans (.of_eq ?_)
  show r.run (ITree.bind (if Vellvm.Semantics.VellvmIntegers.equ c Vellvm.Semantics.VellvmIntegers.one = true
    then pure (Sum.inl b1) else pure (Sum.inl b2)) k) s = _
  split <;> simp only [ITree.pure_eq, bind_ret_l]

/-- `br` on a poison condition is undefined behaviour. -/
theorem VRun_term_br_poison {R O : Type} (r : Runner R O) (iid : instr_id) (dt : dtyp) (op : exp dtyp)
    (b1 b2 : block_id) (md : List (metadata dtyp)) (k : block_id ⊕ dvalue → CFGtop R) (s : FusedS)
    (h : atomVal (locals s) (some dt) op = some (DVALUE_Base DVALUE_Poison)) :
    ∃ m, TauTo (r.run (ITree.bind (denote_terminator ((iid, TERM_Br (dt, op) b1 b2), md)) k) s) (raiseUB m) := by
  simp only [denote_terminator, ITree.bind_eq, bind_bind]
  exact ⟨_, (VRun_atom r _ _ _ s _ h).trans (.of_eq (TauTo_raiseUB_bind r _ _ _))⟩

/-- The target of a `switch` on a selector value (`denote_terminator`'s `EOU` computation). -/
def switchTarget (v : dvalue) (dflt : block_id) (dests : List (tint_literal × block_id)) : EOU block_id := do
  let switches ← map_monad
    (fun ((TInt_Literal sz x, id) : tint_literal × block_id) => do
      let s ← coerce_integer_to_int (some sz) (Vellvm.Semantics.Attributes.denote_int_syntax x)
      pure (DVALUE_Base s, id))
    dests
  select_switch v dflt switches

/-- `switch` on a selector that is not poison: jump to its `switchTarget`. -/
theorem VRun_term_switch {R O : Type} (r : Runner R O) (iid : instr_id) (dt : dtyp) (op : exp dtyp)
    (dflt : block_id) (dests : List (tint_literal × block_id)) (md : List (metadata dtyp))
    (k : block_id ⊕ dvalue → CFGtop R) (s : FusedS) (v : dvalue) (b : block_id)
    (h : atomVal (locals s) (some dt) op = some v) (hp : dvalue_is_poison v = false)
    (hb : switchTarget v dflt dests = raise_ret b) :
    TauTo (r.run (ITree.bind (denote_terminator ((iid, TERM_Switch (dt, op) dflt dests), md)) k) s)
      (r.run (k (.inl b)) s) := by
  simp only [denote_terminator, ITree.bind_eq, bind_bind]
  refine (VRun_atom r _ _ _ s _ h).trans ?_
  simp only [hp, Bool.false_eq_true, ite_false, bind_bind]
  unfold switchTarget at hb
  rw [hb, VRun_EOU_ret]
  simp only [ITree.pure_eq, bind_ret_l]
  exact .refl _

/-- `switch` on poison is undefined behaviour. -/
theorem VRun_term_switch_poison {R O : Type} (r : Runner R O) (iid : instr_id) (dt : dtyp) (op : exp dtyp)
    (dflt : block_id) (dests : List (tint_literal × block_id)) (md : List (metadata dtyp))
    (k : block_id ⊕ dvalue → CFGtop R) (s : FusedS) (v : dvalue)
    (h : atomVal (locals s) (some dt) op = some v) (hp : dvalue_is_poison v = true) :
    ∃ m, TauTo (r.run (ITree.bind (denote_terminator ((iid, TERM_Switch (dt, op) dflt dests), md)) k) s)
      (raiseUB m) := by
  simp only [denote_terminator, ITree.bind_eq, bind_bind]
  have ha := VRun_atom r _ _ (fun x => ITree.bind (if dvalue_is_poison x = true then raiseUB
    (set_loc (Vellvm.Syntax.AstLib.get_file_info md) ++ Vellvm.Syntax.AstLib.location_error_string md ++
      string% ": Switching on poison.") else ITree.bind (EOU_to_itree (switchTarget x dflt dests))
      (fun bid => pure (Sum.inl bid))) k) s v h
  simp only [hp, ite_true] at ha
  exact ⟨_, ha.trans (.of_eq (TauTo_raiseUB_bind r _ _ _))⟩

/-- `unreachable` is undefined behaviour. -/
theorem VRun_term_unreachable {R O : Type} (r : Runner R O) (iid : instr_id) (md : List (metadata dtyp))
    (k : block_id ⊕ dvalue → CFGtop R) (s : FusedS) :
    ∃ m, r.run (ITree.bind (denote_terminator ((iid, TERM_Unreachable), md)) k) s = raiseUB m := by
  simp only [denote_terminator]
  exact ⟨_, TauTo_raiseUB_bind r _ _ _⟩

/-! ## Blocks -/

/-- **A block of F0 code entered from `f`**: its phis, then its code, leave the local environment
`l'`; what remains is its terminator. -/
theorem VRun_block {R O : Type} (r : Runner R O) (b : block dtyp) (f : block_id) (va : Option _)
    (k : block_id ⊕ dvalue → CFGtop R) (s : FusedS) (vs : List (local_id × dvalue)) (l' : local_env)
    (hφ : phiVals (locals s) f (blk_phis b) = some vs)
    (hc : codeLocals (addAll (locals s) vs) (blk_code b) = some l') :
    TauTo (r.run (ITree.bind (denote_block b f va) k) s)
      (r.run (ITree.bind (denote_terminator (blk_term b)) k) (withLocals s l')) := by
  rw [denote_block_eq, bind_bind]
  refine (VRun_phis r f _ _ s vs hφ).trans ?_
  rw [bind_bind]
  have := VRun_code r (blk_code b) va (fun _ => ITree.bind (denote_terminator (blk_term b)) k)
    (withLocals s (addAll (locals s) vs)) l' (by simpa using hc)
  simpa using this

end VRunSec
end Equiv.Sim.VInstr

namespace Equiv.Sim.VInstr
open Equiv
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory
/-- `Tau`s do not change Vellvm's observation of a finite run. -/
theorem ObsV_TauTo {t u : V.Tree} (h : TauTo t u) (o : Out) (e : End dvalue) :
    ObsV t (.fin o e) ↔ ObsV u (.fin o e) := by
  induction h with
  | refl => exact Iff.rfl
  | tau _ ih => rw [ObsV_Tau]; exact ih
end Equiv.Sim.VInstr
