import Equiv.Sim.VVarargs
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Attributes Vellvm.Syntax.CFG Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp Equiv.Sim
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Provenance Vellvm.Utils.IntMaps

/-!
# The library-call law of a runner

`Runner` has laws for the events a block runs in place: local and global reads, memory, stack,
memory intrinsics. Its `call` law covers only calls that return without an event between
(`CallSpec`). `puts` and `putchar` are library functions bound in `F` (`mcfg_ctx`) whose trees emit
one `IO_stdout` event. Nothing in `Runner` says that a runner shows that event: a runner that
renames `IO_stdout` keeps every field's law. `GlueF4.LibStep` therefore quantifies over runners
with this law, as `StepF3G`'s UB alternative does with `MemUbLaw`/`IntrUbLaw`.

* `CallOutSpec ctx c s bs y s'`: the call `c`, handled by `ctx` from `s`, emits `IO_stdout bs` and
  then returns `y` in `s'`, whatever the caller does next.
* `LibCallLaw r`: a call event with that specification is that event, then the caller's
  continuation at `y`, `s'`.
* The runners the glue instantiates have the law: `VRunner` (`libCallLaw_VRunner`, from
  `VRun_call_event`), `excRunner` (`LibCallLaw.exc`) and `bindRunner` (`LibCallLaw.bind`).
* `VRun_out`: `VRun` shows an `IO_stdout` event and goes on in the same state, three `Tau`s later.
-/

namespace Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- An `IO_stdout` event, in `CFGEtop` (`io_stdout bs = Vis (outE bs) Ret`). -/
def outE (bs : List Vellvm.Semantics.VellvmIntegers.int8) : CFGEtop Unit := .inr1 (.inl1 (IO_stdout bs))

theorem io_stdout_eq (bs : List Vellvm.Semantics.VellvmIntegers.int8) :
    (io_stdout bs : CFGtop Unit) = Vis (outE bs) Ret := rfl

/-- **An `IO_stdout` event under `VRun`** is that event of `MCFGbot`, then the continuation in the
same state. -/
theorem VRun_out (ctx : CallE ~> CFGtop) {R : Type} (bs : List Vellvm.Semantics.VellvmIntegers.int8)
    (k : Unit → CFGtop R) (s : FusedS) :
    VRun ctx (Vis (outE bs) k) s =
      Vis (.inl1 (IO_stdout bs)) (fun x => Tau (Tau (Tau (VRun ctx (k x) s)))) := by
  obtain ⟨m, ls, g⟩ := s
  simp only [VRun, outE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
    interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    interp_vellvm_h, ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, unfold_trigger,
    Vellvm.Semantics.Handlers.E_trigger, fused_trigger]

/-- **A library call's specification**: in state `s`, the call `c` (handled by `ctx`) emits
`IO_stdout bs`, then returns `y` in state `s'`, whatever the caller does next. -/
def CallOutSpec (ctx : CallE ~> CFGtop) (c : CallE (exc ⊕ dvalue)) (s : FusedS)
    (bs : List Vellvm.Semantics.VellvmIntegers.int8) (y : exc ⊕ dvalue) (s' : FusedS) : Prop :=
  ∀ {T : Type} (k : exc ⊕ dvalue → CFGtop T), ∃ k' : Unit → MCFGbot (FusedS × T),
    TauTo (VRun ctx (ITree.bind (ctx c) k) s) (Vis (.inl1 (IO_stdout bs)) k') ∧
    TauTo (k' ()) (VRun ctx (k y) s')

/-- **The library-call law** of a runner: a call event whose handler emits `IO_stdout bs` and
returns `y` in `s'` (`CallOutSpec`) is that event, then the caller's continuation. A `Prop` over
`Runner`, as `MemUbLaw`: `ctx = mcfg_ctx F` does not imply it. -/
def LibCallLaw {R O : Type} (r : Runner R O) : Prop :=
  ∀ (c : CallE (exc ⊕ dvalue)) (k : exc ⊕ dvalue → CFGtop R) (s : FusedS)
    (bs : List Vellvm.Semantics.VellvmIntegers.int8) (y : exc ⊕ dvalue) (s' : FusedS),
    CallOutSpec r.ctx c s bs y s' →
    ∃ k' : Unit → MCFGbot O,
      TauTo (r.run (Vis (.inl1 c) k) s) (Vis (.inl1 (IO_stdout bs)) k') ∧ TauTo (k' ()) (r.run (k y) s')

/-- `VRunner` has the library-call law (`VRun_call_event`). -/
theorem libCallLaw_VRunner (ctx : CallE ~> CFGtop) (R : Type) : LibCallLaw (VRunner ctx R) := by
  intro c k s bs y s' h
  obtain ⟨k', h1, h2⟩ := h k
  refine ⟨k', ?_, h2⟩
  show TauTo (VRun ctx (Vis (.inl1 c) k) s) _
  rw [VRun_call_event]; exact .tau h1

/-- **`excRunner` keeps the library-call law.** -/
theorem LibCallLaw.exc {R O A : Type} {r : Runner R O} (h : LibCallLaw r) (K : exc ⊕ A → CFGtop R) :
    LibCallLaw (excRunner r K) := by
  intro c k s bs y s' hc
  obtain ⟨k', h1, h2⟩ := h c (fun y => Tau (ITree.bind (run_exc (k y)) K)) s bs y s' hc
  refine ⟨k', ?_, ?_⟩
  · show TauTo (r.run (ITree.bind (run_exc (Vis (.inl1 c) k)) K) s) _
    rw [run_exc_vis]
    simp only [exc_of_event, bind_vis, bind_tau]
    exact h1
  · refine h2.trans ?_
    show TauTo (r.run (Tau (ITree.bind (run_exc (k y)) K)) s') (r.run (ITree.bind (run_exc (k y)) K) s')
    rw [r.tau]; exact .tau (.refl _)

/-- **`bindRunner` keeps the library-call law.** -/
theorem LibCallLaw.bind {R O O' : Type} {r : Runner R O} (h : LibCallLaw r) (K : O → MCFGbot O') :
    LibCallLaw (bindRunner r K) := by
  intro c k s bs y s' hc
  obtain ⟨k', h1, h2⟩ := h c k s bs y s' hc
  refine ⟨fun x => ITree.bind (k' x) K, ?_, TauTo.bind_left h2 K⟩
  have := TauTo.bind_left h1 K
  rw [bind_vis] at this
  exact this

/-- **A call whose handler raises undefined behaviour**: Vellvm's run of the call
event's handler `ctx c` from `s` reaches `raiseUB msg`, under every continuation. This is the case of
a library body that is UB (`puts` reading past its string's object, `putchar` of `poison`). -/
def CallUbSpec (ctx : CallE ~> CFGtop) (c : CallE (exc ⊕ dvalue)) (s : FusedS) (msg : string) :
    Prop :=
  ∀ {T : Type} (k : exc ⊕ dvalue → CFGtop T), TauTo (VRun ctx (ITree.bind (ctx c) k) s) (raiseUB msg)

/-- **The call-UB law** of a runner: a call event whose handler raises undefined behaviour
(`CallUbSpec`) is that undefined behaviour. A `Prop` over `Runner`, as `MemUbLaw`/`LibCallLaw`:
`ctx = mcfg_ctx F` constrains only returning calls (`Runner.call`), so it does not imply it. -/
def CallUbLaw {R O : Type} (r : Runner R O) : Prop :=
  ∀ (c : CallE (exc ⊕ dvalue)) (k : exc ⊕ dvalue → CFGtop R) (s : FusedS) (msg : string),
    CallUbSpec r.ctx c s msg → TauTo (r.run (Vis (.inl1 c) k) s) (raiseUB msg)

/-- `VRunner` has the call-UB law (`VRun_call_event`). -/
theorem callUbLaw_VRunner (ctx : CallE ~> CFGtop) (R : Type) : CallUbLaw (VRunner ctx R) := by
  intro c k s msg h
  show TauTo (VRun ctx (Vis (.inl1 c) k) s) _
  rw [VRun_call_event]; exact .tau (h k)

/-- **`excRunner` keeps the call-UB law.** -/
theorem CallUbLaw.exc {R O A : Type} {r : Runner R O} (h : CallUbLaw r) (K : exc ⊕ A → CFGtop R) :
    CallUbLaw (excRunner r K) := by
  intro c k s msg hc
  have h1 := h c (fun y => Tau (ITree.bind (run_exc (k y)) K)) s msg hc
  show TauTo (r.run (ITree.bind (run_exc (Vis (.inl1 c) k)) K) s) _
  rw [run_exc_vis]
  simp only [exc_of_event, bind_vis, bind_tau]
  exact h1

/-- **`bindRunner` keeps the call-UB law**: `raiseUB` absorbs `K`. -/
theorem CallUbLaw.bind {R O O' : Type} {r : Runner R O} (h : CallUbLaw r) (K : O → MCFGbot O') :
    CallUbLaw (bindRunner r K) := by
  intro c k s msg hc
  exact (TauTo.bind_left (h c k s msg hc) K).trans (.of_eq (bind_void _ _))

end Equiv.Sim.VInstr

namespace Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **A call that reaches an `IO_stdout` event and then returns** meets its library-call
specification: the event is `VRun_out`'s, and the return follows it in the same state. -/
theorem callOutSpec_of_reach (ctx : CallE ~> CFGtop) (c : CallE (exc ⊕ dvalue)) (s s' : FusedS)
    (bs : List Vellvm.Semantics.VellvmIntegers.int8) (y : exc ⊕ dvalue)
    (h : ∀ {T : Type} (k : exc ⊕ dvalue → CFGtop T),
      TauTo (VRun ctx (ITree.bind (ctx c) k) s) (VRun ctx (ITree.bind (io_stdout bs) (fun _ => k y)) s')) :
    CallOutSpec ctx c s bs y s' := by
  intro T k
  refine ⟨fun x => Tau (Tau (Tau (VRun ctx (ITree.bind (Ret x) (fun _ => k y)) s'))), ?_, ?_⟩
  · refine (h k).trans (.of_eq ?_)
    rw [io_stdout_eq, bind_vis, VRun_out]
  · simp only [bind_ret_l]; exact .tau (.tau (.tau (.refl _)))

end Equiv.Sim.VInstr
