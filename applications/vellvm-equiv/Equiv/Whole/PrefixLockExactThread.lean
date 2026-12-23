import Equiv.Whole.UBFreeF4VecPadOnlyStep
import Equiv.Whole.UBFreeF4ConverseWalkCall
import Equiv.Whole.UBFreeF4AidFreshStep
import Equiv.Whole.UBFreeF4VecPadOnlyRetR

/-!
# Lock layer: the lock's `Exact3` component, abstracted

Outside the walk
(`PrefixLockWalk1`) and the converse, the lock layer (`R_F4X`, `Lk`, `logKX`, the call/ret/jump/lib
legs and their wrappers) never *inspects* `Exact3`. It only carries it across:

* the same position, a memory step that keeps every block's fixed fields and adds no alive heap block,
  and a larger `μ` (`exact_pop`, `exact_step_call`'s `enterSt`, `logKX_of_pop`);
* one `VStep4` whose head is a call (a defined or a library one) or a terminator (`code = []`), which
  keeps the log, at the same memory (`exact_step_call`, `exact_resume`, `logExact_keep`/`constExact_keep`
  at `puts`/`putchar`, `logExact_congr`/`constExact_congr` at a jump);
* `@main`'s entry (`exact3_main0_entry`, leg E).

`ExactThread p F J` packages those three facts for an abstract invariant `J`. The original instance is
`J := Exact3` (`exactThread_orig`, proved here). `VecPadOnly` is not a frame property: across a call
or a return it needs `vecPadOnly_call_stmt`/`vecPadOnly_ret_stmt`, which read the position's context.
So `ExactThread` has a context `Ctx` for its step field. The instance at `InvXE` is
`exactThread_E : Leaves → ExactThread p F (CtxE q F) (JE q)` (proved here, from the `VecPadOnly`
leaves), with `CtxE := VPOCtx ∧ KVPostRet` of the head caller `∧ LibTable` and `JE := Exact3E ∧ FreshInv`.
The fields `entry`/`step` carry the pre-state facts the E instance
needs for `FreshInv` (`GlobalsBound` at entry; `LocalsLiveF4`, `ProvBound` at a step); the original
instance ignores them. Its one remaining obligation, `CtxE` at
the lock's positions, is the statement `ctxE_lock_stmt`.

The re-parametrisation of the lock files over `J` keeps `prefixLock_stmt`,
`converse4_stmt` and the leg `_stmt`s byte-identical at `J := Exact3`.
-/

namespace Equiv.Whole.PrefixLockExactThread

open Equiv.Bridge (MemMap)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos isCall CallPin)
open Equiv.Whole.GlueF4 (VStep4 Reach4)
open Equiv.Whole.UBFreeF4Converse4 (Exact3 FixedFwd HeapAliveBack exact_frame fixedFwd_of_meta
  heapAliveBack_of_meta)
open Equiv.Whole.UBFreeF4AllocEndVecE (Exact3E exact3E_of_exact3)
open Equiv.Whole.UBFreeF4ConverseExactE (exact3E_iff exactV_frame)
open Equiv.Whole.UBFreeF4VecPadOnly (VPOCtx KVPost KVPostRet AllocEndVecElemD Leaves)
open Equiv.Whole.UBFreeF4AidFresh (GlobalsBound FreshInv CallersMapped aidFresh_of_inv)
open Equiv.Whole.RelF4 (LocalsLiveF4)
open LLVM2Lean.IR (Mem)

set_option autoImplicit false

/-- **The lock layer's use of its `Exact3` component**, for an abstract `J`, at positions with a context
`Ctx` (the three ways the lock layer carries it; nothing else is read). `q` is `Equiv.Corr.lower p`.

* `entry`: at `@main`'s entry (a `Reach4` position without callers, its globals bound in `μ`),
  `Exact3` gives `J`.
* `frame`: at the same position, a memory step keeping fixed fields (`FixedFwd`), adding no alive heap
  block (`HeapAliveBack`), and a larger `μ`.
* `step`: one `VStep4` at a call head or a terminator that keeps the log, at the same `μ` and memory,
  from a `Ctx` position, given `LocalsLiveF4` and `ProvBound` at the pre-state (from the leg's
  `InvF4`/`MidBlockF4`; read only by the E instance's `FreshInv`). A step that pushes a frame comes with its `CallPin` (the lock's call step has
  it from `call_sim3`'s `hdvs`/`hpst`). -/
structure ExactThread (p : Equiv.Fragment.Prog) (F : FTab) (Ctx : VPos → Prop)
    (J : MemMap → VPos → Mem → Prop) : Prop where
  entry : ∀ {μ : MemMap} {x : VPos} {mem : Mem}, Reach4 p F x → x.callers = [] →
    GlobalsBound μ (globals x.st) →
    Exact3 (Equiv.Corr.lower p) μ x mem → J μ x mem
  frame : ∀ {μ μ' : MemMap} {x : VPos} {mem mem' : Mem}, μ.Le μ' → FixedFwd mem mem' →
    HeapAliveBack mem mem' → J μ x mem → J μ' x mem'
  step : ∀ {μ : MemMap} {x x' : VPos} {mem : Mem} {ρ : LLVM2Lean.IR.Env}, Ctx x →
    VStep4 (Equiv.Corr.lower p) F x x' →
    (∀ i c, x.top.code = i :: c → isCall i = true) →
    (x'.callers.length = x.callers.length + 1 → CallPin (Equiv.Corr.lower p) F x x') →
    x'.log = x.log → LocalsLiveF4 μ x ρ mem → Equiv.Ops.ProvBound μ x.st.1 →
    J μ x mem → J μ x' mem

/-- **The original instance**: `J := Exact3`, any context. Every field is `exact_frame`. -/
theorem exactThread_orig (p : Equiv.Fragment.Prog) (F : FTab) (Ctx : VPos → Prop) :
    ExactThread p F Ctx (Exact3 (Equiv.Corr.lower p)) where
  entry := fun _ _ _ h => h
  frame := fun hle hF hH h => exact_frame _ hle hF hH rfl rfl h
  step := fun _ hS _ _ hlog _ _ h =>
    exact_frame _ (MemMap.Le.refl _) (fixedFwd_of_meta fun _ _ h => h)
      (heapAliveBack_of_meta fun _ _ h => h) hlog hS.2 h

/-- `ExactThread` gives `exact_pop`'s shape. -/
theorem ExactThread.pop {p : Equiv.Fragment.Prog} {F : FTab} {Ctx : VPos → Prop}
    {J : MemMap → VPos → Mem → Prop}
    (T : ExactThread p F Ctx J) {μ μ' : MemMap} {x : VPos} {mem mem' : Mem} (hle : μ.Le μ')
    (hp : mem.popFrame = .ok mem') (h : J μ x mem) : J μ' x mem' :=
  T.frame hle (Equiv.Whole.UBFreeF4Converse4.fixedFwd_popFrame hp)
    (Equiv.Whole.UBFreeF4Converse4.heapAliveBack_popFrame hp) h

/-- `ExactThread` across a memory step that keeps every block record (`exact_step_call_meta`'s
memory half, e.g. `enterSt`). -/
theorem ExactThread.meta {p : Equiv.Fragment.Prog} {F : FTab} {Ctx : VPos → Prop}
    {J : MemMap → VPos → Mem → Prop}
    (T : ExactThread p F Ctx J) {μ μ' : MemMap} {x : VPos} {mem mem' : Mem} (hle : μ.Le μ')
    (hm : ∀ b, mem'.meta? b = mem.meta? b) (h : J μ x mem) : J μ' x mem' :=
  T.frame hle (fixedFwd_of_meta fun b k hk => by rw [hm]; exact hk)
    (heapAliveBack_of_meta fun b k hk => by rw [hm] at hk; exact hk) h

/-! ## The instance at `InvXE`: `J := Exact3E ∧ FreshInv` -/

/-- **The context of the E instance**: `VPOCtx`, and the head caller's continuation, on an actual
return from the position's top frame and state, binds at most the returned value (`KVPostRet`), and
`LibTable` at the position's globals (for `vecPadOnly_lib_stmt`; `ctxE_lock` has it from
`Reach4`). -/
def CtxE (q : mcfg dtyp) (F : FTab) (x : VPos) : Prop :=
  VPOCtx q x ∧ (∀ c cs, x.callers = c :: cs → KVPostRet F c x.top x.st) ∧
    Equiv.Whole.GlueF4.LibTable q F x.st.2.2

/-- **The invariant of the E instance**: `Exact3E`, and the μ-invariant `FreshInv` (callers' and
globals' aids mapped in `μ`) that gives `AidFresh` at a step (`aidFresh_of_inv`). -/
def JE (q : mcfg dtyp) (μ : MemMap) (x : VPos) (mem : Mem) : Prop :=
  Exact3E q μ x mem ∧ FreshInv μ x

/-- **The instance at `InvXE`**: `J := JE`, at `CtxE` positions, from the `VecPadOnly` leaves.
The memory half is `exactV_frame`, `FreshInv` is `FreshInv.mono`/`freshInv_entry`/`freshInv_step`.
`VecPadOnly` crosses the step at the same `V` by the leaf of its kind (`call`, `jump`, `ret`, `lib`;
a lib step's log-change `AidFresh` is vacuous since the log is kept, and its `next_provenance`
`AidFresh` is `aidFresh_of_inv` from `FreshInv`, `ProvBound` and `LocalsLiveF4`); an instruction step
is excluded by the call-or-terminator head. -/
theorem exactThread_E (L : Leaves) (p : Equiv.Fragment.Prog) (F : FTab) :
    ExactThread p F (CtxE (Equiv.Corr.lower p) F) (JE (Equiv.Corr.lower p)) where
  entry := fun _ hcs hG h =>
    ⟨exact3E_of_exact3 h, Equiv.Whole.UBFreeF4AidFresh.freshInv_entry hcs hG⟩
  frame := fun hle hF hH h => by
    obtain ⟨V, hX, hV⟩ := exact3E_iff.1 h.1
    exact ⟨exact3E_iff.2 ⟨V, exactV_frame _ hle hF hH rfl rfl hX, hV⟩,
      Equiv.Whole.UBFreeF4AidFresh.FreshInv.mono hle h.2⟩
  step := fun {μ x x' mem ρ} hC hS hhd hP hlog hL hPB h => by
    obtain ⟨V, hX, hV⟩ := exact3E_iff.1 h.1
    have hFI : FreshInv μ x' := by
      obtain ⟨hS1 | hS1, hg⟩ := hS
      · refine Equiv.Whole.UBFreeF4AidFresh.freshInv_step (MemMap.Le.refl _) hL ?_
          ⟨.inl hS1, hg⟩ h.2
        intro i c hc hi
        obtain ⟨hS1, -⟩ := hS1
        cases hS1 with
        | call => exact hP (by simp) i c hc hi
        | instr _ _ _ _ _ _ _ _ hc' hnc _ _ =>
          rw [hc'] at hc; cases hc; rw [hnc] at hi; cases hi
        | jump _ _ _ _ _ _ _ _ hc' _ _ _ => rw [hc'] at hc; cases hc
        | ret _ _ _ _ _ _ _ _ _ hc' _ _ _ => rw [hc'] at hc; cases hc
      · have hcs : x'.callers = x.callers := by cases hS1.1 <;> rfl
        refine ⟨CallersMapped.keep (MemMap.Le.refl _) hcs h.2.1, ?_⟩
        show GlobalsBound μ x'.st.2.2
        rw [hg]; exact h.2.2
    refine ⟨exact3E_iff.2 ⟨V, exactV_frame _ (MemMap.Le.refl _) (fixedFwd_of_meta fun _ _ h => h)
      (heapAliveBack_of_meta fun _ _ h => h) hlog hS.2 hX, ?_⟩, hFI⟩
    have hVlog : ∀ a, V a → (x.log a).isSome = true := fun a ha => by
      obtain ⟨le, hle, -⟩ := hV a ha
      rw [hle]; rfl
    have hFr := aidFresh_of_inv (F := F) hC.1 hPB hL h.2.1 h.2.2 hVlog hS
    obtain ⟨hS1 | hS1, hg⟩ := hS
    · obtain ⟨hS1, -⟩ := hS1
      cases hS1 with
      | instr fr i c cs s s' log log' hc hnc _ _ =>
        have := hhd i c hc; rw [hnc] at this; cases this
      | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hcall _ _ _ _ _ =>
        obtain ⟨id, dt', argsE, anns, obs, md, dvs, dfg', b0', hi, hd, hb, hE, hy⟩ :=
          hP (by simp) i c hc hcall
        rw [hy]
        exact L.call _ F V ⟨fr, cs, s, log⟩ c id dt' argsE anns obs md dvs dfg' b0' hC.1
          (by rw [← hi]; exact hc) hd hb hE hV
      | jump fr cs s s' s'' log tgt b hc hT hb hph =>
        exact L.jump _ F V fr cs s s' s'' log tgt b hC.1 hc hT hb hph hg hV
      | ret fr c cs s s2 s3 log v fm hc hT hfm hk =>
        exact Equiv.Whole.UBFreeF4VecPadOnly.vecPadOnly_ret_of_kvPostRet _ F V fr c cs s s2 s3 log v fm
          hC.1 (hC.2.1 c cs rfl) hc hT hfm hk hg hV
    · exact L.lib _ F V x x' hC.1 hS1.1 hS1.2 hC.2.2 hg (fun aid hne => absurd (congrFun hlog aid) hne)
        (hFr _ (Or.inr rfl)) hV

/-- **The E context at the lock's positions** (statement; the remaining obligation of the lock layer
at `InvXE`). A lock position `z` simulates a `Reach4` position `x` (`SimPos`: same top frame, state,
log, and caller frames and states); `VPOCtx` reads only those, so it is `VPOCtx` along `Reach4`
(`Reach4.codeSuffix`, `GlobPtrs`, the terminator) moved across `SimPos`. `KVPost` of the lock's head
caller (`KVPostRet`, at the position's own top frame and state) is that of its `callPost`
continuation (`CallerSim`'s `CallPrem` at the same `call`). -/
def ctxE_lock_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String) (F : FTab) (x z : VPos),
    Equiv.Whole.UBFreeF4.Setting p m file → Equiv.Whole.UBFreeF4.KeptE p →
    Reach4 p F x → Equiv.Whole.UBFreePrefixLockProofF4.SimPos F x z → CtxE (Equiv.Corr.lower p) F z

end Equiv.Whole.PrefixLockExactThread
