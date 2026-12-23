import Equiv.Whole.GlueF3
import Equiv.Whole.RunHypF3fr
import Equiv.Whole.F1fr
import Equiv.Ops.LiveBound

/-!
# The cross-side lockstep with stack memory and `freeze`

`StepF3Fr` is complete; the two glue
theorems are `sorry`. This is `GlueF3` with `F1fr`'s two changes (`Whole/F1fr.lean`):

* **Vellvm steps over `Good` runners** (`F1fr.Good`: call handler `mcfg_ctx F` and `freeze`'s draw
  law, `InstrFr.DrawLaw`). `StepF3Fr` is `GlueF3.StepF3` with `F1fr.Good F r` for the runner
  premise, in each of the four Vellvm steps; returns, jumps, calls and the excused alternative are
  otherwise `StepF3`'s.
* **One oracle.** The closure is required at `Orc.zero` only, and the conclusion is `E2`.
  `uninit_load.ll` (a `freeze` of an uninitialised load) is in F3fr and not in F3, and its E2
  instance is the rule-6 check of `equiv_F3fr` once it is proved.

The run hypotheses are `RunHypF3fr.RunHypF3fr`: `GlueF3.RunHypF3`'s clauses over F3fr's run
machine (`VStepFr`, Vellvm's steps over `Good` runners), which steps over a `freeze` where F3's
stops (`RunHypF3fr`'s module docstring). It implies `RunHypF3` (`runHypF3_of_fr`) and coincides
with it on freeze-free runs.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack blockL jumpV entryV entryL thenL FunTable entryMainV)
open Equiv.Whole.GlueF3 (RunHypF3 memAfter mainPos0 mainPosArgc LogMatch PadG StackKept FixedKept StackLogged ArgsOKrP
  AlignInv)
open Equiv.Whole.RunHypF3 (VPos VStep VSteps RunsTo)
open Equiv.Whole.RunHypF3fr (VStepFr VStepsFr VStepFrN VStepsFrN ReachFr RunHypF3fr)
open Equiv.Ops.LiveBound (SizeBound)

namespace Equiv.Whole.GlueF3fr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## One step -/

/-- **One step of a related pair of segments, F3fr, over a run machine** (`Ss` its
reflexive-transitive steps, `S1` one step): `GlueF3.StepF3G` with every Vellvm step over
`F1fr.Good` runners (call handler `mcfg_ctx F` and `freeze`'s draw law), as `F1fr.StepF1Fr` is
`GlueF1.StepF1` with `Good` runners. Nothing else changes; F4fr instantiates it at F4's machine.

**Returning-position invariant `logK`** (the mirror of `GlueF3.StepF3G`'s `logK`): carried by
alternative 1 and required by alternative 4's resume, next to
`LogMatch`/`StackLogged`/`AlignInv`. F3fr takes the default `fun _ _ _ => True`, so its statements
are unchanged; F4fr (`GlueF4fr.StepF4Fr`) takes `GlueF4.HeapRetLog4 q F`, as `GlueF4.StepF4` does. -/
def StepF3FrG (Ss S1 : VPos → VPos → Prop) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL)
    (κ : (CallTarget → M Ret) → CallTarget → M Ret := id) (keepG : St → St → Prop := fun _ _ => True)
    (logK : MemMap → VPos → Mem → Prop := fun _ _ _ => True) :
    Prop :=
  -- 1. return: the callee's frame popped on both sides, the invariant at some `μ' ≥ μ`
  (∃ (v : dvalue) (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap),
    (∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) ∧
    Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
    (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) ∧
    FrameBack cl.s0 s' ∧ μ.Le μ' ∧ ValRel μ'.ι cv.dt v w ∧
    (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
      MemF3 μ' (memAfter cv.s0 st' fm) s'.mem) ∧
    -- the caller's stack blocks are kept (`StackKept`, from the segment's entry state `cl.s0`), no
    -- block changes its fixed fields (`FixedKept`), and the popped state is access-free
    StackKept cl.s0.mem s'.mem ∧ FixedKept cl.s0.mem s'.mem ∧
    -- what the level requires a callee to keep (`keepG`, `True` at F3fr; F4fr's `GlueF4.CalleeKeep4`)
    keepG cl.s0 s' ∧ s'.accessFree = true ∧
    -- the returning position: the run machine is at the `ret` with value `v`, its log extends
    -- `x`'s and matches `μ'` and LLVM2Lean's memory after the pop
    ∃ y : VPos, Ss x y ∧ y.callers = x.callers ∧ y.top.code = [] ∧
      RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' ∧
      Equiv.Whole.RunHypF3.LogExt x.log y.log ∧ LogMatch μ' y s'.mem ∧ StackLogged μ' y s'.mem ∧
      AlignInv μ' y s'.mem ∧ logK μ' y s'.mem) ∨
  -- 2. UB, for runners with the memory-UB law (`MemUbLaw`, `IntrUbLaw`; the glue's runners have them:
  -- `memUbLaw_rK`, `memUbLaw_main`, `intrUbLaw_rK`, `intrUbLaw_main`)
  (∃ (msg : string) (msg' : String) (s' : St),
    (∀ {T O : Type} (r : Runner T O), F1fr.Good F r → MemUbLaw r → IntrUbLaw r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
    (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
  -- 3. jump, at some `μ' ≥ μ` (the block's `alloca`s)
  (∃ (tgt : block_id) (b : block dtyp) (st' : FusedS) (j' : Label × Env) (s' : St) (μ' : MemMap),
    RM.find tgt cv.bmap = some b ∧
    (∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inl tgt)) st')) ∧
    (∀ X, cl.run X = .ret [] (.ok (.inl j'), s')) ∧ μ.Le μ' ∧
    ∃ (x' : VPos) (n : Nat), Ss x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧
      R μ' x' (jumpV cv tgt b st') { cl with run := fun X => blockL m o cl.f cl.fn j' s' (κ X), fuel := n }) ∨
  -- 4. call of a defined function, at some `μ1 ≥ μ`; arguments may be pointers (`entryOKr`)
  (∃ (dt' : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 : FusedS)
      (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp)
      (g : FnId) (fng : Func) (vs : List Val) (tys : List Ty) (s1 : St) (μ1 : MemMap)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
    (∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)) ∧
    lookup_defn fv F = some (denote_function dfg) ∧
    Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () ∧
    cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true ∧
    (dc_param_attrs (df_prototype dfg)).1 = [] ∧
    (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true ∧
    (dc_attrs (df_prototype dfg)).all Equiv.Fragment.inertFnAttr = true ∧
    (df_args dfg).length = args.length ∧
    RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 ∧
    -- LLVM2Lean: pointer arguments enter through `entryOKr`, unrooted
    m.funcs[g]? = some fng ∧ entryOKr {} fng vs {} = true ∧
    rootsNeeded {} fng {} vs = false ∧ ArgsOKrP s1.mem (argPairs fng.paramAttrs vs) ∧
    NorecOK m g s1 ∧
    (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) ∧
    μ.Le μ1 ∧
    -- the callee's entries are related at `μ1`, at the position after the `call` step
    ∃ (x1 : VPos), Ss x x1 ∧ x1.callers.length = x.callers.length + 1 ∧
    Equiv.Whole.RunHypF3.LogExt x.log x1.log ∧
    (∃ n, R μ1 x1 (entryV dfg b0 dt' args st1)
      { entryL m o g fng vs s1 n with run := fun X => (entryL m o g fng vs s1 n).run (κ X) }) ∧
    -- `call_sim`: every related return, at any `μ' ≥ μ1`, from a returning position `y` of the
    -- callee, resumes to a related pair at a position `x2` after the `ret` step from `y`, back at
    -- `x`'s callers. The lock supplies `x2`: only it knows the caller at the head of `y.callers`
    -- and the rest of its `call` instruction (`VStep.ret`'s `RunsTo F (c.kV (.inr v)) …`).
    (∀ (μ' : MemMap) (v : dvalue) (w : Val) (st2 : FusedS)
        (fm : Vellvm.Semantics.Implementations.Memory.Frame) (s2 : St) (y : VPos),
      μ1.Le μ' → ValRel μ'.ι dt' v w →
      Ss x1 y → y.callers = x1.callers → y.top.code = [] →
      RunsTo F (denote_terminator y.top.term) y.st (.inr v) st2 →
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
      st2.2.1.2 = st1.2.1.1 :: st1.2.1.2 → st2.2.2 = st1.2.2 → FrameBack s1 s2 → s2.accessFree = true →
      MemF3 μ' (memAfter st1 st2 fm) s2.mem →
      StackKept s1.mem s2.mem → FixedKept s1.mem s2.mem → keepG s1 s2 →
      Equiv.Whole.RunHypF3.LogExt x1.log y.log →
      LogMatch μ' y s2.mem → StackLogged μ' y s2.mem → AlignInv μ' y s2.mem → logK μ' y s2.mem →
      ∃ x2 : VPos, S1 y x2 ∧ x2.callers = x.callers ∧ Equiv.Whole.RunHypF3.LogExt y.log x2.log ∧
        ∃ n < cl.fuel, R μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
          { cl with run := fun X => kL X (.ret w) s2, fuel := n })) ∨
  -- 5. excused: from `x`, Vellvm's run reaches an instruction that violates a run hypothesis
  Equiv.Whole.RunHypF3fr.ExcusedVGFr Ss F x cv

/-- **One step of a related pair of segments, F3fr**: `StepF3FrG` over F3fr's run machine
(`RunHypF3fr.VStepsFr q F`, `VStepFr q F`: F3's with `Good` runners, so that it steps over a
`freeze`), as `GlueF3.StepF3` is `StepF3G` over F3's. -/
abbrev StepF3Fr (q : mcfg dtyp) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV)
    (cl : SegL) : Prop :=
  StepF3FrG (VStepsFrN q F) (VStepFrN q F) F m o R μ x cv cl


/-! ## Ends and divergence, F3fr

`GlueF3`'s `EndsF3`/`SemF3`/`NoEndF3`/`noEndF3_step` over `StepF3FrG`, with `F1fr.Good F r` for the
runner premise in place of `r.ctx = mcfg_ctx F`; the glue's runner `rK F K` is `Good`
(`F1fr.good_rK`). The proofs are `GlueF3`'s, and reuse its LLVM2Lean divergence lemmas
(`DivStepLr`, `callL_eqR`, `runBM_divR`). -/

section EndsF3Fr
open Equiv.Whole.GlueF1 (tv tv_eq rK rK_ret rK_jump rK_call rK_resume restL restL_blockL callee_enter DivV
  ocfgK cfgK)
open Equiv.Whole.GlueF3 (ResF3 DivStepLr callL_eqR restL_kappa)

/-- **A related pair that ends**, F3fr (`GlueF3.EndsF3` over `Good` runners), by a finite derivation through its jumps and
calls, following `StepF3FrG`'s alternatives 1 to 4. -/
inductive EndsF3Fr (Ss S1 : VPos → VPos → Prop) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (κ : (CallTarget → M Ret) → CallTarget → M Ret) (keepG : St → St → Prop)
    (logK : MemMap → VPos → Mem → Prop) : MemMap → VPos → SegV → SegL → ResF3 → Prop
  | ret {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {v : dvalue} {w : Val} {st' : FusedS}
      {s' : St} {μ' : MemMap} {y : VPos} :
      (∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) →
      Glue.RetFrame cv.s0 st' → st'.2.2 = cv.s0.2.2 →
      (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) →
      FrameBack cl.s0 s' → μ.Le μ' → ValRel μ'.ι cv.dt v w →
      (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
          .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
        MemF3 μ' (memAfter cv.s0 st' fm) s'.mem) →
      StackKept cl.s0.mem s'.mem → FixedKept cl.s0.mem s'.mem → keepG cl.s0 s' →
      s'.accessFree = true → Ss x y → y.callers = x.callers → y.top.code = [] →
      RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' →
      Equiv.Whole.RunHypF3.LogExt x.log y.log → LogMatch μ' y s'.mem → StackLogged μ' y s'.mem →
      AlignInv μ' y s'.mem → logK μ' y s'.mem →
      EndsF3Fr Ss S1 F m o κ keepG logK μ x cv cl (.ret v w st' s' μ' y)
  | ub {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {msg : string} {msg' : String} {s' : St} :
      (∀ {T O : Type} (r : Runner T O), F1fr.Good F r → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) →
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) →
      EndsF3Fr Ss S1 F m o κ keepG logK μ x cv cl (.ub msg msg' s')
  | jump {μ μ' : MemMap} {x x' : VPos} {cv : SegV} {cl : SegL} {tgt : block_id} {b : block dtyp}
      {st' : FusedS} {j' : Label × Env} {s' : St} {n : Nat} {res : ResF3} :
      RM.find tgt cv.bmap = some b →
      (∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inl tgt)) st')) →
      (∀ X, cl.run X = .ret [] (.ok (.inl j'), s')) → μ.Le μ' →
      Ss x x' → x'.callers = x.callers → Equiv.Whole.RunHypF3.LogExt x.log x'.log →
      EndsF3Fr Ss S1 F m o κ keepG logK μ' x' (jumpV cv tgt b st')
        { cl with run := fun X => blockL m o cl.f cl.fn j' s' (κ X), fuel := n } res →
      EndsF3Fr Ss S1 F m o κ keepG logK μ x cv cl res
  | callRet {μ μ1 μ' : MemMap} {x x1 y x2 : VPos} {cv : SegV} {cl : SegL} {dt' : dtyp} {cc : cconv}
      {fv : dvalue} {args : List (dtyp × dvalue)}
      {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 : FusedS}
      {dfg : definition dtyp (cfg dtyp)} {b0 : block dtyp}
      {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
      {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
      {n n' : Nat} {v : dvalue} {w : Val} {st2 : FusedS} {s2 : St}
      {fm : Vellvm.Semantics.Implementations.Memory.Frame} {res : ResF3} :
      (∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st)
          (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)) →
      lookup_defn fv F = some (denote_function dfg) →
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () →
      cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true →
      (dc_param_attrs (df_prototype dfg)).1 = [] →
      (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true →
      (dc_attrs (df_prototype dfg)).all Equiv.Fragment.inertFnAttr = true →
      (df_args dfg).length = args.length →
      RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 →
      m.funcs[g]? = some fng → entryOKr {} fng vs {} = true →
      rootsNeeded {} fng {} vs = false → ArgsOKrP s1.mem (argPairs fng.paramAttrs vs) →
      NorecOK m g s1 →
      (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) →
      μ.Le μ1 → Ss x x1 → x1.callers.length = x.callers.length + 1 →
      Equiv.Whole.RunHypF3.LogExt x.log x1.log →
      EndsF3Fr Ss S1 F m o κ keepG logK μ1 x1 (entryV dfg b0 dt' args st1)
        { entryL m o g fng vs s1 n with run := fun X => (entryL m o g fng vs s1 n).run (κ X) }
        (.ret v w st2 s2 μ' y) →
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
      S1 y x2 → x2.callers = x.callers → Equiv.Whole.RunHypF3.LogExt y.log x2.log →
      EndsF3Fr Ss S1 F m o κ keepG logK μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n' } res →
      EndsF3Fr Ss S1 F m o κ keepG logK μ x cv cl res
  | callUB {μ μ1 : MemMap} {x x1 : VPos} {cv : SegV} {cl : SegL} {dt' : dtyp} {cc : cconv}
      {fv : dvalue} {args : List (dtyp × dvalue)}
      {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 : FusedS}
      {dfg : definition dtyp (cfg dtyp)} {b0 : block dtyp}
      {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
      {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
      {n : Nat} {msg : string} {msg' : String} {s2 : St} :
      (∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st)
          (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)) →
      lookup_defn fv F = some (denote_function dfg) →
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () →
      cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true →
      (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true →
      (df_args dfg).length = args.length →
      RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 →
      m.funcs[g]? = some fng → entryOKr {} fng vs {} = true →
      rootsNeeded {} fng {} vs = false → ArgsOKrP s1.mem (argPairs fng.paramAttrs vs) →
      NorecOK m g s1 →
      (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) →
      μ.Le μ1 → Ss x x1 →
      EndsF3Fr Ss S1 F m o κ keepG logK μ1 x1 (entryV dfg b0 dt' args st1)
        { entryL m o g fng vs s1 n with run := fun X => (entryL m o g fng vs s1 n).run (κ X) }
        (.ub msg msg' s2) →
      EndsF3Fr Ss S1 F m o κ keepG logK μ x cv cl (.ub msg msg' s2)

/-- What an ending pair means on both sides, F3 (`GlueF1.Sem`), with the map, the invariants after
the pop and the returning position. -/
def SemF3Fr (Ss : VPos → VPos → Prop) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL)
    (keepG : St → St → Prop := fun _ _ => True)
    (logK : MemMap → VPos → Mem → Prop := fun _ _ _ => True) : ResF3 → Prop
  | .ret v w st' s' μ' y =>
    (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), TauTo (tv F cv K) (VRun (mcfg_ctx F) (K (.inr v)) st')) ∧
    Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
    restL m o cl = .ret [] (.ok (.ret w), s') ∧ FrameBack cl.s0 s' ∧
    μ.Le μ' ∧ ValRel μ'.ι cv.dt v w ∧
    (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
      MemF3 μ' (memAfter cv.s0 st' fm) s'.mem) ∧ StackKept cl.s0.mem s'.mem ∧
    FixedKept cl.s0.mem s'.mem ∧ keepG cl.s0 s' ∧ s'.accessFree = true ∧
    Ss x y ∧ y.callers = x.callers ∧ y.top.code = [] ∧
    RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' ∧
    Equiv.Whole.RunHypF3.LogExt x.log y.log ∧ LogMatch μ' y s'.mem ∧ StackLogged μ' y s'.mem ∧
    AlignInv μ' y s'.mem ∧ logK μ' y s'.mem
  | .ub msg msg' s' =>
    (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), TauTo (tv F cv K) (raiseUB msg)) ∧
    restL m o cl = .ret [] (.error (.ub msg'), s')

/-- **Soundness of `EndsF3Fr`** (`GlueF3.EndsF3.sem`). The machine's `Ss` must be transitive and
contain `S1` (true of `VSteps`/`VStep`: `VSteps.trans`, `VSteps.step`), and `κ` must fix the real
meaning of calls (`hκ`: `rfl` at `κ := id`, `GlueF4.declFix_call` at `κ := GlueF4.declFix m`). -/
theorem EndsF3Fr.sem {Ss S1 : VPos → VPos → Prop}
    (hT : ∀ {a b c}, Ss a b → Ss b c → Ss a c) (h1 : ∀ {a b}, S1 a b → Ss a b)
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc}
    {κ : (CallTarget → M Ret) → CallTarget → M Ret}
    (hκ : κ (haveI : Who := Who.main; Module.call {} m) = (haveI : Who := Who.main; Module.call {} m))
    {keepG : St → St → Prop} {logK : MemMap → VPos → Mem → Prop}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {res : ResF3}
    (h : EndsF3Fr Ss S1 F m o κ keepG logK μ x cv cl res) : SemF3Fr Ss F m o μ x cv cl keepG logK res := by
  induction h with
  | ret hV hRF hgl hL hFB hle hval hMI hSK hFK hKG hAF hxy hyc hyt hrt hLE hLM hSL hAI hLK =>
    refine ⟨fun K => ?_, hRF, hgl, ?_, hFB, hle, hval, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt, hLE, hLM, hSL,
      hAI, hLK⟩
    · rw [tv_eq]; refine (hV (rK F K) (F1fr.good_rK F K) _).trans (.of_eq ?_); exact rK_ret F K _ _ _ _ _
    · unfold restL; rw [hL]; rfl
  | ub hV hL =>
    refine ⟨fun K => ?_, ?_⟩
    · rw [tv_eq]; exact hV (rK F K) (F1fr.good_rK F K) (GlueF3.memUbLaw_rK F K) (GlueF3.intrUbLaw_rK F K) _
    · unfold restL; rw [hL]; rfl
  | @jump μ μ' x x' cv cl tgt b st' j' s' n res hb hV hL hle hxx hxc hxl _ ih =>
    have hrest : restL m o cl =
        restL m o { cl with run := fun X => blockL m o cl.f cl.fn j' s' (κ X), fuel := n } := by
      rw [restL_kappa hκ { cl with fuel := n } (blockL m o cl.f cl.fn j' s')]
      rw [restL_blockL]; unfold restL; rw [hL]; simp only [T.ret_bind, T.prepend_nil]; rfl
    have hVj : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (t : MCFGbot (FusedS × T)),
        TauTo (tv F (jumpV cv tgt b st') K) t → TauTo (tv F cv K) t := by
      intro T K t ht
      rw [tv_eq]
      refine (hV (rK F K) (F1fr.good_rK F K) _).trans ?_
      rw [rK_jump F K cv tgt b st' hb]
      exact .tau ht
    cases res with
    | ret v w st2 s2 μ2 y =>
      obtain ⟨hV', hRF, hgl, hL', hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt, hLE, hLM,
        hSL, hAI⟩ := ih
      exact ⟨fun K => hVj K _ (hV' K), hRF, hgl, hrest ▸ hL', hFB, hle.trans hle', hval, hMI, hSK,
        hFK, hKG, hAF, hT hxx hxy, hyc.trans hxc, hyt, hrt, hxl.trans hLE, hLM, hSL, hAI⟩
    | ub msg msg' s2 =>
      obtain ⟨hV', hL'⟩ := ih
      exact ⟨fun K => hVj K _ (hV' K), hrest ▸ hL'⟩
  | @callRet μ μ1 μ' x x1 y x2 cv cl dt' cc fv args kV st1 dfg b0 g fng vs tys s1 kL n n' v w st2 s2
      fm res hV hfv hchk hcc hra hpa hfa hlen hb0 hg hok hrn hA hnr hL hle1 hxx1 _ hxl1 _ hfm hyx2 hx2c
      hyl2 _ ihc ih =>
    obtain ⟨hVc, hRFc, hglc, hLc, hFBc, hlec, hvalc, -, -, -, -, -, hx1y, -, -, -, hl1y, -, -, -⟩ := ihc
    have hspec : CallSpec (mcfg_ctx F) (Call dt' cc fv args) st1 (.inr v) (retSt st1 st2 fm) :=
      fun {T} k => Equiv.Whole.GlueF1.callee_spec μ'.ι F m o hfv hchk hcc hra hpa hfa hlen hb0
        ⟨hVc, hRFc, hglc, hLc, hFBc, hvalc⟩ hfm k
    have hcall : Equiv.Whole.GlueF1.callL m o g vs tys s1 = .ret [] (.ok (.ret w), s2) := by
      rw [callL_eqR m o n hg hok hrn hA hnr, ← restL_kappa hκ]; exact hLc
    have hrest : restL m o cl = restL m o { cl with run := fun X => kL X (.ret w) s2, fuel := n' } := by
      unfold restL; rw [hL]
      unfold Equiv.Whole.GlueF1.callL at hcall
      simp only [hcall, thenL, T.ret_bind, T.prepend_nil]
    have hVc' : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T),
        TauTo (tv F cv K) (ITree.Tau (ITree.Tau (tv F { cv with seg := kV (.inr v), st := retSt st1 st2 fm } K))) := by
      intro T K
      rw [tv_eq]
      refine (hV (rK F K) (F1fr.good_rK F K) _).trans ?_
      rw [rK_call]
      refine Equiv.Whole.GlueF1.TauTo.tau_both ((hspec _).trans (.of_eq ?_))
      exact rK_resume F K cv kV (.inr v) _
    have hxx2 : Ss x x2 := hT hxx1 (hT hx1y (h1 hyx2))
    cases res with
    | ret v' w' st' s' μ2 y' =>
      obtain ⟨hV', hRF, hgl, hL', hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt, hLE, hLM,
        hSL, hAI⟩ := ih
      exact ⟨fun K => (hVc' K).trans (.tau (.tau (hV' K))), hRF, hgl, hrest ▸ hL', hFB,
        hle1.trans (hlec.trans hle'), hval, hMI, hSK, hFK, hKG, hAF, hT hxx2 hxy, hyc.trans hx2c, hyt, hrt,
        (hxl1.trans (hl1y.trans hyl2)).trans hLE, hLM, hSL, hAI⟩
    | ub msg msg' s' =>
      obtain ⟨hV', hL'⟩ := ih
      exact ⟨fun K => (hVc' K).trans (.tau (.tau (hV' K))), hrest ▸ hL'⟩
  | @callUB μ μ1 x x1 cv cl dt' cc fv args kV st1 dfg b0 g fng vs tys s1 kL n msg msg' s2
      hV hfv hchk hcc hpa hlen hb0 hg hok hrn hA hnr hL _ _ _ ihc =>
    refine ⟨fun K => ?_, ?_⟩
    · rw [tv_eq]
      refine (hV (rK F K) (F1fr.good_rK F K) _).trans ?_
      rw [rK_call]
      exact .tau ((callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _).trans (ihc.1 _))
    · have hcall : Equiv.Whole.GlueF1.callL m o g vs tys s1 = .ret [] (.error (.ub msg'), s2) := by
        rw [callL_eqR m o n hg hok hrn hA hnr, ← restL_kappa hκ]; exact ihc.2
      unfold restL; rw [hL]
      unfold Equiv.Whole.GlueF1.callL at hcall
      simp only [hcall, thenL, T.ret_bind, T.prepend_nil]
      rfl

/-- **A related pair that does not end**, at a position satisfying `P` (`Reach p F` in the glue). -/
def NoEndF3Fr (Ss S1 : VPos → VPos → Prop) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (R : MemMap → VPos → SegV → SegL → Prop) (P : VPos → Prop)
    (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL)
    (κ : (CallTarget → M Ret) → CallTarget → M Ret := id) (keepG : St → St → Prop := fun _ _ => True)
    (logK : MemMap → VPos → Mem → Prop := fun _ _ _ => True) : Prop :=
  R μ x cv cl ∧ P x ∧ ¬ ∃ res, EndsF3Fr Ss S1 F m o κ keepG logK μ x cv cl res

/-- **A related pair that does not end steps** to another, on both sides (`GlueF1.noEnd_step`).
`P` is closed under `Ss` and refutes alternative 5 (`runHyp_not_excused` with `Reach.steps`). -/
theorem noEndF3Fr_step {Ss S1 : VPos → VPos → Prop}
    (hT : ∀ {a b c}, Ss a b → Ss b c → Ss a c) (h1 : ∀ {a b}, S1 a b → Ss a b)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module) (o : Orc)
    (R : MemMap → VPos → SegV → SegL → Prop) (P : VPos → Prop)
    {κ : (CallTarget → M Ret) → CallTarget → M Ret}
    (hκ : κ (haveI : Who := Who.main; Module.call {} m) = (haveI : Who := Who.main; Module.call {} m))
    {keepG : St → St → Prop} {logK : MemMap → VPos → Mem → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF3FrG Ss S1 F m o R μ x cv cl κ keepG logK)
    (hPs : ∀ {a b}, P a → Ss a b → P b)
    (hPx : ∀ {a} (cv : SegV), P a → ¬ Equiv.Whole.RunHypF3fr.ExcusedVGFr Ss F a cv)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (h : NoEndF3Fr Ss S1 F m o R P μ x cv cl κ keepG logK) :
    (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ μ' x' cv' cl' K',
      NoEndF3Fr Ss S1 F m o R P μ' x' cv' cl' κ keepG logK ∧ TauTo (tv F cv K) (ITree.Tau (tv F cv' K'))) ∧
    DivStepLr m o (fun cl => ∃ μ x cv, NoEndF3Fr Ss S1 F m o R P μ x cv cl κ keepG logK) cl κ := by
  obtain ⟨hRc, hPx0, hne⟩ := h
  rcases hR μ x cv cl hRc with
    ⟨v, w, st', s', μ', hV, hRF, hgl, hL, hFB, hle, hval, hMI, hSK, hFK, hKG, hAF, y, hxy, hyc, hyt, hrt,
      hLE, hLM, hSL, hAI, hLK⟩ |
    ⟨msg, msg', s', hV, hL⟩ |
    ⟨tgt, b, st', j', s', μ', hb, hV, hL, hle, x', n, hxx, hxc, hxl, hRt⟩ |
    ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, hV, hfv, hchk, hcc, hra, hpa,
      hfa, hlen, hb0, hg, hok, hrn, hA, hnr, hL, hle1, x1, hxx1, hx1c, hxl1, ⟨n0, hent⟩, hres⟩ |
    hex
  · exact absurd ⟨_, EndsF3Fr.ret hV hRF hgl hL hFB hle hval hMI hSK hFK hKG hAF hxy hyc hyt hrt hLE hLM hSL
      hAI hLK⟩ hne
  · exact absurd ⟨_, EndsF3Fr.ub hV hL⟩ hne
  · have hne' : ¬ ∃ res, EndsF3Fr Ss S1 F m o κ keepG logK μ' x' (jumpV cv tgt b st')
        { cl with run := fun X => blockL m o cl.f cl.fn j' s' (κ X), fuel := n } res :=
      fun ⟨res, he⟩ => hne ⟨res, EndsF3Fr.jump hb hV hL hle hxx hxc hxl he⟩
    have hN : NoEndF3Fr Ss S1 F m o R P μ' x' (jumpV cv tgt b st')
        { cl with run := fun X => blockL m o cl.f cl.fn j' s' (κ X), fuel := n } κ keepG logK :=
      ⟨hRt, hPs hPx0 hxx, hne'⟩
    refine ⟨fun K => ⟨_, _, _, _, K, hN, ?_⟩, .inl ⟨j', s', hL, n, _, _, _, hN⟩⟩
    rw [tv_eq]
    refine (hV (rK F K) (F1fr.good_rK F K) _).trans ?_
    rw [rK_jump F K cv tgt b st' hb]
    exact .refl _
  · have hVc : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K', TauTo (tv F cv K)
        (ITree.Tau (tv F (entryV dfg b0 dt' args st1) K')) := by
      intro T K
      have h1 := hV (rK F K) (F1fr.good_rK F K) (fun x => ITree.bind (ocfgK cv.bmap cv.va cv.cur x) cfgK)
      rw [rK_call, ← tv_eq] at h1
      exact ⟨_, h1.trans (Equiv.Whole.GlueF1.TauTo.tau_both
        (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _))⟩
    have hPx1 : P x1 := hPs hPx0 hxx1
    by_cases hE : ∃ res, EndsF3Fr Ss S1 F m o κ keepG logK μ1 x1 (entryV dfg b0 dt' args st1)
        { entryL m o g fng vs s1 n0 with run := fun X => (entryL m o g fng vs s1 n0).run (κ X) } res
    · obtain ⟨res, hE⟩ := hE
      cases res with
      | ub msg msg' s2 =>
        exact absurd ⟨_, EndsF3Fr.callUB hV hfv hchk hcc hpa hlen hb0 hg hok hrn hA hnr hL hle1 hxx1 hE⟩ hne
      | ret v w st2 s2 μ' y =>
        have hS := EndsF3Fr.sem (Ss := Ss) (S1 := S1) hT h1 hκ hE
        obtain ⟨hV', ⟨⟨fm, hfm⟩, hls⟩, hgl, hLr, hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hx1y, hyc, hyt,
          hrt, hLE, hLM, hSL, hAI, hLK⟩ := hS
        obtain ⟨x2, hyx2, hx2c, hyl2, n', hn', hR'⟩ :=
          hres μ' v w st2 fm s2 y hle' hval hx1y hyc hyt hrt hfm hls hgl hFB hAF (hMI fm hfm) hSK hFK hKG
            hLE hLM hSL hAI hLK
        have hne' : ¬ ∃ res, EndsF3Fr Ss S1 F m o κ keepG logK μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
            { cl with run := fun X => kL X (.ret w) s2, fuel := n' } res :=
          fun ⟨res, he⟩ => hne ⟨res, EndsF3Fr.callRet hV hfv hchk hcc hra hpa hfa hlen hb0 hg hok hrn hA hnr
            hL hle1 hxx1 hx1c hxl1 hE hfm hyx2 hx2c hyl2 he⟩
        have hN : NoEndF3Fr Ss S1 F m o R P μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
            { cl with run := fun X => kL X (.ret w) s2, fuel := n' } κ keepG logK :=
          ⟨hR', hPs hPx1 (hT hx1y (h1 hyx2)), hne'⟩
        have hspec : CallSpec (mcfg_ctx F) (Call dt' cc fv args) st1 (.inr v) (retSt st1 st2 fm) :=
          fun {T} k => Equiv.Whole.GlueF1.callee_spec μ'.ι F m o hfv hchk hcc hra hpa hfa hlen hb0
            ⟨hV', ⟨⟨fm, hfm⟩, hls⟩, hgl, hLr, hFB, hval⟩ hfm k
        have hcall : Equiv.Whole.GlueF1.callL m o g vs tys s1 = .ret [] (.ok (.ret w), s2) := by
          rw [callL_eqR m o n0 hg hok hrn hA hnr, ← restL_kappa hκ]; exact hLr
        refine ⟨fun K => ⟨_, _, _, _, K, hN, ?_⟩,
          .inr ⟨g, fng, vs, tys, s1, kL, hg, hok, hrn, hA, hnr, hL, .inr ⟨w, s2, hcall, n', hn', _, _, _, hN⟩⟩⟩
        rw [tv_eq]
        refine (hV (rK F K) (F1fr.good_rK F K) _).trans ?_
        rw [rK_call]
        refine TauTo.tau_left (Equiv.Whole.GlueF1.TauTo.tau_both ((hspec _).trans (.of_eq ?_)))
        exact rK_resume F K cv kV (.inr v) _
    · have hN : NoEndF3Fr Ss S1 F m o R P μ1 x1 (entryV dfg b0 dt' args st1)
        { entryL m o g fng vs s1 n0 with run := fun X => (entryL m o g fng vs s1 n0).run (κ X) } κ keepG logK :=
        ⟨hent, hPx1, hE⟩
      refine ⟨fun K => ?_, .inr ⟨g, fng, vs, tys, s1, kL, hg, hok, hrn, hA, hnr, hL, .inl ⟨n0, _, _, _, hN⟩⟩⟩
      obtain ⟨K', h⟩ := hVc K
      exact ⟨_, _, _, _, K', hN, h⟩
  · exact absurd hex (hPx cv hPx0)

end EndsF3Fr

/-! ## The glue -/

/-- **E2 by lockstep with stack memory and `freeze`, `i32 main()`**: `GlueF3.e1_main0_F3` with
`StepF3Fr` at `Orc.zero`; the conclusion is `E2` (as `F1fr.e2_main0_F1fr` is `GlueF1.e1_main0_F1`). -/
theorem e2_main0_F3fr (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
    (q : mcfg dtyp) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hq : Equiv.Corr.lower p = q)
    (hg : q.m_globals = []) (hd : q.m_declarations = []) (hmain : df ∈ q.m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = [])
    (hni : ∀ d ∈ q.m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hnd : (q.m_definitions.map fun d => dc_name (df_prototype d)).Nodup)
    (hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (f : FnId) (fn : Func) (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[], .int 32, false⟩) (hok : entryOK m fn [] {} = true)
    (hgl : m.globals = #[]) (hk : m.kernels = [])
    (hrun : RunHypF3fr p)
    (hlock : ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
      (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      MemF3 μ0 σ2 s1.mem.pushFrame → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → PadG μ0 s1.mem →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va)
          (entryL m Orc.zero f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF3Fr q F m Orc.zero R μ x cv cl) :
    E2 ι p m file := by
  letI : Who := Who.main
  open Equiv.Whole.GlueF1 (tv DivV DivV_of_closed restL) in
  have key : ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f (pure []) Orc.zero)) := by
    obtain ⟨F, fv, pa, s0, h1, hfv, hchk, hfs0, hls0, -, hnull, htab, ⟨μ, hV⟩, hprov⟩ :=
      Equiv.Ops.MemInvInitMain.interpreter_main_entry_F3 (link_all [p] []) q q.m_definitions df hq hg hd rfl
        hba hni hnd hmain hn
    obtain ⟨σ1, va, hal, σ2, hst, f', hf'⟩ := va_ok
      (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
      s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
    -- `initModule` sets the `errno` address (LLVM2Lean `IR/Sem/Run.lean`), and
    -- `accessFree` reads it through each activation's `errnomem` (`IR/Sem/State.lean`,
    -- `St.accessFree_setAddrs` `:1326`): there is no activation before `main`.
    obtain ⟨_, s1, hi, ⟨hh1, ha1, hAF⟩, -⟩ := Equiv.Sim.L.QT.initModule_of_globals
      (I := fun s : St => (s.atexit.handlers = [] ∧ s.active = [] ∧ s.accessFree = true) ∧ s.acts = [])
      hgl hk (fun s _ h => h) (fun s _ h => h)
      (fun s _ h => ⟨⟨h.1.1, h.1.2.1, by
        have h2 := h.1.2.2
        simp only [StG.accessFree, HeapReg.quiet_mem, Bool.true_and, Bool.and_eq_true] at h2
        simp [h.2, h2.1.1]⟩, h.2⟩) Orc.zero St.init ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨μ0, hM, hSB, hNC, hPC, hVB, hNS, hNP⟩ :=
      Equiv.Ops.MemInvInitMain.memInv_init_main0_pushed hgl hk hV Orc.zero s1 hi mainVaT 1 none
        (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _
        (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst)
    have hFT : FunTable q F s0.2.2 :=
      ⟨hnull, fun d hdm => let ⟨fv', h1', h2'⟩ := htab d hdm; ⟨fv', h1', h2'⟩⟩
    obtain ⟨R, ⟨n0, hR0⟩, hRs⟩ := hlock F s0 σ2 va f' s1 μ0 hFT hfs0 hls0 hh1 ha1 hf'
      (Equiv.Ops.MemInvInitMain.memF3_of_init hM hSB hNC hPC hVB hNS hNP) hAF
      hNS (hNP.padG s1.mem)
    let r0 := bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK
    let K := retK df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) Ret
    have hcomb : combine_lists_varargs (df_args df) (mainArgs pa) =
        Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by rw [hargs]; rfl
    have hK := Run_function_va_enter' r0 df CC_Ccc (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 [] (mainArgs pa)
      σ1 σ2 va hcc hpa hcomb hal hst Ret
    have hrv : runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
      congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
    let cvM := entryMainV df b0 s0 σ2 va
    let x0 := mainPos0 df b0 s0 σ2 va
    let clM := entryL m Orc.zero f fn [] s1 n0
    have hReach : ReachFr p F x0 := by
      refine ⟨fv, mainArgs pa, s0, x0, hrv ▸ h1, ?_, .refl _,
        hq ▸ Equiv.Whole.RunHypF3.entryPin_of_entry hg hd ⟨μ, hV⟩ hprov, ⟨pa, rfl⟩⟩
      rw [hq]
      exact ⟨df, b0, [], mainArgs pa, σ1, σ2, va, hmain, hn, hfv, hb0, hcomb, hal, hst, rfl⟩
    have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0 =
        VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa))) Ret) s0 := by
      rw [bind_ret_r]; rfl
    rw [he, mcfg_ctx_internal _ _ _ _ _ _ hfv, bind_bind, hchk] at h1
    simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l] at h1
    have h0 : TauTo (runV p) (ITree.bind (tv F cvM K) mainK) := by
      rw [hrv]
      refine (h1.trans hK).trans (.of_eq ?_)
      simp only [r0, bindRunner, VRunner, tv, cvM, entryMainV, Equiv.Whole.GlueF1.cfg_eq,
        Equiv.Whole.GlueF1.ocfg_some_eq _ _ _ _ _ hb0, bind_bind]
      rfl
    have hnr : NorecOK m f s1 := NorecOK.of_not_mem (by simp [ha1])
    have hcall : (Module.call {} m ⟨.fn f, [], [], {}⟩).run Orc.zero s1 = restL m Orc.zero clM :=
      Equiv.Whole.GlueF1.callL_eq m Orc.zero n0 hf hok hnr
    rw [Glue.runL_nil]
    have hT : ∀ {a b c}, VStepsFrN q F a b → VStepsFrN q F b c → VStepsFrN q F a c := fun a b => a.trans b
    have h1s : ∀ {a b}, VStepFrN q F a b → VStepsFrN q F a b := fun h => .step h (.refl _)
    by_cases hE : ∃ res, EndsF3Fr (VStepsFrN q F) (VStepFrN q F) F m Orc.zero id (fun _ _ => True) (fun _ _ _ => True) μ0 x0 cvM clM res
    · obtain ⟨res, hE⟩ := hE
      cases res with
      | ret v w st' s' μ' y =>
        obtain ⟨hV, ⟨⟨fm, hfm⟩, hls⟩, -, hL, hFB, -, hval, -⟩ :=
          EndsF3Fr.sem (Ss := VStepsFrN q F) (S1 := VStepFrN q F) hT h1s rfl hE
        refine ⟨.fin {} (.ret v), ?_, ?_⟩
        · rw [ObsV_TauTo (h0.trans (TauTo.bind_left (hV K) mainK))]
          refine (ObsV_TauTo (TauTo.bind_left (Run_retK (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) df
            (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 st' v fm hra hfa hfm hls Ret) mainK) _ _).mpr ?_
          show ObsV (ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK) _
          rw [VRun_ret, bind_ret_l]
          simp only [mainK, ITree.pure_eq, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics,
            interp_ret, interp_state_ret, ObsV_Ret, and_self]
        · have hh : s'.atexit.handlers = [] := by rw [hFB.2.2.1]; exact hh1
          rw [Equiv.Sim.L.runAt_of_call hi (hcall.trans hL) hh]
          simp only [Equiv.ObsL, List.nil_append, L.events, L.finish, Agree, End.Agree, true_and]
          exact RetRel_indep μ'.ι ι v w hval
      | ub msg msg' s' =>
        obtain ⟨hV, hL⟩ := EndsF3Fr.sem (Ss := VStepsFrN q F) (S1 := VStepFrN q F) hT h1s rfl hE
        refine ⟨.fin {} .ub, ?_, ?_⟩
        · rw [ObsV_TauTo (h0.trans (TauTo.bind_left (hV K) mainK))]
          have : ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK = raiseUB msg :=
            bind_void _ _
          rw [this]; exact ObsV_raiseUB msg
        · rw [Glue.runAt_of_call_err hi (hcall.trans hL)]
          simp only [Equiv.ObsL, List.nil_append, L.events, L.finish, Agree, End.Agree, and_self]
    · let P := ReachFr p F
      have hPs : ∀ {a b}, P a → VStepsFrN q F a b → P b := fun ha hab => ha.steps (hq ▸ hab)
      have hPx : ∀ {a} (cv : SegV), P a → ¬ Equiv.Whole.RunHypF3fr.ExcusedVGFr (VStepsFrN q F) F a cv :=
        fun cv ha hx => Equiv.Whole.RunHypF3fr.runHypFr_not_excused hrun ha (hq ▸ hx)
      have hN0 : NoEndF3Fr (VStepsFrN q F) (VStepFrN q F) F m Orc.zero R P μ0 x0 cvM clM := ⟨hR0, hReach, hE⟩
      refine ⟨.div fun _ => .ok {}, ?_, ?_⟩
      · have hD : DivV (tv F cvM K) := by
          refine DivV_of_closed (fun t => ∃ μ x cv cl K',
            NoEndF3Fr (VStepsFrN q F) (VStepFrN q F) F m Orc.zero R P μ x cv cl ∧ t = tv F cv K') ?_
            ⟨_, _, _, _, K, hN0, rfl⟩
          rintro t ⟨μ, x, cv, cl, K1, hN, rfl⟩
          obtain ⟨μ', x', cv', cl', K', hN', h⟩ := (noEndF3Fr_step (Ss := VStepsFrN q F) (S1 := VStepFrN q F)
            hT h1s F m Orc.zero R P rfl hRs hPs hPx hN).1 K1
          exact ⟨_, ⟨μ', x', cv', cl', K', hN', rfl⟩, h⟩
        obtain ⟨Y, hY0, hY⟩ := hD
        refine ObsV_div_of_TauTo _ (fun i => ITree.bind (Y i) mainK) (h0.trans (TauTo.bind_left hY0 mainK)) ?_
        intro i
        have := TauTo.bind_left (hY i) mainK
        rwa [bind_tau] at this
      · have hdiv : (Module.call {} m ⟨.fn f, [], [], {}⟩).run Orc.zero s1 = .div Str.empty := by
          rw [Module.call_fn {} m hf,
            run_bind_ret (Equiv.Sim.L.run_enterFn_norec hf hok hnr (by simp [FrameRoom]))]
          exact Equiv.Whole.GlueF3.runBM_divR m Orc.zero
            (fun cl => ∃ μ x cv, NoEndF3Fr (VStepsFrN q F) (VStepFrN q F) F m Orc.zero R P μ x cv cl)
            (fun cl ⟨μ, x, cv, hN⟩ => (noEndF3Fr_step (Ss := VStepsFrN q F) (S1 := VStepFrN q F) hT h1s F m
              Orc.zero R P rfl hRs hPs hPx hN).2)
            ⟨_, _, _, hN0⟩ rfl rfl rfl
        rw [Equiv.Sim.L.ObsL_div (Equiv.Sim.L.runAt_of_call_div hi hdiv)]
        exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ => Iff.rfl⟩
  obtain ⟨oV, hV, hA⟩ := key
  exact ⟨f, pure [], Glue.startL_main0 hmi hf hty, oV, hV, hA⟩

/-- **E2 by lockstep with stack memory and `freeze`, `i32 main(i32, ptr)`**: `GlueF3.e1_main_argc_F3`
with `StepF3Fr` at `Orc.zero`, conclusion `E2`. -/
theorem e2_main_argc_F3fr (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
    (q : mcfg dtyp) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hq : Equiv.Corr.lower p = q)
    (hg : q.m_globals = []) (hd : q.m_declarations = []) (hmain : df ∈ q.m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = [])
    (hni : ∀ d ∈ q.m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hnd : (q.m_definitions.map fun d => dc_name (df_prototype d)).Nodup)
    (hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hlen : (df_args df).length = 2)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (f : FnId) (fn : Func) (hfile : FileOk file) (hargv : file = "todo")
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) (hlpa : fn.paramAttrs.all (· == {}) = true)
    (hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true)
    (hsp : (fn.attrs.meet {}).speculatable = false)
    (hmem : (fn.attrs.meet {}).mem.argKinds = false)
    (hgl : m.globals = #[]) (hk : m.kernels = [])
    (hrun : RunHypF3fr p)
    (hlock : ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      MemF3 μ0 s0.1 s1.mem → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → PadG μ0 s1.mem →
      PtrRel μ0.ι pv (.val pl) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPosArgc df b0 s0 pv) (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (entryL m Orc.zero f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF3Fr q F m Orc.zero R μ x cv cl) :
    E2 ι p m file := by
  letI : Who := Who.main
  open Equiv.Whole.GlueF1 (tv DivV DivV_of_closed restL runBM_run_eq callee_enter) in
  have key : ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV
      (ObsL (runL m f (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file]) Orc.zero)) := by
    obtain ⟨F, fv, pa, s0, h1, hfv, hchk, hfs0, hls0, hpp, hnull, htab, ⟨μ, hV⟩, hprov⟩ :=
      Equiv.Ops.MemInvInitMain.interpreter_main_entry_F3 (link_all [p] []) q q.m_definitions df hq hg hd rfl
        hba hni hnd hmain hn
    obtain ⟨pl, s1, hs1, hh1, ha1, hm1, htg⟩ := Equiv.Sim.L.mainSetupL_argc1 f file hfile hgl hk Orc.zero
    obtain ⟨hAF, hkind⟩ := Equiv.Sim.L.mainSetupL_argc1_af f file hfile hgl hk Orc.zero hs1
    obtain ⟨μ0, hM, hSB, hNC, hpr, hPC, hVB, hNS, hNP⟩ :=
      Equiv.Ops.MemInvInitMain.memInv_init_argc hgl hk hV f file hargv Orc.zero pl s1 hs1
    rw [← hpp] at hpr
    have hFT : FunTable q F s0.2.2 :=
      ⟨hnull, fun d hdm => let ⟨fv', h1', h2'⟩ := htab d hdm; ⟨fv', h1', h2'⟩⟩
    obtain ⟨R, ⟨n0, hR0⟩, hRs⟩ := hlock F s0 pa pl s1 μ0 hFT hfs0 hls0 hh1 ha1 hm1 hkind
      ⟨_, _, hpp⟩ htg (Equiv.Ops.MemInvInitMain.memF3_of_init hM hSB hNC hPC hVB hNS hNP) hAF hNS (hNP.padG s1.mem) hpr
    let cvM := entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0
    let x0 := mainPosArgc df b0 s0 pa
    let clM := entryL m Orc.zero f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n0
    let K := retK df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) Ret
    have hrv : runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
      congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
    have hReach : ReachFr p F x0 := by
      refine ⟨fv, mainArgs pa, s0, x0, hrv ▸ h1, ?_, .refl _,
        hq ▸ Equiv.Whole.RunHypF3.entryPin_of_entry hg hd ⟨μ, hV⟩ hprov, ⟨pa, rfl⟩⟩
      rw [hq]
      exact ⟨df, b0, List.zip (df_args df) (mainArgs pa), [], _, _, _, hmain, hn, hfv, hb0,
        combine_lists_varargs_eq _ _ (by simp [mainArgs, hlen]), alloca_ok _, store_ok _ _, rfl⟩
    have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0 =
        VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa))) Ret) s0 := by
      rw [bind_ret_r]; rfl
    rw [he] at h1
    have h0 : TauTo (runV p) (ITree.bind (tv F cvM K) mainK) := by
      rw [hrv]
      exact h1.trans (TauTo.bind_left (callee_enter F (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa) s0
        df b0 hfv hchk hcc hpa (by simp [mainArgs, hlen]) hb0 Ret) mainK)
    have hcall : (Module.call {} m ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩).run Orc.zero s1 =
        restL m Orc.zero clM :=
      (Equiv.Sim.L.run_call_main_argv hf hty hlpa hnr hsp hmem ha1 (by simp [FrameRoom]) hm1).trans
        (runBM_run_eq m Orc.zero f fn _ _)
    rw [Glue.runL_argv]
    have hT : ∀ {a b c}, VStepsFrN q F a b → VStepsFrN q F b c → VStepsFrN q F a c := fun a b => a.trans b
    have h1s : ∀ {a b}, VStepFrN q F a b → VStepsFrN q F a b := fun h => .step h (.refl _)
    by_cases hE : ∃ res, EndsF3Fr (VStepsFrN q F) (VStepFrN q F) F m Orc.zero id (fun _ _ => True) (fun _ _ _ => True) μ0 x0 cvM clM res
    · obtain ⟨res, hE⟩ := hE
      cases res with
      | ret v w st' s' μ' y =>
        obtain ⟨hV, ⟨⟨fm, hfm⟩, hls⟩, -, hL, hFB, -, hval, -⟩ :=
          EndsF3Fr.sem (Ss := VStepsFrN q F) (S1 := VStepFrN q F) hT h1s rfl hE
        refine ⟨.fin {} (.ret v), ?_, ?_⟩
        · rw [ObsV_TauTo (h0.trans (TauTo.bind_left (hV K) mainK))]
          refine (ObsV_TauTo (TauTo.bind_left (Run_retK (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) df
            (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 st' v fm hra hfa hfm hls Ret) mainK) _ _).mpr ?_
          show ObsV (ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK) _
          rw [VRun_ret, bind_ret_l]
          simp only [mainK, ITree.pure_eq, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics,
            interp_ret, interp_state_ret, ObsV_Ret, and_self]
        · have hh : s'.atexit.handlers = [] := by rw [hFB.2.2.1]; exact hh1
          rw [Equiv.Sim.L.runMainL_of_call hs1 (hcall.trans hL) hh]
          simp only [Equiv.ObsL, L.events, L.finish, Agree, End.Agree, true_and]
          exact RetRel_indep μ'.ι ι v w hval
      | ub msg msg' s' =>
        obtain ⟨hV, hL⟩ := EndsF3Fr.sem (Ss := VStepsFrN q F) (S1 := VStepFrN q F) hT h1s rfl hE
        refine ⟨.fin {} .ub, ?_, ?_⟩
        · rw [ObsV_TauTo (h0.trans (TauTo.bind_left (hV K) mainK))]
          have : ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK = raiseUB msg :=
            bind_void _ _
          rw [this]; exact ObsV_raiseUB msg
        · rw [Glue.runMainL_of_call_err hs1 (hcall.trans hL)]
          simp only [Equiv.ObsL, L.events, L.finish, Agree, End.Agree, and_self]
    · let P := ReachFr p F
      have hPs : ∀ {a b}, P a → VStepsFrN q F a b → P b := fun ha hab => ha.steps (hq ▸ hab)
      have hPx : ∀ {a} (cv : SegV), P a → ¬ Equiv.Whole.RunHypF3fr.ExcusedVGFr (VStepsFrN q F) F a cv :=
        fun cv ha hx => Equiv.Whole.RunHypF3fr.runHypFr_not_excused hrun ha (hq ▸ hx)
      have hN0 : NoEndF3Fr (VStepsFrN q F) (VStepFrN q F) F m Orc.zero R P μ0 x0 cvM clM := ⟨hR0, hReach, hE⟩
      refine ⟨.div fun _ => .ok {}, ?_, ?_⟩
      · have hD : DivV (tv F cvM K) := by
          refine DivV_of_closed (fun t => ∃ μ x cv cl K',
            NoEndF3Fr (VStepsFrN q F) (VStepFrN q F) F m Orc.zero R P μ x cv cl ∧ t = tv F cv K') ?_
            ⟨_, _, _, _, K, hN0, rfl⟩
          rintro t ⟨μ, x, cv, cl, K1, hN, rfl⟩
          obtain ⟨μ', x', cv', cl', K', hN', h⟩ := (noEndF3Fr_step (Ss := VStepsFrN q F) (S1 := VStepFrN q F)
            hT h1s F m Orc.zero R P rfl hRs hPs hPx hN).1 K1
          exact ⟨_, ⟨μ', x', cv', cl', K', hN', rfl⟩, h⟩
        obtain ⟨Y, hY0, hY⟩ := hD
        refine ObsV_div_of_TauTo _ (fun i => ITree.bind (Y i) mainK) (h0.trans (TauTo.bind_left hY0 mainK)) ?_
        intro i
        have := TauTo.bind_left (hY i) mainK
        rwa [bind_tau] at this
      · have hdiv : (Module.call {} m ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩).run Orc.zero s1 =
            .div Str.empty :=
          (Equiv.Sim.L.run_call_main_argv hf hty hlpa hnr hsp hmem ha1 (by simp [FrameRoom]) hm1).trans
            (Equiv.Whole.GlueF3.runBM_divR m Orc.zero
              (fun cl => ∃ μ x cv, NoEndF3Fr (VStepsFrN q F) (VStepFrN q F) F m Orc.zero R P μ x cv cl)
              (fun cl ⟨μ, x, cv, hN⟩ => (noEndF3Fr_step (Ss := VStepsFrN q F) (S1 := VStepFrN q F) hT h1s F m
                Orc.zero R P rfl hRs hPs hPx hN).2)
              ⟨_, _, _, hN0⟩ rfl rfl rfl)
        rw [Equiv.Sim.L.ObsL_div (Equiv.Sim.L.runMainL_of_call_div hs1 hdiv)]
        exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ => Iff.rfl⟩
  obtain ⟨oV, hV, hA⟩ := key
  exact ⟨f, _, Glue.startL_argv hmi hf hty, oV, hV, hA⟩

end Equiv.Whole.GlueF3fr
