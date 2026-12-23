import Equiv.Whole.Glue
import Equiv.Whole.Entry
import Equiv.Sim.VMainF1
import Equiv.Sim.Call
import Equiv.Sim.EntryA

/-!
# F1: the cross-side lockstep through calls

**Status: proved (no `sorry`; propext, Classical.choice, Quot.sound): `call_agree`,
`e1_main0_F1` and `e1_main_argc_F1`. The rule-6 examples are
`ExamplesRunF1`; see `entry_of_F1`.**

`Glue.lean` puts the two block layers together for F0, where `@main` makes no call. Here the
lockstep goes through direct calls of defined functions (F1), including recursion.

## Configurations: block segments

A related pair is a pair of **block segments**: the rest of the current block on each side, inside
the activation of some function.

* `SegV` (Vellvm): the function's graph `bmap`, its varargs pointer `va` and return type `dt`; the
  block entered from (`fr`) and the current block (`cur`); `seg`, the tree of the rest of the
  block; the state `st`; and `s0`, the caller's state at the call. `s0` anchors the frames:
  when the function returns, Vellvm's frames must be back to those of `s0` (`RetFrame`).
* `SegL` (LLVM2Lean): the function `f`/`fn`; `run X`, the run of the rest of the block in the
  current state at the fixed oracle when calls mean `X` (the real run is at
  `X := Module.call {} m`); `fuel`, a bound on the calls left in the block; and `s0`, the
  caller's state at the call (`FrameBack`).

**Why `SegL.run` takes the meaning of calls.** LLVM2Lean's call is a least fixpoint (`callBig`).
With only the runs at `Module.call`, infinite recursion gives equations `x i = thenL (x (i+1)) k`
that runs ending in UB also satisfy, so "both diverge" would not follow. Stating the
LLVM2Lean side of each step for every `X` lets `call_agree` use `callBig_induct_le`. The blocks'
runs are generic in the call (`fnBody cfg m call …`, `code_sim`, `blockStep_call_F1`), so this
costs nothing to discharge. `fuel` makes a block's chain of call/resume steps finite, and
the ends are quiet (`[]`), so a diverging caller diverges with no events (`Str.empty`).
The `l = []` clause on returns is deliberate at F1, where no instruction emits events; a
return or call whose run carries events (`L.events l ≠ ({}, none)`) belongs to the F4+ glue.

At a block entry the Vellvm segment is `denote_block b fr va` (`entryV`, `jumpV`) and the
LLVM2Lean segment is the run of `blockStep (fnBody …)` (`blockL`). As in `Glue.lean`, Vellvm
evaluates the target's phis at block entry and LLVM2Lean at the jump, so a pair at a block entry
is "Vellvm before the phis, LLVM2Lean after them".

## One step: `StepF1`

The Vellvm half of every alternative holds for **every runner whose call handler is the
program's own `mcfg_ctx F`** (a runner with another handler gives no
`CallSpec` for the program's calls). `excRunner`/`bindRunner` around `VRunner (mcfg_ctx F)` are
such runners. From a related pair, the segment

1. **returns** `v`/`w` on both sides, quietly, with `ValRel ι dt v w`, Vellvm's frames back to
   the caller's (`RetFrame`) and LLVM2Lean's active functions, activations and exit handlers back
   to the caller's (`FrameBack`);
2. raises **UB** on both sides, quietly;
3. **jumps** on both sides to a target block of the same function, quietly, and the two block
   entries are related;
4. reaches a **call** of a defined function on both sides: Vellvm's segment reaches the call
   event `Call dt' cc fv args` with continuation `kV`, `fv` being `dfg`'s address; LLVM2Lean's
   segment's run is the callee's `Module.call` run bound to a continuation `kL` (the shape of
   `L.blockStep_call_fn`, with `beginCall_F1` and `resumeI_F1` inside `kL`). Then
   * the callee's entries are related (`entryV`/`entryL`), with the callee's entry conditions
     (`entryOK`, `NorecOK`) and the Vellvm side's `Run_function_enter` conditions;
   * for every callee return that alternative 1 would produce (`ValRel ι dt' v w`, frames back),
     the continuations `kV (.inr v)` (after `retSt`) and `kL (.ret w)` are related again. This is
     `call_sim`, parametrised by the callee's result.
     `call_sim` is generic over `call`; `Module.call cfg m` is the instance.

**Return postcondition = resume premise**: alternative 1, the first
disjunct of `call_agree` and the resume premise of alternative 4 carry the same facts: Vellvm's
frame stack and local stack shape (`RetFrame`), Vellvm's global environment unchanged (F1 has no
global writes), LLVM2Lean's active functions, activations, exit handlers and memory frames back
(`FrameBack`; `enterSt_frame` with `leaveU_ret_F1`). For a `tail` call (`blockStep_call_F1_tail`)
`s1` is the hidden state `s.setMem (s.hideMem true)`; hiding changes only block metadata, so
its memory frames are the caller's, and `kL` reveals.

So the theorem, not the hypothesis, supplies the callee's behaviour: by induction on the depth
of the run for the finite cases, and by the complement for divergence.

## Results

* `call_agree`: from related callee entries, both calls return related values with the frames
  back, or both raise UB, or both **diverge** (Vellvm: an infinite chain of guarded steps,
  `DivV`, whatever the continuation; LLVM2Lean: `.div Str.empty`). Divergence may happen in a
  nested call at any depth, and infinite recursion is divergence on both sides (with
  `SemCfg := {}` LLVM2Lean has no stack budget, `FrameRoom` is `True`, `Call.lean:189`).
* `e1_main0_F1` (`i32 main()`): `E1` for a program with several definitions, from a relation `R`
  closed under `StepF1` that relates `@main`'s entries.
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
open Equiv.Bridge (PtrMap ValRel)
open Vellvm.Utils.StringUtil (Show)

namespace Equiv.Whole.GlueF1
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Configurations -/

/-- A Vellvm block segment (see the module docstring). -/
structure SegV where
  bmap : rmap (block dtyp)
  va : Option ptr
  dt : dtyp
  fr : block_id
  cur : block_id
  seg : CFGtop (block_id ⊕ dvalue)
  st : FusedS
  s0 : FusedS

/-- An LLVM2Lean block segment (see the module docstring). -/
structure SegL where
  f : FnId
  fn : Func
  /-- The run of the rest of the block when calls mean `X` (the real run is at `X := Module.call {} m`;
  `call_agree`'s divergence goes through `callBig`'s fixpoint induction, at every approximant). -/
  run : (CallTarget → M Ret) → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)
  /-- A bound on the calls left in the current block: it decreases at each resume. -/
  fuel : Nat
  s0 : St

/-- LLVM2Lean's frames are back to those of the caller's state `s0`. -/
def FrameBack (s0 s : St) : Prop :=
  s.active = s0.active ∧ s.acts = s0.acts ∧ s.atexit = s0.atexit ∧ s.mem.frames = s0.mem.frames

/-- The run of LLVM2Lean's block at jump `j` of function `f` (`fn`) of `m`, in state `s`. -/
def blockL (m : Module) (o : Orc) (f : FnId) (fn : Func) (j : Label × Env) (s : St)
    (X : CallTarget → M Ret) : FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St) :=
  haveI : Who := Who.main
  (blockStep (fnBody {} m X f fn j)).run o s

/-- Vellvm's segment after a jump of `cv` to `tgt` (block `b`), in state `st`. -/
def jumpV (cv : SegV) (tgt : block_id) (b : block dtyp) (st : FusedS) : SegV :=
  { cv with fr := cv.cur, cur := tgt, seg := denote_block b cv.cur cv.va, st := st }

/-- Vellvm's entry segment of the callee `dfg` (graph entry block `b0`), called at return type
`dt` with `args` from state `s1` (`Run_function_enter`). -/
def entryV (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp) (dt : dtyp)
    (args : List (dtyp × dvalue)) (s1 : FusedS) : SegV where
  bmap := ocfg_map (blks (df_instrs dfg))
  va := some (callVa s1)
  dt := dt
  fr := init (df_instrs dfg)
  cur := init (df_instrs dfg)
  seg := denote_block b0 (init (df_instrs dfg)) (some (callVa s1))
  st := callSt s1 dfg args
  s0 := s1

/-- LLVM2Lean's entry segment of the callee `g` (`fng`) with arguments `vs` from state `s1`
(`L.run_call_ret`: `enterFn` then the entry block). -/
def entryL (m : Module) (o : Orc) (g : FnId) (fng : Func) (vs : List Val) (s1 : St) (n : Nat) :
    SegL where
  f := g
  fn := fng
  run := blockL m o g fng (0, vs.toArray) (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s1)
  fuel := n
  s0 := s1

/-- The run of LLVM2Lean's call of `g` with arguments `vs` (types `tys`) in state `s`. -/
def callL (m : Module) (o : Orc) (g : FnId) (vs : List Val) (tys : List Ty) (s : St) :
    FVM.T Event (Except Outcome Ret × St) :=
  haveI : Who := Who.main
  (Module.call {} m ⟨.fn g, vs, tys, {}⟩).run o s

/-- A run `x` of a callee, then `kL` on its result (`Equiv.Sim.Call.thenK`, the shape
of `blockStep_call_F1`); an error stops. -/
def thenL {α : Type} (x : FVM.T Event (Except Outcome Ret × St))
    (kL : Ret → St → FVM.T Event (Except Outcome α × St)) : FVM.T Event (Except Outcome α × St) :=
  x >>= fun p => match p with
    | (.ok r, s₂) => kL r s₂
    | (.error e, s₂) => .ret [] (.error e, s₂)

/-- `thenL` is `Equiv.Sim.Call.thenK`. -/
theorem thenL_eq_thenK {α : Type} (x : FVM.T Event (Except Outcome Ret × St))
    (kL : Ret → St → FVM.T Event (Except Outcome α × St)) :
    thenL x kL = Equiv.Sim.Call.thenK x kL := rfl

/-! ## One step -/

/-- A property of Vellvm runners. The F1 glue is stated for the runners of a program's own call
context (`ctxEq`); the variants `…G` take any property `P F` that the runners `rK F K` of a function
body have (e.g. `ctxEq F` plus Vellvm's draw law, for the freeze-poison glue of `F1fr.lean`). -/
abbrev RunP : Type 1 := ∀ {T O : Type}, Runner T O → Prop

/-- The runners whose call handler is the program's own `mcfg_ctx F`. -/
abbrev ctxEq (F : Vellvm.Utils.IntMaps.IntMap function_denotation) : RunP := fun r => @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F)

/-- **One step of a related pair of segments** (see the module docstring), for the program whose
Vellvm functions are `F` and LLVM2Lean module is `m`, at oracle `o`. -/
def StepF1 (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module) (o : Orc)
    (R : SegV → SegL → Prop) (cv : SegV) (cl : SegL) : Prop :=
  -- 1. return
  (∃ (v : dvalue) (w : Val) (st' : FusedS) (s' : St),
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) ∧
    Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
    (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) ∧
    FrameBack cl.s0 s' ∧ ValRel ι cv.dt v w) ∨
  -- 2. UB
  (∃ (msg : string) (msg' : String) (s' : St),
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
    (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
  -- 3. jump
  (∃ (tgt : block_id) (b : block dtyp) (st' : FusedS) (j' : Label × Env) (s' : St),
    RM.find tgt cv.bmap = some b ∧
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inl tgt)) st')) ∧
    (∀ X, cl.run X = .ret [] (.ok (.inl j'), s')) ∧
    ∃ n, R (jumpV cv tgt b st') { cl with run := blockL m o cl.f cl.fn j' s', fuel := n }) ∨
  -- 4. call of a defined function
  (∃ (dt' : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 : FusedS)
      (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp)
      (g : FnId) (fng : Func) (vs : List Val) (tys : List Ty) (s1 : St)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
    -- Vellvm: the segment reaches the call event; the callee is `dfg`, entered normally
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → ∀ k : block_id ⊕ dvalue → CFGtop T,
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
    -- LLVM2Lean: the segment's run is the callee's run, then `kL`
    m.funcs[g]? = some fng ∧ Equiv.Sim.L.entryOKa m fng vs {} = true ∧ NorecOK m g s1 ∧
    (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) ∧
    -- the callee's entries are related
    (∃ n, R (entryV dfg b0 dt' args st1) (entryL m o g fng vs s1 n)) ∧
    -- `call_sim`: every related return resumes to a related pair
    (∀ (v : dvalue) (w : Val) (st2 : FusedS) (fm : Vellvm.Semantics.Implementations.Memory.Frame)
        (s2 : St),
      ValRel ι dt' v w →
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
      st2.2.1.2 = st1.2.1.1 :: st1.2.1.2 → st2.2.2 = st1.2.2 → FrameBack s1 s2 →
      ∃ n < cl.fuel, R { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n }))

/-- `StepF1` over the runners satisfying `P F` instead of `r.ctx = mcfg_ctx F`, for the program whose
Vellvm functions are `F` and LLVM2Lean module is `m`, at oracle `o`. -/
def StepF1G (P : Vellvm.Utils.IntMaps.IntMap function_denotation → RunP) (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module) (o : Orc)
    (R : SegV → SegL → Prop) (cv : SegV) (cl : SegL) : Prop :=
  -- 1. return
  (∃ (v : dvalue) (w : Val) (st' : FusedS) (s' : St),
    (∀ {T O : Type} (r : Runner T O), P F r → ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) ∧
    Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
    (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) ∧
    FrameBack cl.s0 s' ∧ ValRel ι cv.dt v w) ∨
  -- 2. UB
  (∃ (msg : string) (msg' : String) (s' : St),
    (∀ {T O : Type} (r : Runner T O), P F r → ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
    (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
  -- 3. jump
  (∃ (tgt : block_id) (b : block dtyp) (st' : FusedS) (j' : Label × Env) (s' : St),
    RM.find tgt cv.bmap = some b ∧
    (∀ {T O : Type} (r : Runner T O), P F r → ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inl tgt)) st')) ∧
    (∀ X, cl.run X = .ret [] (.ok (.inl j'), s')) ∧
    ∃ n, R (jumpV cv tgt b st') { cl with run := blockL m o cl.f cl.fn j' s', fuel := n }) ∨
  -- 4. call of a defined function
  (∃ (dt' : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 : FusedS)
      (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp)
      (g : FnId) (fng : Func) (vs : List Val) (tys : List Ty) (s1 : St)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
    -- Vellvm: the segment reaches the call event; the callee is `dfg`, entered normally
    (∀ {T O : Type} (r : Runner T O), P F r → ∀ k : block_id ⊕ dvalue → CFGtop T,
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
    -- LLVM2Lean: the segment's run is the callee's run, then `kL`
    m.funcs[g]? = some fng ∧ Equiv.Sim.L.entryOKa m fng vs {} = true ∧ NorecOK m g s1 ∧
    (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) ∧
    -- the callee's entries are related
    (∃ n, R (entryV dfg b0 dt' args st1) (entryL m o g fng vs s1 n)) ∧
    -- `call_sim`: every related return resumes to a related pair
    (∀ (v : dvalue) (w : Val) (st2 : FusedS) (fm : Vellvm.Semantics.Implementations.Memory.Frame)
        (s2 : St),
      ValRel ι dt' v w →
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
      st2.2.1.2 = st1.2.1.1 :: st1.2.1.2 → st2.2.2 = st1.2.2 → FrameBack s1 s2 →
      ∃ n < cl.fuel, R { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n }))


theorem StepF1_iff (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module) (o : Orc)
    (R : SegV → SegL → Prop) (cv : SegV) (cl : SegL) :
    StepF1 ι F m o R cv cl ↔ StepF1G (fun F => ctxEq F) ι F m o R cv cl := Iff.rfl

/-! ## Calls -/

/-- **Silent divergence of a tree**: an infinite chain of guarded steps (`ObsV_div_of_TauTo`). -/
def DivV {E : Type → Type} {X : Type} (t : itree E X) : Prop :=
  ∃ Y : Nat → itree E X, TauTo t (Y 0) ∧ ∀ i, TauTo (Y i) (Tau (Y (i + 1)))

section LDivSec
open Lean.Order
/-- A quiet step of LLVM2Lean segments that never ends. -/
def DivStepL (m : Module) (o : Orc) (D : SegL → Prop) (cl : SegL) : Prop :=
  (∃ j' s', (∀ X, cl.run X = .ret [] (.ok (.inl j'), s')) ∧
      ∃ n, D { cl with run := blockL m o cl.f cl.fn j' s', fuel := n }) ∨
  (∃ (g : FnId) (fng : Func) (vs : List Val) (tys : List Ty) (s1 : St)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
    m.funcs[g]? = some fng ∧ Equiv.Sim.L.entryOKa m fng vs {} = true ∧ NorecOK m g s1 ∧
    (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) ∧
    ((∃ n, D (entryL m o g fng vs s1 n)) ∨
     (∃ w s2, callL m o g vs tys s1 = .ret [] (.ok (.ret w), s2) ∧
        ∃ n < cl.fuel, D { cl with run := fun X => kL X (.ret w) s2, fuel := n })))

theorem le_bot_of_le_bot {α : Type} {x : FVM.T Event α} (h : x ⊑ .div Str.empty) :
    ∃ s, x = .div s ∧ s ⊑ Str.empty := by
  cases x with
  | ret l a => cases h
  | div s => exact ⟨s, rfl, T.div_le_div.mp h⟩

theorem thenL_le_bot {α : Type} {x : FVM.T Event (Except Outcome Ret × St)}
    {kL : Ret → St → FVM.T Event (Except Outcome α × St)} (h : x ⊑ .div Str.empty) :
    thenL x kL ⊑ .div Str.empty := by
  obtain ⟨s, rfl, hs⟩ := le_bot_of_le_bot h
  exact T.div_le_div.mpr hs

/-- The entries of LLVM2Lean calls whose segment is in `D` (for `callL_div`). -/
def GoodL (m : Module) (o : Orc) (D : SegL → Prop) (e : CallTarget × St) : Prop :=
  ∃ g fng vs tys n, e.1 = ⟨.fn g, vs, tys, {}⟩ ∧ m.funcs[g]? = some fng ∧
    Equiv.Sim.L.entryOKa m fng vs {} = true ∧ NorecOK m g e.2 ∧ D (entryL m o g fng vs e.2 n)

/-- The block loop of `f` at an approximant `X` of the calls diverges from every segment in `D`,
when `X` diverges at every `GoodL` entry. -/
theorem loopL_div (m : Module) (o : Orc) (D : SegL → Prop)
    (hD : ∀ cl, D cl → DivStepL m o D cl) (X : CallTarget → M Ret)
    (hXle : X ⊑ (haveI : Who := Who.main; callBig (sem {} m)))
    (hPX : ∀ e, GoodL m o D e → (haveI : Who := Who.main; (X e.1).run o e.2) ⊑ .div Str.empty)
    (g : FnId) (fng : Func) :
    ∀ p : (Label × Env) × St, (∃ cl, D cl ∧ cl.f = g ∧ cl.fn = fng ∧ cl.run = blockL m o g fng p.1 p.2) →
      (haveI : Who := Who.main;
        iter (SemM.cstep (fun j => blockStep (fnBody {} m X g fng j)) o) p) ⊑ .div Str.empty := by
  letI : Who := Who.main
  let BS : ((Label × Env) × St) → Prop := fun p =>
    ∃ cl, D cl ∧ cl.f = g ∧ cl.fn = fng ∧ cl.run = blockL m o g fng p.1 p.2
  show ∀ p, BS p → _
  refine iter.fixpoint_induct _ (fun Y => ∀ p, BS p → Y p ⊑ (T.div Str.empty : T Event (Except Outcome Ret × St)))
    (admissible_pi _ fun p =>
      adm_at p (P := fun x : T Event _ => BS p → x ⊑ .div Str.empty)
        fun c hc h hs => csup_le hc fun y hy => h y hy hs) ?_
  intro Y hY p ⟨cl, hcl, hf, hfn, hrun⟩
  show (SemM.cstep _ o p >>= kont Y) ⊑ _
  have hstep : (blockStep (fnBody {} m X g fng p.1)).run o p.2 = cl.run X := by
    rw [hrun]; rfl
  simp only [SemM.cstep, hstep]
  clear hstep hrun
  -- strong induction on the fuel of the segment
  induction hfu : cl.fuel using Nat.strongRecOn generalizing cl with
  | _ k ih =>
  rcases hD cl hcl with ⟨j', s', hr, n', hD'⟩ | ⟨g', fng', vs', tys', s1', kL, hg', hok', hnr', hr, hcall⟩
  · rw [hr X]
    simp only [T.map_ret, route, T.ret_bind, kont_inl, T.prepend_nil]
    exact hY _ ⟨_, hD', hf, hfn, by simp only [hf, hfn]⟩
  · rw [hr X]
    rcases hcall with ⟨n', hent'⟩ | ⟨w, s2, hcl2, n', hn', hD'⟩
    · have h1 := hPX (⟨.fn g', vs', tys', {}⟩, s1') ⟨g', fng', vs', tys', n', rfl, hg', hok', hnr', hent'⟩
      obtain ⟨s, hs, hsle⟩ := le_bot_of_le_bot (thenL_le_bot (kL := kL X) h1)
      rw [hs]; exact T.div_le_div.mpr hsle
    · have hle := SemM.run_le (hXle ⟨.fn g', vs', tys', {}⟩) o s1'
      have hmc : (callBig (sem {} m) ⟨.fn g', vs', tys', {}⟩).run o s1' =
          .ret [] (.ok (.ret w), s2) := hcl2
      rw [hmc] at hle
      cases hx : (X ⟨.fn g', vs', tys', {}⟩).run o s1' with
      | div s =>
        rw [hx] at hle
        have : s ⊑ Str.empty := T.div_le_ret.mp hle
        simp only [thenL, T.div_bind]
        exact T.div_le_div.mpr this
      | ret l a =>
        rw [hx] at hle
        have := T.eq_of_ret_le hle
        cases this
        simp only [thenL, T.ret_bind, T.prepend_nil]
        exact ih n' (hfu ▸ hn') { cl with run := fun X => kL X (.ret w) s2, fuel := n' } hD' hf hfn rfl

/-- LLVM2Lean's calls diverge at every `GoodL` entry, when `D` only steps quietly. -/
theorem callL_good_div (m : Module) (o : Orc) (D : SegL → Prop)
    (hD : ∀ cl, D cl → DivStepL m o D cl) :
    ∀ e, GoodL m o D e → (haveI : Who := Who.main; (Module.call {} m e.1).run o e.2) ⊑ .div Str.empty := by
  letI : Who := Who.main
  let P : (CallTarget → M Ret) → Prop := fun X =>
    ∀ e : CallTarget × St, GoodL m o D e → (X e.1).run o e.2 ⊑ .div Str.empty
  show P (Module.call {} m)
  refine callBig_induct_le (sem {} m) P ?_ ?_
  · refine admissible_pi _ fun e => ?_
    exact adm_at e.1 (P := fun x : M Ret => GoodL m o D e → x.run o e.2 ⊑ .div Str.empty)
      fun c hc h hge => SemM.adm_run (Q := fun y => y ⊑ .div Str.empty)
        (fun c' hc' h' => csup_le hc' h') o e.2 c hc (fun x hx => h x hx hge)
  · intro X hXle hPX e ⟨g, fng, vs, tys, n, he, hg, hok, hnr, hent⟩
    obtain ⟨c, s1⟩ := e
    simp only at he hnr hent ⊢
    subst he
    rw [init_iter_fn {} m X hg vs tys {}, run_bind_ret (Equiv.Sim.L.run_enterFn_norecA hg hok hnr
      (by simp [FrameRoom])), runBM, SemM.run_iter]
    exact loopL_div m o D hD X hXle hPX g fng _ ⟨entryL m o g fng vs s1 n, hent, rfl, rfl, rfl⟩

/-- **LLVM2Lean's call diverges silently** from an entry in `D`, when `D` only steps quietly. -/
theorem callL_div (m : Module) (o : Orc) (D : SegL → Prop)
    (hD : ∀ cl, D cl → DivStepL m o D cl)
    {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St} {n : Nat}
    (hg : m.funcs[g]? = some fng) (hok : Equiv.Sim.L.entryOKa m fng vs {} = true) (hnr : NorecOK m g s1)
    (hent : D (entryL m o g fng vs s1 n)) :
    callL m o g vs tys s1 = .div Str.empty :=
  PartialOrder.rel_antisymm
    (callL_good_div m o D hD (⟨.fn g, vs, tys, {}⟩, s1) ⟨g, fng, vs, tys, n, rfl, hg, hok, hnr, hent⟩)
    (T.bot_le _)

/-- **LLVM2Lean's block loop diverges silently** from a segment in `D` at the real calls (for an
entry not through `entryOK`, as `main(argc, argv)`'s). -/
theorem runBM_div (m : Module) (o : Orc) (D : SegL → Prop)
    (hD : ∀ cl, D cl → DivStepL m o D cl) {f : FnId} {fn : Func} {j : Label × Env} {s : St}
    {cl : SegL} (hcl : D cl) (hf : cl.f = f) (hfn : cl.fn = fn) (hrun : cl.run = blockL m o f fn j s) :
    (haveI : Who := Who.main; (runBM (fnBody {} m (Module.call {} m) f fn) j).run o s) = .div Str.empty := by
  letI : Who := Who.main
  refine PartialOrder.rel_antisymm ?_ (T.bot_le _)
  rw [runBM, SemM.run_iter]
  exact loopL_div m o D hD (Module.call {} m) (PartialOrder.rel_refl)
    (callL_good_div m o D hD) f fn (j, s) ⟨cl, hcl, hf, hfn, hrun⟩

end LDivSec

/-! ## Vellvm trees of segments -/

/-- The graph's continuation after a block of `cur` (`denote_ocfg_map_some`). -/
def ocfgK (bmap : rmap (block dtyp)) (va : Option ptr) (cur : block_id) :
    block_id ⊕ dvalue → CFGtop ((block_id × block_id) ⊕ dvalue) := fun bd => match bd with
  | .inr dv => ITree.Ret (.inr dv)
  | .inl tgt => ITree.Tau (denote_ocfg_map bmap va (cur, tgt))

/-- The function's continuation after its graph (`denote_cfg_map`). -/
def cfgK : (block_id × block_id) ⊕ dvalue → CFGtop dvalue := fun r => match r with
  | .inl bid => raise (string% "Can't find block in denote_cfg " ++ Show.show bid.2)
  | .inr uv => ITree.Ret uv

theorem ocfg_some_eq (bmap : rmap (block dtyp)) (va : Option ptr) (f s : block_id) (b : block dtyp)
    (h : RM.find s bmap = some b) :
    denote_ocfg_map bmap va (f, s) = ITree.bind (denote_block b f va) (ocfgK bmap va s) := by
  rw [denote_ocfg_map_some bmap va f s b h]; congr 1; funext bd; cases bd <;> rfl

theorem cfg_eq (bmap : rmap (block dtyp)) (c : cfg dtyp) (va : Option ptr) :
    denote_cfg_map bmap c va = ITree.bind (denote_ocfg_map bmap va (init c, init c)) cfgK := by
  rw [denote_cfg_map_eq]; congr 1; funext r; cases r <;> rfl

/-- The runner of a function body under `run_exc`, then `K`. -/
abbrev rK (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type}
    (K : exc ⊕ dvalue → CFGtop T) : Runner dvalue (FusedS × T) :=
  excRunner (VRunner (mcfg_ctx F) T) K

/-- Vellvm's tree of a segment inside its function, the function's result going to `K`. -/
def tv (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type} (cv : SegV)
    (K : exc ⊕ dvalue → CFGtop T) : MCFGbot (FusedS × T) :=
  VRun (mcfg_ctx F) (ITree.bind (run_exc (ITree.bind (ITree.bind cv.seg (ocfgK cv.bmap cv.va cv.cur)) cfgK)) K) cv.st

theorem tv_eq (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type} (cv : SegV)
    (K : exc ⊕ dvalue → CFGtop T) :
    tv F cv K = (rK F K).run (ITree.bind cv.seg (fun x => ITree.bind (ocfgK cv.bmap cv.va cv.cur x) cfgK)) cv.st := by
  simp only [tv, rK, excRunner, VRunner, bind_bind]

theorem rK_ret (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type}
    (K : exc ⊕ dvalue → CFGtop T) (bmap : rmap (block dtyp)) (va : Option ptr) (cur : block_id)
    (v : dvalue) (st : FusedS) :
    (rK F K).run (ITree.bind (ocfgK bmap va cur (.inr v)) cfgK) st = VRun (mcfg_ctx F) (K (.inr v)) st := by
  simp only [rK, excRunner, VRunner, ocfgK, cfgK, bind_ret_l, run_exc_ret]

theorem rK_jump (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type}
    (K : exc ⊕ dvalue → CFGtop T) (cv : SegV) (tgt : block_id) (b : block dtyp) (st' : FusedS)
    (hb : RM.find tgt cv.bmap = some b) :
    (rK F K).run (ITree.bind (ocfgK cv.bmap cv.va cv.cur (.inl tgt)) cfgK) st' =
      ITree.Tau (tv F (jumpV cv tgt b st') K) := by
  simp only [ocfgK, bind_tau, (rK F K).tau]
  rw [ocfg_some_eq _ _ _ _ _ hb]
  rfl

theorem rK_call (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type}
    (K : exc ⊕ dvalue → CFGtop T) (c : CallE (exc ⊕ dvalue)) (k2 : exc ⊕ dvalue → CFGtop dvalue)
    (s : FusedS) :
    (rK F K).run (Vis (.inl1 c) k2) s =
      ITree.Tau (VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F c) (fun y => ITree.bind (ITree.Tau (run_exc (k2 y))) K)) s) := by
  simp only [rK, excRunner, VRunner, run_exc_vis, exc_of_event, bind_vis]
  exact VRun_call_event _ c _ s

theorem rK_resume (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type}
    (K : exc ⊕ dvalue → CFGtop T) (cv : SegV) (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue))
    (y : exc ⊕ dvalue) (s : FusedS) :
    VRun (mcfg_ctx F) (ITree.bind (ITree.Tau (run_exc (ITree.bind (kV y)
      (fun x => ITree.bind (ocfgK cv.bmap cv.va cv.cur x) cfgK)))) K) s =
      ITree.Tau (tv F { cv with seg := kV y, st := s } K) := by
  simp only [bind_tau, VRun_tau, tv, bind_bind]

/-- Entering a callee: Vellvm's call tree reaches the callee's entry segment. -/
theorem callee_enter (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type}
    (dt : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue)) (st1 : FusedS)
    (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hfv : lookup_defn fv F = some (denote_function dfg))
    (hchk : Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ())
    (hcc : cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true)
    (hpa : (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true)
    (hlen : (df_args dfg).length = args.length)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (k : exc ⊕ dvalue → CFGtop T) :
    TauTo (VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call dt cc fv args)) k) st1)
      (tv F (entryV dfg b0 dt args st1) (retK dfg dt args k)) := by
  rw [mcfg_ctx_internal _ _ _ _ _ _ hfv, bind_bind, hchk]
  simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l]
  refine (Run_function_enter (VRunner (mcfg_ctx F) T) dfg cc dt args st1 hcc hpa hlen k).trans (.of_eq ?_)
  simp only [VRunner, tv, entryV, cfg_eq, ocfg_some_eq _ _ _ _ _ hb0]


theorem TauTo.tau_both {E : Type → Type} {X : Type} {t u : itree E X} (h : TauTo t u) :
    TauTo (ITree.Tau t) (ITree.Tau u) := by
  induction h with
  | refl => exact .refl _
  | tau _ ih => exact .tau ih

/-- The rest of LLVM2Lean's function after a block result: the loop goes on at a jump. -/
def contL (m : Module) (o : Orc) (f : FnId) (fn : Func) :
    Except Outcome ((Label × Env) ⊕ Ret) × St → FVM.T Event (Except Outcome Ret × St)
  | (.ok (.inl j), s) => haveI : Who := Who.main; (runBM (fnBody {} m (Module.call {} m) f fn) j).run o s
  | (.ok (.inr r), s) => .ret [] (.ok r, s)
  | (.error e, s) => .ret [] (.error e, s)

/-- LLVM2Lean's run of the rest of a segment's function. -/
def restL (m : Module) (o : Orc) (cl : SegL) : FVM.T Event (Except Outcome Ret × St) :=
  haveI : Who := Who.main
  cl.run (Module.call {} m) >>= contL m o cl.f cl.fn

theorem runBM_run_eq (m : Module) (o : Orc) (f : FnId) (fn : Func) (j : Label × Env) (s : St) :
    (haveI : Who := Who.main; (runBM (fnBody {} m (Module.call {} m) f fn) j).run o s) =
      blockL m o f fn j s (haveI : Who := Who.main; Module.call {} m) >>= contL m o f fn := by
  letI : Who := Who.main
  rw [runBM_unfold, SemM.run_bind]
  unfold blockL
  congr 1; funext p
  obtain ⟨r, s'⟩ := p
  cases r with
  | error e => rfl
  | ok a => cases a <;> rfl

theorem restL_blockL (m : Module) (o : Orc) (cl : SegL) (j : Label × Env) (s : St) (n : Nat) :
    restL m o { cl with run := blockL m o cl.f cl.fn j s, fuel := n } =
      (haveI : Who := Who.main; (runBM (fnBody {} m (Module.call {} m) cl.f cl.fn) j).run o s) := by
  rw [runBM_run_eq]; rfl

theorem callL_eq (m : Module) (o : Orc) {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty}
    {s1 : St} (n : Nat) (hg : m.funcs[g]? = some fng) (hok : Equiv.Sim.L.entryOKa m fng vs {} = true)
    (hnr : NorecOK m g s1) :
    callL m o g vs tys s1 = restL m o (entryL m o g fng vs s1 n) := by
  letI : Who := Who.main
  unfold callL
  rw [Module.call_fn {} m hg, run_bind_ret (Equiv.Sim.L.run_enterFn_norecA hg hok hnr (by simp [FrameRoom]))]
  exact runBM_run_eq m o g fng _ _

/-- The finite outcomes of a related pair. -/
inductive Res where
  | ret (v : dvalue) (w : Val) (st' : FusedS) (s' : St)
  | ub (msg : string) (msg' : String) (s' : St)

/-- **A related pair that ends**, by a finite derivation through its jumps and calls. -/
inductive Ends (P : Vellvm.Utils.IntMaps.IntMap function_denotation → RunP) (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) : SegV → SegL → Res → Prop
  | ret {cv : SegV} {cl : SegL} {v : dvalue} {w : Val} {st' : FusedS} {s' : St} :
      (∀ {T O : Type} (r : Runner T O), P F r → ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) →
      Glue.RetFrame cv.s0 st' → st'.2.2 = cv.s0.2.2 →
      (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) →
      FrameBack cl.s0 s' → ValRel ι cv.dt v w → Ends P ι F m o cv cl (.ret v w st' s')
  | ub {cv : SegV} {cl : SegL} {msg : string} {msg' : String} {s' : St} :
      (∀ {T O : Type} (r : Runner T O), P F r → ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) →
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) → Ends P ι F m o cv cl (.ub msg msg' s')
  | jump {cv : SegV} {cl : SegL} {tgt : block_id} {b : block dtyp} {st' : FusedS} {j' : Label × Env}
      {s' : St} {n : Nat} {res : Res} :
      RM.find tgt cv.bmap = some b →
      (∀ {T O : Type} (r : Runner T O), P F r → ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inl tgt)) st')) →
      (∀ X, cl.run X = .ret [] (.ok (.inl j'), s')) →
      Ends P ι F m o (jumpV cv tgt b st') { cl with run := blockL m o cl.f cl.fn j' s', fuel := n } res →
      Ends P ι F m o cv cl res
  | callRet {cv : SegV} {cl : SegL} {dt' : dtyp} {cc : cconv} {fv : dvalue} {args : List (dtyp × dvalue)}
      {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 : FusedS}
      {dfg : definition dtyp (cfg dtyp)} {b0 : block dtyp}
      {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
      {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
      {n n' : Nat} {v : dvalue} {w : Val} {st2 : FusedS} {s2 : St}
      {fm : Vellvm.Semantics.Implementations.Memory.Frame} {res : Res} :
      (∀ {T O : Type} (r : Runner T O), P F r → ∀ k : block_id ⊕ dvalue → CFGtop T,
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
      m.funcs[g]? = some fng → Equiv.Sim.L.entryOKa m fng vs {} = true → NorecOK m g s1 →
      (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) →
      Ends P ι F m o (entryV dfg b0 dt' args st1) (entryL m o g fng vs s1 n) (.ret v w st2 s2) →
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
      Ends P ι F m o { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n' } res →
      Ends P ι F m o cv cl res
  | callUB {cv : SegV} {cl : SegL} {dt' : dtyp} {cc : cconv} {fv : dvalue} {args : List (dtyp × dvalue)}
      {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 : FusedS}
      {dfg : definition dtyp (cfg dtyp)} {b0 : block dtyp}
      {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
      {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
      {n : Nat} {msg : string} {msg' : String} {s2 : St} :
      (∀ {T O : Type} (r : Runner T O), P F r → ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st)
          (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)) →
      lookup_defn fv F = some (denote_function dfg) →
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () →
      cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true →
      (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true →
      (df_args dfg).length = args.length →
      RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 →
      m.funcs[g]? = some fng → Equiv.Sim.L.entryOKa m fng vs {} = true → NorecOK m g s1 →
      (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) →
      Ends P ι F m o (entryV dfg b0 dt' args st1) (entryL m o g fng vs s1 n) (.ub msg msg' s2) →
      Ends P ι F m o cv cl (.ub msg msg' s2)

/-- What an ending pair means on both sides. -/
def Sem (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module) (o : Orc)
    (cv : SegV) (cl : SegL) : Res → Prop
  | .ret v w st' s' =>
    (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), TauTo (tv F cv K) (VRun (mcfg_ctx F) (K (.inr v)) st')) ∧
    Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
    restL m o cl = .ret [] (.ok (.ret w), s') ∧ FrameBack cl.s0 s' ∧ ValRel ι cv.dt v w
  | .ub msg msg' s' =>
    (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), TauTo (tv F cv K) (raiseUB msg)) ∧
    restL m o cl = .ret [] (.error (.ub msg'), s')

/-- The callee's `CallSpec`, from its ending in a return. -/
theorem callee_spec (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) {dt : dtyp} {cc : cconv} {fv : dvalue} {args : List (dtyp × dvalue)} {st1 : FusedS}
    {dfg : definition dtyp (cfg dtyp)} {b0 : block dtyp} {cl : SegL} {v : dvalue} {w : Val}
    {st2 : FusedS} {s2 : St} {fm : Vellvm.Semantics.Implementations.Memory.Frame}
    (hfv : lookup_defn fv F = some (denote_function dfg))
    (hchk : Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ())
    (hcc : cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true)
    (hra : (dc_param_attrs (df_prototype dfg)).1 = [])
    (hpa : (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype dfg)).all Equiv.Fragment.inertFnAttr = true)
    (hlen : (df_args dfg).length = args.length)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (hS : Sem ι F m o (entryV dfg b0 dt args st1) cl (.ret v w st2 s2))
    (hfm : st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm) :
    CallSpec (mcfg_ctx F) (Call dt cc fv args) st1 (.inr v) (retSt st1 st2 fm) := by
  intro T k
  exact (callee_enter F dt cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 k).trans
    ((hS.1 (retK dfg dt args k)).trans
      (Run_retK (VRunner (mcfg_ctx F) T) dfg dt args st1 st2 v fm hra hfa hfm hS.2.1.2 k))

/-- **Soundness of `Ends`.** -/
theorem Ends.sem {P : Vellvm.Utils.IntMaps.IntMap function_denotation → RunP} {ι : PtrMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
    {o : Orc} {cv : SegV} {cl : SegL} {res : Res}
    (hP : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), P F (rK F K)) (h : Ends P ι F m o cv cl res) :
    Sem ι F m o cv cl res := by
  induction h with
  | ret hV hRF hgl hL hFB hval =>
    refine ⟨fun K => ?_, hRF, hgl, ?_, hFB, hval⟩
    · rw [tv_eq]; refine (hV (rK F K) (hP K) _).trans (.of_eq ?_); exact rK_ret F K _ _ _ _ _
    · unfold restL; rw [hL]; rfl
  | ub hV hL =>
    refine ⟨fun K => ?_, ?_⟩
    · rw [tv_eq]; exact hV (rK F K) (hP K) _
    · unfold restL; rw [hL]; rfl
  | @jump cv cl tgt b st' j' s' n res hb hV hL _ ih =>
    have hrest : restL m o cl = restL m o { cl with run := blockL m o cl.f cl.fn j' s', fuel := n } := by
      rw [restL_blockL]; unfold restL; rw [hL]; simp only [T.ret_bind, T.prepend_nil]; rfl
    cases res with
    | ret v w st2 s2 =>
      obtain ⟨hV', hRF, hgl, hL', hFB, hval⟩ := ih
      refine ⟨fun K => ?_, hRF, hgl, hrest ▸ hL', hFB, hval⟩
      rw [tv_eq]
      refine (hV (rK F K) (hP K) _).trans ?_
      rw [rK_jump F K cv tgt b st' hb]
      exact .tau (hV' K)
    | ub msg msg' s2 =>
      obtain ⟨hV', hL'⟩ := ih
      refine ⟨fun K => ?_, hrest ▸ hL'⟩
      rw [tv_eq]
      refine (hV (rK F K) (hP K) _).trans ?_
      rw [rK_jump F K cv tgt b st' hb]
      exact .tau (hV' K)
  | @callRet cv cl dt' cc fv args kV st1 dfg b0 g fng vs tys s1 kL n n' v w st2 s2 fm res
      hV hfv hchk hcc hra hpa hfa hlen hb0 hg hok hnr hL _ hfm _ ihc ih =>
    have hspec : CallSpec (mcfg_ctx F) (Call dt' cc fv args) st1 (.inr v) (retSt st1 st2 fm) :=
      fun {T} k => callee_spec ι F m o hfv hchk hcc hra hpa hfa hlen hb0 ihc hfm k
    have hcall : callL m o g vs tys s1 = .ret [] (.ok (.ret w), s2) := by
      rw [callL_eq m o n hg hok hnr]; exact ihc.2.2.2.1
    have hrest : restL m o cl = restL m o { cl with run := fun X => kL X (.ret w) s2, fuel := n' } := by
      unfold restL; rw [hL]
      unfold callL at hcall
      simp only [hcall, thenL, T.ret_bind, T.prepend_nil]
    have hVc : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T),
        TauTo (tv F cv K) (ITree.Tau (ITree.Tau (tv F { cv with seg := kV (.inr v), st := retSt st1 st2 fm } K))) := by
      intro T K
      rw [tv_eq]
      refine (hV (rK F K) (hP K) _).trans ?_
      rw [rK_call]
      refine TauTo.tau_both ((hspec _).trans (.of_eq ?_))
      exact rK_resume F K cv kV (.inr v) _
    cases res with
    | ret v' w' st' s' =>
      obtain ⟨hV', hRF, hgl, hL', hFB, hval⟩ := ih
      exact ⟨fun K => (hVc K).trans (.tau (.tau (hV' K))), hRF, hgl, hrest ▸ hL', hFB, hval⟩
    | ub msg msg' s' =>
      obtain ⟨hV', hL'⟩ := ih
      exact ⟨fun K => (hVc K).trans (.tau (.tau (hV' K))), hrest ▸ hL'⟩
  | @callUB cv cl dt' cc fv args kV st1 dfg b0 g fng vs tys s1 kL n msg msg' s2
      hV hfv hchk hcc hpa hlen hb0 hg hok hnr hL _ ihc =>
    refine ⟨fun K => ?_, ?_⟩
    · rw [tv_eq]
      refine (hV (rK F K) (hP K) _).trans ?_
      rw [rK_call]
      exact .tau ((callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _).trans (ihc.1 _))
    · have hcall : callL m o g vs tys s1 = .ret [] (.error (.ub msg'), s2) := by
        rw [callL_eq m o n hg hok hnr]; exact ihc.2
      unfold restL; rw [hL]
      unfold callL at hcall
      simp only [hcall, thenL, T.ret_bind, T.prepend_nil]
      rfl


/-- Infinite guarded steps from a predicate closed under one guarded step. -/
theorem DivV_of_closed {E : Type → Type} {X : Type} (P : itree E X → Prop)
    (hP : ∀ t, P t → ∃ u, P u ∧ TauTo t (ITree.Tau u)) {t : itree E X} (ht : P t) : DivV t := by
  let S := {t : itree E X // P t}
  have hn : ∀ p : S, ∃ q : S, TauTo p.1 (ITree.Tau q.1) := fun p =>
    let ⟨u, hu, h⟩ := hP p.1 p.2; ⟨⟨u, hu⟩, h⟩
  let nx := fun p => Classical.choose (hn p)
  let seq : Nat → S := fun i => Nat.rec ⟨t, ht⟩ (fun _ p => nx p) i
  exact ⟨fun i => (seq i).1, .refl _, fun i => Classical.choose_spec (hn (seq i))⟩

theorem DivV.of_TauTo {E : Type → Type} {X : Type} {t u : itree E X} (h : TauTo t u) (hu : DivV u) :
    DivV t :=
  let ⟨Y, h0, hY⟩ := hu; ⟨Y, h.trans h0, hY⟩

/-- A related pair that does not end. -/
def NoEnd (P : Vellvm.Utils.IntMaps.IntMap function_denotation → RunP) (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module) (o : Orc)
    (R : SegV → SegL → Prop) (cv : SegV) (cl : SegL) : Prop :=
  R cv cl ∧ ¬ ∃ res, Ends P ι F m o cv cl res

/-- **A related pair that does not end steps** to another, on both sides. -/
theorem noEnd_step (P : Vellvm.Utils.IntMaps.IntMap function_denotation → RunP) (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (R : SegV → SegL → Prop) (hP : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), P F (rK F K))
    (hR : ∀ cv cl, R cv cl → StepF1G P ι F m o R cv cl)
    {cv : SegV} {cl : SegL} (h : NoEnd P ι F m o R cv cl) :
    (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ cv' cl' K', NoEnd P ι F m o R cv' cl' ∧
      TauTo (tv F cv K) (ITree.Tau (tv F cv' K'))) ∧
    DivStepL m o (fun cl => ∃ cv, NoEnd P ι F m o R cv cl) cl := by
  obtain ⟨hRc, hne⟩ := h
  rcases hR cv cl hRc with
    ⟨v, w, st', s', hV, hRF, hgl, hL, hFB, hval⟩ |
    ⟨msg, msg', s', hV, hL⟩ |
    ⟨tgt, b, st', j', s', hb, hV, hL, n, hRt⟩ |
    ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, kL, hV, hfv, hchk, hcc, hra, hpa, hfa,
      hlen, hb0, hg, hok, hnr, hL, ⟨n0, hent⟩, hres⟩
  · exact absurd ⟨_, Ends.ret hV hRF hgl hL hFB hval⟩ hne
  · exact absurd ⟨_, Ends.ub hV hL⟩ hne
  · have hne' : ¬ ∃ res, Ends P ι F m o (jumpV cv tgt b st')
        { cl with run := blockL m o cl.f cl.fn j' s', fuel := n } res :=
      fun ⟨res, he⟩ => hne ⟨res, Ends.jump hb hV hL he⟩
    refine ⟨fun K => ⟨_, _, K, ⟨hRt, hne'⟩, ?_⟩, .inl ⟨j', s', hL, n, _, hRt, hne'⟩⟩
    rw [tv_eq]
    refine (hV (rK F K) (hP K) _).trans ?_
    rw [rK_jump F K cv tgt b st' hb]
    exact .refl _
  · have hVc : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K', TauTo (tv F cv K)
        (ITree.Tau (tv F (entryV dfg b0 dt' args st1) K')) := by
      intro T K
      have h1 := hV (rK F K) (hP K) (fun x => ITree.bind (ocfgK cv.bmap cv.va cv.cur x) cfgK)
      rw [rK_call, ← tv_eq] at h1
      exact ⟨_, h1.trans (TauTo.tau_both (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _))⟩
    by_cases hE : ∃ res, Ends P ι F m o (entryV dfg b0 dt' args st1) (entryL m o g fng vs s1 n0) res
    · obtain ⟨res, hE⟩ := hE
      cases res with
      | ub msg msg' s2 =>
        exact absurd ⟨_, Ends.callUB hV hfv hchk hcc hpa hlen hb0 hg hok hnr hL hE⟩ hne
      | ret v w st2 s2 =>
        obtain ⟨hV', ⟨⟨fm, hfm⟩, hls⟩, hgl, hLr, hFB, hval⟩ := (hE.sem hP)
        obtain ⟨n', hn', hR'⟩ := hres v w st2 fm s2 hval hfm hls hgl hFB
        have hne' : ¬ ∃ res, Ends P ι F m o { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
            { cl with run := fun X => kL X (.ret w) s2, fuel := n' } res :=
          fun ⟨res, he⟩ => hne ⟨res, Ends.callRet hV hfv hchk hcc hra hpa hfa hlen hb0 hg hok hnr hL hE hfm he⟩
        have hspec : CallSpec (mcfg_ctx F) (Call dt' cc fv args) st1 (.inr v) (retSt st1 st2 fm) :=
          fun {T} k => callee_spec ι F m o hfv hchk hcc hra hpa hfa hlen hb0 (hE.sem hP) hfm k
        have hcall : callL m o g vs tys s1 = .ret [] (.ok (.ret w), s2) := by
          rw [callL_eq m o n0 hg hok hnr]; exact hLr
        refine ⟨fun K => ⟨_, _, K, ⟨hR', hne'⟩, ?_⟩,
          .inr ⟨g, fng, vs, tys, s1, kL, hg, hok, hnr, hL, .inr ⟨w, s2, hcall, n', hn', _, hR', hne'⟩⟩⟩
        rw [tv_eq]
        refine (hV (rK F K) (hP K) _).trans ?_
        rw [rK_call]
        refine TauTo.tau_left (TauTo.tau_both ((hspec _).trans (.of_eq ?_)))
        exact rK_resume F K cv kV (.inr v) _
    · refine ⟨fun K => ?_, .inr ⟨g, fng, vs, tys, s1, kL, hg, hok, hnr, hL, .inl ⟨n0, _, hent, hE⟩⟩⟩
      obtain ⟨K', h⟩ := hVc K
      exact ⟨_, _, K', ⟨hent, hE⟩, h⟩

/-- **A related call agrees** (from `R` closed under `StepF1`). The callee `dfg`/`g`, called from
Vellvm state `st1` and LLVM2Lean state `s1` with related entries, either

* returns related values on both sides, quietly, the frames back (Vellvm: the call's `CallSpec`,
  ending in `retSt`; LLVM2Lean: `Module.call` returns `w`); or
* raises UB on both sides, quietly; or
* diverges on both sides: Vellvm's call diverges silently under every continuation, LLVM2Lean's
  call run is `.div Str.empty`. -/
theorem call_agreeG (P : Vellvm.Utils.IntMaps.IntMap function_denotation → RunP) (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (R : SegV → SegL → Prop) (hP : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), P F (rK F K))
    (hR : ∀ cv cl, R cv cl → StepF1G P ι F m o R cv cl)
    (dt : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue)) (st1 : FusedS)
    (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (g : FnId) (fng : Func) (vs : List Val) (tys : List Ty) (s1 : St)
    (hfv : lookup_defn fv F = some (denote_function dfg))
    (hchk : Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ())
    (hcc : cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true)
    (hra : (dc_param_attrs (df_prototype dfg)).1 = [])
    (hpa : (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype dfg)).all Equiv.Fragment.inertFnAttr = true)
    (hlen : (df_args dfg).length = args.length)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (hg : m.funcs[g]? = some fng) (hok : Equiv.Sim.L.entryOKa m fng vs {} = true) (hnr : NorecOK m g s1)
    (n : Nat) (hent : R (entryV dfg b0 dt args st1) (entryL m o g fng vs s1 n)) :
    (∃ (v : dvalue) (w : Val) (st2 : FusedS) (fm : Vellvm.Semantics.Implementations.Memory.Frame) (s2 : St),
      CallSpec (mcfg_ctx F) (Call dt cc fv args) st1 (.inr v) (retSt st1 st2 fm) ∧
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm ∧
      st2.2.1.2 = st1.2.1.1 :: st1.2.1.2 ∧ st2.2.2 = st1.2.2 ∧
      callL m o g vs tys s1 = .ret [] (.ok (.ret w), s2) ∧ FrameBack s1 s2 ∧ ValRel ι dt v w) ∨
    (∃ (msg : string) (msg' : String) (s2 : St),
      (∀ {T : Type} (k : exc ⊕ dvalue → CFGtop T),
        TauTo (VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call dt cc fv args)) k) st1)
          (raiseUB msg)) ∧
      callL m o g vs tys s1 = .ret [] (.error (.ub msg'), s2)) ∨
    ((∀ {T : Type} (k : exc ⊕ dvalue → CFGtop T),
        DivV (VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call dt cc fv args)) k) st1)) ∧
      callL m o g vs tys s1 = .div Str.empty) := by
  by_cases hE : ∃ res, Ends P ι F m o (entryV dfg b0 dt args st1) (entryL m o g fng vs s1 n) res
  · obtain ⟨res, hE⟩ := hE
    cases res with
    | ret v w st2 s2 =>
      obtain ⟨hV', ⟨⟨fm, hfm⟩, hls⟩, hgl, hLr, hFB, hval⟩ := (hE.sem hP)
      refine .inl ⟨v, w, st2, fm, s2,
        fun {T} k => callee_spec ι F m o hfv hchk hcc hra hpa hfa hlen hb0 (hE.sem hP) hfm k,
        hfm, hls, hgl, ?_, hFB, hval⟩
      rw [callL_eq m o n hg hok hnr]; exact hLr
    | ub msg msg' s2 =>
      obtain ⟨hV', hLr⟩ := (hE.sem hP)
      refine .inr (.inl ⟨msg, msg', s2, fun k => ?_, ?_⟩)
      · exact (callee_enter F dt cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 k).trans (hV' _)
      · rw [callL_eq m o n hg hok hnr]; exact hLr
  · refine .inr (.inr ⟨fun {T} k => ?_, ?_⟩)
    · refine DivV.of_TauTo (callee_enter F dt cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 k) ?_
      refine DivV_of_closed (fun t => ∃ cv cl K, NoEnd P ι F m o R cv cl ∧ t = tv F cv K) ?_
        ⟨_, _, _, ⟨hent, hE⟩, rfl⟩
      rintro t ⟨cv, cl, K, hN, rfl⟩
      obtain ⟨cv', cl', K', hN', h⟩ := (noEnd_step P ι F m o R hP hR hN).1 K
      exact ⟨_, ⟨cv', cl', K', hN', rfl⟩, h⟩
    · refine callL_div m o (fun cl => ∃ cv, NoEnd P ι F m o R cv cl) ?_ hg hok hnr ⟨_, hent, hE⟩
      rintro cl ⟨cv, hN⟩
      exact (noEnd_step P ι F m o R hP hR hN).2

/-! ## Whole programs -/

/-- **The function table of `q`**: every definition of `q` is in `F` at the address its name has in
the global environment `genv`. `interpreter` builds such a table (`map_monad
address_one_function`), and `R` uses it to resolve a call's `fv` (read from `genv` by name) to the
callee's definition, as LLVM2Lean resolves the call by name. No function is at the null address
(`interpreter` allocates each function a fresh block), so a call through null is never internal. -/
def FunTable (q : mcfg dtyp) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (genv : rmap dvalue) : Prop :=
  Vellvm.Utils.IntMaps.lookup (ptr_to_int null) F = none ∧
  ∀ df ∈ q.m_definitions, ∃ fv, RM.find (dc_name (df_prototype df)) genv = some fv ∧
    lookup_defn fv F = some (denote_function df)

/-- Vellvm's entry segment of `@main` (`Run_function_va_enter'`): called from `s0` with the
interpreter's two arguments, which `@main` does not take (`df_args df = []`); the varargs
allocation and store leave memory `σ2` and the varargs pointer `va`. -/
def entryMainV (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (s0 : FusedS) (σ2 : state)
    (va : ptr) : SegV where
  bmap := ocfg_map (blks (df_instrs df))
  va := some va
  dt := DTYPE_Base (DTYPE_I 32)
  fr := init (df_instrs df)
  cur := init (df_instrs df)
  seg := denote_block b0 (init (df_instrs df)) (some va)
  st := callStV s0 σ2 []
  s0 := s0

/-- **The pairing behind `e1_main0_F1G`, at one oracle `o`**: the ret/UB/divergence case split of
@main's entry pair under a lock at `o`, over runners satisfying `P`. `e1_main0_F1G` uses it at every
`o`; `F1fr.e2_main0_F1fr` at `Orc.zero` with `P = Good`. -/
theorem main0_at (P : Vellvm.Utils.IntMaps.IntMap function_denotation → RunP) (hP : ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type} (K : exc ⊕ dvalue → CFGtop T), P F (rK F K)) (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module)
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
    (f : FnId) (fn : Func) (hf : m.funcs[f]? = some fn) (hok : entryOK m fn [] {} = true)
    (hgl : m.globals = #[]) (hk : m.kernels = [])
    (o : Orc)
    (hlock : ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      ∃ R : SegV → SegL → Prop,
        (∃ n, R (entryMainV df b0 s0 σ2 va) (entryL m o f fn [] s1 n)) ∧
        ∀ cv cl, R cv cl → StepF1G P ι F m o R cv cl) :
    ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f (pure []) o)) := by
  letI : Who := Who.main
  obtain ⟨F, fv, a, s0, h1, hfv, hchk, hfs0, hls0, ⟨pa, hp, -⟩, hnull, htab⟩ :=
    Equiv.Sim.VMainF1.interpreter_main_entry_F1 (link_all [p] []) q q.m_definitions df hq hg hd rfl hba
      hni hnd hmain hn
  subst hp
  obtain ⟨σ1, va, hal, σ2, hst, f', hf'⟩ := va_ok (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  obtain ⟨_, s1, hi, hh1, ha1⟩ := Equiv.Sim.L.QT.initModule_of_globals
    (I := fun s : St => s.atexit.handlers = [] ∧ s.active = []) hgl hk
    (fun s _ h => h) (fun s _ h => h) (fun s _ h => h) o { mem := Mem.empty } ⟨rfl, rfl⟩
  have hFT : FunTable q F s0.2.2 :=
    ⟨hnull, fun d hdm => let ⟨fv', h1', h2'⟩ := htab d hdm; ⟨fv', h1', h2'⟩⟩
  obtain ⟨R, ⟨n0, hR0⟩, hRs⟩ := hlock F s0 σ2 va f' s1 hFT hfs0 hls0 hh1 ha1 hf'
  let r0 := bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK
  let K := retK df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) Ret
  have hK := Run_function_va_enter' r0 df CC_Ccc (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 [] (mainArgs pa) σ1 σ2 va
    hcc hpa (by rw [hargs]; rfl) hal hst Ret
  have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0 =
      VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa))) Ret) s0 := by
    rw [bind_ret_r]; rfl
  rw [he, mcfg_ctx_internal _ _ _ _ _ _ hfv, bind_bind, hchk] at h1
  simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l] at h1
  let cvM := entryMainV df b0 s0 σ2 va
  have h0 : TauTo (runV p) (ITree.bind (tv F cvM K) mainK) := by
    have hrv : runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
      congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
    rw [hrv]
    refine (h1.trans hK).trans (.of_eq ?_)
    simp only [r0, bindRunner, VRunner, tv, cvM, entryMainV, cfg_eq,
      ocfg_some_eq _ _ _ _ _ hb0, bind_bind]
    rfl
  have hcall : (Module.call {} m ⟨.fn f, [], [], {}⟩).run o s1 =
      restL m o (entryL m o f fn [] s1 n0) :=
    callL_eq m o n0 hf hok (NorecOK.of_not_mem (by simp [ha1]))
  rw [Glue.runL_nil]
  by_cases hE : ∃ res, Ends P ι F m o cvM (entryL m o f fn [] s1 n0) res
  · obtain ⟨res, hE⟩ := hE
    cases res with
    | ret v w st' s' =>
      obtain ⟨hV, ⟨⟨fm, hfm⟩, hls⟩, -, hL, hFB, hval⟩ := (hE.sem (hP F))
      refine ⟨.fin {} (.ret v), ?_, ?_⟩
      · rw [ObsV_TauTo (h0.trans (TauTo.bind_left (hV K) mainK))]
        refine (ObsV_TauTo (TauTo.bind_left (Run_retK (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) df
          (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 st' v fm hra hfa hfm hls Ret) mainK) _ _).mpr ?_
        show ObsV (ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK) _
        rw [VRun_ret, bind_ret_l]
        simp only [mainK, ITree.pure_eq, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_ret, interp_state_ret, ObsV_Ret,
          and_self]
      · have hh : s'.atexit.handlers = [] := by rw [hFB.2.2.1]; exact hh1
        rw [Equiv.Sim.L.runAt_of_call hi (hcall.trans hL) hh]
        simp only [Equiv.ObsL, List.nil_append, L.events, L.finish, Agree, End.Agree, true_and]
        exact hval
    | ub msg msg' s' =>
      obtain ⟨hV, hL⟩ := (hE.sem (hP F))
      refine ⟨.fin {} .ub, ?_, ?_⟩
      · rw [ObsV_TauTo (h0.trans (TauTo.bind_left (hV K) mainK))]
        have : ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK = raiseUB msg :=
          bind_void _ _
        rw [this]; exact ObsV_raiseUB msg
      · rw [Glue.runAt_of_call_err hi (hcall.trans hL)]
        simp only [Equiv.ObsL, List.nil_append, L.events, L.finish, Agree, End.Agree, and_self]
  · refine ⟨.div fun _ => .ok {}, ?_, ?_⟩
    · have hD : DivV (tv F cvM K) := by
        refine DivV_of_closed (fun t => ∃ cv cl K', NoEnd P ι F m o R cv cl ∧ t = tv F cv K') ?_
          ⟨_, _, K, ⟨hR0, hE⟩, rfl⟩
        rintro t ⟨cv, cl, K1, hN, rfl⟩
        obtain ⟨cv', cl', K', hN', h⟩ := (noEnd_step P ι F m o R (hP F) hRs hN).1 K1
        exact ⟨_, ⟨cv', cl', K', hN', rfl⟩, h⟩
      obtain ⟨Y, hY0, hY⟩ := hD
      refine ObsV_div_of_TauTo _ (fun i => ITree.bind (Y i) mainK) (h0.trans (TauTo.bind_left hY0 mainK)) ?_
      intro i
      have := TauTo.bind_left (hY i) mainK
      rwa [bind_tau] at this
    · have hdiv : (Module.call {} m ⟨.fn f, [], [], {}⟩).run o s1 = .div Str.empty :=
        callL_div m o (fun cl => ∃ cv, NoEnd P ι F m o R cv cl)
          (fun cl ⟨cv, hN⟩ => (noEnd_step P ι F m o R (hP F) hRs hN).2) hf hok
          (NorecOK.of_not_mem (by simp [ha1])) ⟨_, hR0, hE⟩
      rw [Equiv.Sim.L.ObsL_div (Equiv.Sim.L.runAt_of_call_div hi hdiv)]
      exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ => Iff.rfl⟩

/-- **E1 by lockstep through calls, `i32 main()`.** As `Glue.e1_main0`, without "`@main` is the
only definition": the module may define other functions (`@main` is the definition `df` among
them, `hmain`), which `@main` and each other call directly. For every oracle, every function table
`F` of `q` (`FunTable`, at the global environment of Vellvm's entry state `s0`), and the entry
states of both sides (Vellvm: after the varargs allocation, as in `e1_main0`), some `R` closed
under `StepF1` relates `@main`'s entries; then `E1`. `F` is quantified only with the facts that
`interpreter`'s own table satisfies (`FunTable`), so `R` can be built from `Corr` for any
program. The definitions' names are distinct (`hnd`) and none is an intrinsic (`hni`), so the
interpreter's table has every definition at its own name (`interpreter_main_entry_F1`). -/
theorem e1_main0_F1G (P : Vellvm.Utils.IntMaps.IntMap function_denotation → RunP) (hP : ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type} (K : exc ⊕ dvalue → CFGtop T), P F (rK F K)) (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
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
    (hlock : ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      ∃ R : SegV → SegL → Prop,
        (∃ n, R (entryMainV df b0 s0 σ2 va) (entryL m o f fn [] s1 n)) ∧
        ∀ cv cl, R cv cl → StepF1G P ι F m o R cv cl) :
    E1 ι p m file := by
  have key : ∀ o : Orc, ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f (pure []) o)) := fun o =>
    main0_at P hP ι p m q df b0 hq hg hd hmain hn hba hni hnd hcc hra hpa hfa hargs hb0 f fn hf hok hgl hk o
      (hlock o)
  obtain ⟨oV, hV, -⟩ := key Orc.zero
  refine ⟨f, pure [], Glue.startL_main0 hmi hf hty, oV, hV, fun o => ?_⟩
  obtain ⟨oV', hV', hA⟩ := key o
  rwa [ObsV.unique hV hV']

/-- **The pairing behind `e1_main_argc_F1G`, at one oracle `o`** (as `main0_at`). -/
theorem main_argc_at (P : Vellvm.Utils.IntMaps.IntMap function_denotation → RunP) (hP : ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type} (K : exc ⊕ dvalue → CFGtop T), P F (rK F K)) (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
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
    (f : FnId) (fn : Func) (hfile : FileOk file)
    (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) (hlpa : fn.paramAttrs.all (· == {}) = true)
    (hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true)
    (hsp : (fn.attrs.meet {}).speculatable = false)
    (hmem : (fn.attrs.meet {}).mem.argKinds = false)
    (hgl : m.globals = #[]) (hk : m.kernels = [])
    (o : Orc)
    (hlock : ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      ∃ (ι' : PtrMap) (R : SegV → SegL → Prop),
        (∃ n, R (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (entryL m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ cv cl, R cv cl → StepF1G P ι' F m o R cv cl) :
    ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV
      (ObsL (runL m f (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file]) o)) := by
  letI : Who := Who.main
  obtain ⟨F, fv, a, s0, h1, hfv, hchk, hfs0, hls0, ⟨pa, hp, hpv⟩, hnull, htab⟩ :=
    Equiv.Sim.VMainF1.interpreter_main_entry_F1 (link_all [p] []) q q.m_definitions df hq hg hd rfl hba
      hni hnd hmain hn
  subst hp
  obtain ⟨pl, s1, hs1, hh1, ha1, hm1, htg⟩ := Equiv.Sim.L.mainSetupL_argc1 f file hfile hgl hk o
  have hFT : FunTable q F s0.2.2 :=
    ⟨hnull, fun d hdm => let ⟨fv', h1', h2'⟩ := htab d hdm; ⟨fv', h1', h2'⟩⟩
  obtain ⟨ι', R, ⟨n0, hR0⟩, hRs⟩ := hlock F s0 pa pl s1 hFT hfs0 hls0 hh1 ha1 hm1 hpv htg
  let cvM := entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0
  let K := retK df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) Ret
  have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0 =
      VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa))) Ret) s0 := by
    rw [bind_ret_r]; rfl
  rw [he] at h1
  have h0 : TauTo (runV p) (ITree.bind (tv F cvM K) mainK) := by
    have hrv : runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
      congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
    rw [hrv]
    exact h1.trans (TauTo.bind_left (callee_enter F (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa) s0
      df b0 hfv hchk hcc hpa (by simp [mainArgs, hlen]) hb0 Ret) mainK)
  have hcall : (Module.call {} m ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩).run o s1 =
      restL m o (entryL m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n0) :=
    (Equiv.Sim.L.run_call_main_argv hf hty hlpa hnr hsp hmem ha1 (by simp [FrameRoom]) hm1).trans
      (runBM_run_eq m o f fn _ _)
  rw [Glue.runL_argv]
  by_cases hE : ∃ res, Ends P ι' F m o cvM (entryL m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n0) res
  · obtain ⟨res, hE⟩ := hE
    cases res with
    | ret v w st' s' =>
      obtain ⟨hV, ⟨⟨fm, hfm⟩, hls⟩, -, hL, hFB, hval⟩ := (hE.sem (hP F))
      refine ⟨.fin {} (.ret v), ?_, ?_⟩
      · rw [ObsV_TauTo (h0.trans (TauTo.bind_left (hV K) mainK))]
        refine (ObsV_TauTo (TauTo.bind_left (Run_retK (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) df
          (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 st' v fm hra hfa hfm hls Ret) mainK) _ _).mpr ?_
        show ObsV (ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK) _
        rw [VRun_ret, bind_ret_l]
        simp only [mainK, ITree.pure_eq, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_ret, interp_state_ret, ObsV_Ret,
          and_self]
      · have hh : s'.atexit.handlers = [] := by rw [hFB.2.2.1]; exact hh1
        rw [Equiv.Sim.L.runMainL_of_call hs1 (hcall.trans hL) hh]
        simp only [Equiv.ObsL, L.events, L.finish, Agree, End.Agree, true_and]
        exact RetRel_indep ι' ι v w hval
    | ub msg msg' s' =>
      obtain ⟨hV, hL⟩ := (hE.sem (hP F))
      refine ⟨.fin {} .ub, ?_, ?_⟩
      · rw [ObsV_TauTo (h0.trans (TauTo.bind_left (hV K) mainK))]
        have : ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK = raiseUB msg :=
          bind_void _ _
        rw [this]; exact ObsV_raiseUB msg
      · rw [Glue.runMainL_of_call_err hs1 (hcall.trans hL)]
        simp only [Equiv.ObsL, L.events, L.finish, Agree, End.Agree, and_self]
  · refine ⟨.div fun _ => .ok {}, ?_, ?_⟩
    · have hD : DivV (tv F cvM K) := by
        refine DivV_of_closed (fun t => ∃ cv cl K', NoEnd P ι' F m o R cv cl ∧ t = tv F cv K') ?_
          ⟨_, _, K, ⟨hR0, hE⟩, rfl⟩
        rintro t ⟨cv, cl, K1, hN, rfl⟩
        obtain ⟨cv', cl', K', hN', h⟩ := (noEnd_step P ι' F m o R (hP F) hRs hN).1 K1
        exact ⟨_, ⟨cv', cl', K', hN', rfl⟩, h⟩
      obtain ⟨Y, hY0, hY⟩ := hD
      refine ObsV_div_of_TauTo _ (fun i => ITree.bind (Y i) mainK) (h0.trans (TauTo.bind_left hY0 mainK)) ?_
      intro i
      have := TauTo.bind_left (hY i) mainK
      rwa [bind_tau] at this
    · have hdiv : (Module.call {} m ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩).run o s1 =
          .div Str.empty :=
        (Equiv.Sim.L.run_call_main_argv hf hty hlpa hnr hsp hmem ha1 (by simp [FrameRoom]) hm1).trans
          (runBM_div m o (fun cl => ∃ cv, NoEnd P ι' F m o R cv cl)
            (fun cl ⟨cv, hN⟩ => (noEnd_step P ι' F m o R (hP F) hRs hN).2) ⟨_, hR0, hE⟩ rfl rfl rfl)
      rw [Equiv.Sim.L.ObsL_div (Equiv.Sim.L.runMainL_of_call_div hs1 hdiv)]
      exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ => Iff.rfl⟩

/-- **E1 by lockstep through calls, `i32 main(i32, ptr)`.** The argc sibling of `e1_main0_F1` (as
`Glue.e1_main_argc` is of `Glue.e1_main0`): `@main` takes `(argc, argv)` (`hlen`, `hty`), which
both sides pass as `argc = 1` and a pointer to the file name (Vellvm: `mainArgs pv` from
`interpreter`; LLVM2Lean: `[i32 1, ptr pl]` from `mainSetupL_argc1`). Vellvm's entry is then an
ordinary callee entry (`entryV`, the varargs struct empty by `hlen`). LLVM2Lean's entry passes a
pointer, so it goes through `run_call_main_argv` (`hlpa`, `hnr`, `hsp`, `hmem`) rather than
`entryOK`. `R` may use the facts about `pv`/`pl` that both set-ups give. The lock picks its own
pointer map `ι'` after `pv`/`pl` are known (e.g. `Rel.argvMap aid a pl`, relating `argv`), since `ι` is
fixed before the set-ups run; this is sound because `RetRel` does not depend on the map
(`RetRel_indep`), as `Glue.e1_main_argc`'s lock does through `blockLock_indep`. -/
theorem e1_main_argc_F1G (P : Vellvm.Utils.IntMaps.IntMap function_denotation → RunP) (hP : ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type} (K : exc ⊕ dvalue → CFGtop T), P F (rK F K)) (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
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
    (f : FnId) (fn : Func) (hfile : FileOk file)
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) (hlpa : fn.paramAttrs.all (· == {}) = true)
    (hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true)
    (hsp : (fn.attrs.meet {}).speculatable = false)
    (hmem : (fn.attrs.meet {}).mem.argKinds = false)
    (hgl : m.globals = #[]) (hk : m.kernels = [])
    (hlock : ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      ∃ (ι' : PtrMap) (R : SegV → SegL → Prop),
        (∃ n, R (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (entryL m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ cv cl, R cv cl → StepF1G P ι' F m o R cv cl) :
    E1 ι p m file := by
  have key : ∀ o : Orc, ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV
      (ObsL (runL m f (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file]) o)) := fun o =>
    main_argc_at P hP ι p m file q df b0 hq hg hd hmain hn hba hni hnd hcc hra hpa hfa hlen hb0 f fn hfile
      hf hty hlpa hnr hsp hmem hgl hk o (hlock o)
  obtain ⟨oV, hV, -⟩ := key Orc.zero
  refine ⟨f, _, Glue.startL_argv hmi hf hty, oV, hV, fun o => ?_⟩
  obtain ⟨oV', hV', hA⟩ := key o
  rwa [ObsV.unique hV hV']

/-! ## The `ctxEq` instances (the statements used downstream) -/

/-- **A related call agrees** (from `R` closed under `StepF1`). The callee `dfg`/`g`, called from
Vellvm state `st1` and LLVM2Lean state `s1` with related entries, either

* returns related values on both sides, quietly, the frames back (Vellvm: the call's `CallSpec`,
  ending in `retSt`; LLVM2Lean: `Module.call` returns `w`); or
* raises UB on both sides, quietly; or
* diverges on both sides: Vellvm's call diverges silently under every continuation, LLVM2Lean's
  call run is `.div Str.empty`. -/
theorem call_agree (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (R : SegV → SegL → Prop) (hR : ∀ cv cl, R cv cl → StepF1 ι F m o R cv cl)
    (dt : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue)) (st1 : FusedS)
    (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (g : FnId) (fng : Func) (vs : List Val) (tys : List Ty) (s1 : St)
    (hfv : lookup_defn fv F = some (denote_function dfg))
    (hchk : Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ())
    (hcc : cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true)
    (hra : (dc_param_attrs (df_prototype dfg)).1 = [])
    (hpa : (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype dfg)).all Equiv.Fragment.inertFnAttr = true)
    (hlen : (df_args dfg).length = args.length)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (hg : m.funcs[g]? = some fng) (hok : Equiv.Sim.L.entryOKa m fng vs {} = true) (hnr : NorecOK m g s1)
    (n : Nat) (hent : R (entryV dfg b0 dt args st1) (entryL m o g fng vs s1 n)) :
    (∃ (v : dvalue) (w : Val) (st2 : FusedS) (fm : Vellvm.Semantics.Implementations.Memory.Frame) (s2 : St),
      CallSpec (mcfg_ctx F) (Call dt cc fv args) st1 (.inr v) (retSt st1 st2 fm) ∧
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm ∧
      st2.2.1.2 = st1.2.1.1 :: st1.2.1.2 ∧ st2.2.2 = st1.2.2 ∧
      callL m o g vs tys s1 = .ret [] (.ok (.ret w), s2) ∧ FrameBack s1 s2 ∧ ValRel ι dt v w) ∨
    (∃ (msg : string) (msg' : String) (s2 : St),
      (∀ {T : Type} (k : exc ⊕ dvalue → CFGtop T),
        TauTo (VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call dt cc fv args)) k) st1)
          (raiseUB msg)) ∧
      callL m o g vs tys s1 = .ret [] (.error (.ub msg'), s2)) ∨
    ((∀ {T : Type} (k : exc ⊕ dvalue → CFGtop T),
        DivV (VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call dt cc fv args)) k) st1)) ∧
      callL m o g vs tys s1 = .div Str.empty) :=
  call_agreeG (fun F => ctxEq F) ι F m o R (fun _ => rfl) hR dt cc fv args st1 dfg b0 g fng vs tys s1 hfv hchk hcc hra hpa hfa hlen hb0 hg hok hnr n hent

/-- **E1 by lockstep through calls, `i32 main()`.** As `Glue.e1_main0`, without "`@main` is the
only definition": the module may define other functions (`@main` is the definition `df` among
them, `hmain`), which `@main` and each other call directly. For every oracle, every function table
`F` of `q` (`FunTable`, at the global environment of Vellvm's entry state `s0`), and the entry
states of both sides (Vellvm: after the varargs allocation, as in `e1_main0`), some `R` closed
under `StepF1` relates `@main`'s entries; then `E1`. `F` is quantified only with the facts that
`interpreter`'s own table satisfies (`FunTable`), so `R` can be built from `Corr` for any
program. The definitions' names are distinct (`hnd`) and none is an intrinsic (`hni`), so the
interpreter's table has every definition at its own name (`interpreter_main_entry_F1`). -/
theorem e1_main0_F1 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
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
    (hlock : ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      ∃ R : SegV → SegL → Prop,
        (∃ n, R (entryMainV df b0 s0 σ2 va) (entryL m o f fn [] s1 n)) ∧
        ∀ cv cl, R cv cl → StepF1 ι F m o R cv cl) :
    E1 ι p m file :=
  e1_main0_F1G (fun F => ctxEq F) (fun _ _ _ => rfl) ι p m file q df b0 hq hg hd hmain hn hba hni hnd hcc hra hpa hfa hargs hb0 f fn hmi hf hty hok hgl hk hlock

/-- **E1 by lockstep through calls, `i32 main(i32, ptr)`.** The argc sibling of `e1_main0_F1` (as
`Glue.e1_main_argc` is of `Glue.e1_main0`): `@main` takes `(argc, argv)` (`hlen`, `hty`), which
both sides pass as `argc = 1` and a pointer to the file name (Vellvm: `mainArgs pv` from
`interpreter`; LLVM2Lean: `[i32 1, ptr pl]` from `mainSetupL_argc1`). Vellvm's entry is then an
ordinary callee entry (`entryV`, the varargs struct empty by `hlen`). LLVM2Lean's entry passes a
pointer, so it goes through `run_call_main_argv` (`hlpa`, `hnr`, `hsp`, `hmem`) rather than
`entryOK`. `R` may use the facts about `pv`/`pl` that both set-ups give. The lock picks its own
pointer map `ι'` after `pv`/`pl` are known (e.g. `Rel.argvMap aid a pl`, relating `argv`), since `ι` is
fixed before the set-ups run; this is sound because `RetRel` does not depend on the map
(`RetRel_indep`), as `Glue.e1_main_argc`'s lock does through `blockLock_indep`. -/
theorem e1_main_argc_F1 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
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
    (f : FnId) (fn : Func) (hfile : FileOk file)
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) (hlpa : fn.paramAttrs.all (· == {}) = true)
    (hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true)
    (hsp : (fn.attrs.meet {}).speculatable = false)
    (hmem : (fn.attrs.meet {}).mem.argKinds = false)
    (hgl : m.globals = #[]) (hk : m.kernels = [])
    (hlock : ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      ∃ (ι' : PtrMap) (R : SegV → SegL → Prop),
        (∃ n, R (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (entryL m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ cv cl, R cv cl → StepF1 ι' F m o R cv cl) :
    E1 ι p m file :=
  e1_main_argc_F1G (fun F => ctxEq F) (fun _ _ _ => rfl) ι p m file q df b0 hq hg hd hmain hn hba hni hnd hcc hra hpa hfa hlen hb0 f fn hfile hmi hf hty hlpa hnr hsp hmem hgl hk hlock

end Equiv.Whole.GlueF1
