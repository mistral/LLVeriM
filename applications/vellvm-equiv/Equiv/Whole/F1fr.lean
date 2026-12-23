import Equiv.Whole.GlueF1
import Equiv.Whole.EntryF1
import Equiv.Whole.F0fr

/-!
# `equiv_F1fr` (F1 with `freeze`, E2 at `Orc.zero`)

**Status: proved: `entry_of_F1fr`, `call_agree_fr`, `main_b0`, `e2_main0_F1fr`, `e2_main_argc_F1fr` (3 standard axioms). The locks and `equiv_F1fr'` are in `RelF1fr.lean` (same namespace), proved with no `sorry`; `hni` is `Equiv.Whole.hni_of_f1frD` (D-0046 clause).**

```
equiv_F1fr' : InF1fr p → CorrP p m → FileOk file → E2 ι p m file
```

The route is `equiv_F1`'s (`GlueF1`, `EntryF1`) with `equiv_F0fr`'s two changes (`F0fr.lean`):

* **Vellvm steps over runners with the draw law.** `GlueF1.StepF1` quantifies each Vellvm step
  over every runner whose call handler is `mcfg_ctx F`. A block with a `freeze` of poison makes a
  `Draw` event, which such a runner need not answer as Vellvm does. `StepF1Fr` is `StepF1` with the
  Vellvm steps over runners that are `Good`: call handler `mcfg_ctx F` **and** `DrawLaw`
  (`InstrFr.DrawLaw`: `Draw dt` answered with `default_dvalue_of_dtyp dt`, Vellvm's
  `handle_draw`). The runners the glue uses (`GlueF1.rK F K`, a callee body under `run_exc` then
  `K`) are `Good` (`good_rK`, from `VFreeze.excRun_draw`). Nothing else in `StepF1` changes.
* **One oracle.** LLVM2Lean's `freeze` consumes an oracle choice; `Orc.zero` answers 0, as Vellvm's
  `handle_draw` (`Ops.Freeze.freeze_agree_zero`). So the closure under `StepF1Fr` is required at
  `Orc.zero` only, and the conclusion is `E2` (E1 fails in F1fr, as in F0fr: `ExamplesRun.not_E1_frz`
  is in F0fr ⊆ F1fr).

## Parts

* (a) **glue**: `call_agree_fr`, `e2_main0_F1fr` and `e2_main_argc_F1fr` are instances of
  `GlueF1`'s `call_agreeG`, `main0_at` and `main_argc_at` (the ret/UB/divergence pairing over a
  runner property `P`) at `P = goodP` and `o = Orc.zero`: `StepF1Fr` is `GlueF1.StepF1G goodP`
  definitionally (`StepF1Fr_iff`), and `rK F K` is `Good` (`good_rK`). `GlueF1.e1_main0_F1` /
  `e1_main_argc_F1` are the same lemmas at `P = ctxEq`, every `o`. **Proved.**
* (b) **lock**: `LockF1fr0` / `LockF1frArgc` are the `hlock` premises of (a): a relation `R` closed
  under `StepF1Fr` at `Orc.zero` that relates `@main`'s entries. They are
  `R_F1`, closed under `StepF1Fr` by `RelF1fr.blockLockF1fr_of_sim`
  (`CodeCallFr`: the code prefix with `freeze` at `Orc.zero`). `lock_main0_F1fr` and
  `lock_main_argc_F1fr` are in `RelF1fr.lean`. **Proved.**
* (c) **entry**: `entry_of_F1fr` is `EntryF1.entry_of_F1` for `InF1fr`/`InF1frD`
  (`sigF1L_of_protoRel_fr`, `bodyF1frL_of_corr`, `lower_F1fr`): `freeze`'s block addresses are its
  operand's (`F0fr.exp_ba_op_fr`). **Proved.**
* `equiv_F1fr'` (in `RelF1fr.lean`) assembles (a)-(c); its statement is `Equiv.Whole.equiv_F1fr`'s (`F0.lean`).

Rule 6: `F1frExamples.lean` (instance on `freezepoison.ll`, in F0fr ⊆ F1fr; mutation `not_E1_frz`)
and `F1frCallFrz.lean` (instance on `callfrz.ll`, in F1fr but neither in F1 nor in F0fr: its
`freeze` is in a callee; mutation `not_E1_cf`: LLVM2Lean returns `0` at `Orc.zero` and `1` at
`orc1`, so `E1` fails).
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Whole.GlueF1
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel)
open Equiv.Corr

namespace Equiv.Whole.F1fr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## (a) The step under runners with the draw law -/

/-- A runner of the program `F`'s trees that answers calls with `mcfg_ctx F` and `freeze`'s draws
as Vellvm's handler does. -/
def Good (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T O : Type} (r : Runner T O) : Prop :=
  @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) ∧ Equiv.Sim.InstrFr.DrawLaw r

/-- The glue's runner (a function body under `run_exc`, then `K`) is `Good`. -/
theorem good_rK (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type}
    (K : exc ⊕ dvalue → CFGtop T) : Good F (rK F K) := by
  refine ⟨rfl, ?_⟩
  intro dt k s v h
  exact Equiv.Sim.VFreeze.excRun_draw F K dt k s v h

/-- **One step of a related pair of segments, F1fr**: `GlueF1.StepF1` with every Vellvm step over
`Good` runners only (see the module docstring). -/
def StepF1Fr (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module) (o : Orc)
    (R : SegV → SegL → Prop) (cv : SegV) (cl : SegL) : Prop :=
  -- 1. return
  (∃ (v : dvalue) (w : Val) (st' : FusedS) (s' : St),
    (∀ {T O : Type} (r : Runner T O), Good F r → ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) ∧
    Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
    (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) ∧
    FrameBack cl.s0 s' ∧ ValRel ι cv.dt v w) ∨
  -- 2. UB
  (∃ (msg : string) (msg' : String) (s' : St),
    (∀ {T O : Type} (r : Runner T O), Good F r → ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
    (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
  -- 3. jump
  (∃ (tgt : block_id) (b : block dtyp) (st' : FusedS) (j' : Label × Env) (s' : St),
    RM.find tgt cv.bmap = some b ∧
    (∀ {T O : Type} (r : Runner T O), Good F r → ∀ k : block_id ⊕ dvalue → CFGtop T,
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
    (∀ {T O : Type} (r : Runner T O), Good F r → ∀ k : block_id ⊕ dvalue → CFGtop T,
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

/-- `Good` as a runner property of `GlueF1` (`RunP`). -/
abbrev goodP (F : Vellvm.Utils.IntMaps.IntMap function_denotation) : RunP := @Good F

/-- **`StepF1Fr` is `GlueF1.StepF1G` at `goodP`** (definitionally). So the finite and infinite
behaviours of a related pair under `StepF1Fr` are `GlueF1`'s `Ends`/`NoEnd` at `goodP`, and the
pairing proofs below are `GlueF1`'s, instantiated. -/
theorem StepF1Fr_iff (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (R : SegV → SegL → Prop) (cv : SegV) (cl : SegL) :
    StepF1Fr ι F m o R cv cl ↔ StepF1G goodP ι F m o R cv cl := Iff.rfl

/-- **`call_agree` for F1fr**: `GlueF1.call_agree` with `R` closed under `StepF1Fr`. The
conclusion is unchanged (it is about `VRun (mcfg_ctx F)`, which is `Good` under `run_exc`). -/
theorem call_agree_fr (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (R : SegV → SegL → Prop) (hR : ∀ cv cl, R cv cl → StepF1Fr ι F m o R cv cl)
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
  call_agreeG goodP ι F m o R (good_rK F) hR dt cc fv args st1 dfg b0 g fng vs tys s1 hfv hchk hcc
    hra hpa hfa hlen hb0 hg hok hnr n hent

/-- **E2 by lockstep through calls, `i32 main()`, F1fr**: `GlueF1.e1_main0_F1` with `R` closed
under `StepF1Fr` at `Orc.zero`; then `E2`. -/
theorem e2_main0_F1fr (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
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
    (hlock : ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      ∃ R : SegV → SegL → Prop,
        (∃ n, R (entryMainV df b0 s0 σ2 va) (entryL m Orc.zero f fn [] s1 n)) ∧
        ∀ cv cl, R cv cl → StepF1Fr ι F m Orc.zero R cv cl) :
    E2 ι p m file := by
  obtain ⟨oV, hV, hA⟩ := main0_at goodP (fun F _ K => good_rK F K) ι p m q df b0 hq hg hd hmain hn hba
    hni hnd hcc hra hpa hfa hargs hb0 f fn hf hok hgl hk Orc.zero hlock
  exact ⟨f, pure [], Glue.startL_main0 hmi hf hty, oV, hV, hA⟩

/-- **E2 by lockstep through calls, `i32 main(i32, ptr)`, F1fr**: as `e2_main0_F1fr`, with
`@main`'s two arguments (`argc = 1`, `argv`: Vellvm's `mainArgs pv`, LLVM2Lean's `pl`) and its entry
segment `entryV` from the interpreter's state `s0` (`Run_function_enter`), as in
`F0fr.e2_main_argc_fr`. -/
theorem e2_main_argc_F1fr (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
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
    (hlock : ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (pv : ptr) (pl : Ptr)
      (s1 : St),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      ∃ (ι' : PtrMap) (R : SegV → SegL → Prop),
        (∃ n, R (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (Equiv.Sim.VInstr.mainArgs pv) s0)
          (entryL m Orc.zero f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ cv cl, R cv cl → StepF1Fr ι' F m Orc.zero R cv cl) :
    E2 ι p m file := by
  obtain ⟨oV, hV, hA⟩ := main_argc_at goodP (fun F _ K => good_rK F K) ι p m file q df b0 hq hg hd hmain
    hn hba hni hnd hcc hra hpa hfa hlen hb0 f fn hfile hf hty hlpa hnr hsp hmem hgl hk Orc.zero hlock
  exact ⟨f, _, Glue.startL_argv hmi hf hty, oV, hV, hA⟩

/-! ## (b) The block locks -/

/-- The `hlock` premise of `e2_main0_F1fr`. -/
def LockF1fr0 (ι : PtrMap) (q : mcfg dtyp) (m : Module) (df : definition dtyp (cfg dtyp))
    (b0 : block dtyp) (f : FnId) (fn : Func) : Prop :=
  ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St),
    FunTable q F s0.2.2 →
    (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
    s1.atexit.handlers = [] → s1.active = [] →
    σ2.state_memory_stack.Memory_stack_frame_stack =
      .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
    ∃ R : SegV → SegL → Prop,
      (∃ n, R (entryMainV df b0 s0 σ2 va) (entryL m Orc.zero f fn [] s1 n)) ∧
      ∀ cv cl, R cv cl → StepF1Fr ι F m Orc.zero R cv cl

/-- The `hlock` premise of `e2_main_argc_F1fr`. -/
def LockF1frArgc (ι : PtrMap) (q : mcfg dtyp) (m : Module) (df : definition dtyp (cfg dtyp))
    (b0 : block dtyp) (f : FnId) (fn : Func) : Prop :=
  ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (pv : ptr) (pl : Ptr)
      (s1 : St),
    FunTable q F s0.2.2 →
    (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
    s1.atexit.handlers = [] → s1.active = [] → (s1.mem.meta? pl.blk).isSome = true →
    (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
    ∃ (ι' : PtrMap) (R : SegV → SegL → Prop),
      (∃ n, R (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (Equiv.Sim.VInstr.mainArgs pv) s0)
        (entryL m Orc.zero f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
      ∀ cv cl, R cv cl → StepF1Fr ι' F m Orc.zero R cv cl

/-! ## (c) The entry -/

section EntryFr
open Equiv.Whole.Entry (exp_ba_atom)
open Equiv.Whole.EntryF1 (attrs_inert)

theorem block_ba_calls_fr {b : block dtyp} {defs : List function_id}
    (h : blockOkD true (some defs) b = true) : block_block_addresses b = [] := by
  rcases b with ⟨_, _, _, ⟨⟨id, t⟩, md⟩, _⟩
  simp only [blockOkD, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hph, hcode⟩, hterm⟩ := h
  unfold block_block_addresses
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨x, ⟨fm, t, args⟩⟩, md⟩ hm
    have := (hph _ hm)
    simp only [phiOkD, Bool.and_eq_true, List.all_eq_true] at this
    intro a ha; exact exp_ba_atom (this.1.2 a ha)
  · rintro ⟨⟨id, i⟩, md⟩ hm
    have := (hcode _ hm).1
    cases i with
    | INSTR_Call fn args anns obs =>
      rcases fn with ⟨ft, fe⟩
      cases fe <;> try (simp [instrOkD, callOkD] at this; done)
      rename_i x
      cases x <;> try (simp [instrOkD, callOkD] at this; done)
      simp only [instrOkD, callOkD, Bool.and_eq_true, List.all_eq_true] at this
      simp only [instr_block_addresses, texps_block_addresses, List.flatMap_cons,
        exp_block_addresses, List.nil_append, List.flatMap_map, List.flatMap_eq_nil_iff]
      rintro ⟨⟨t', a⟩, at'⟩ ha
      have := this.1.1.2 _ ha
      simp only [intAtomD, Bool.and_eq_true] at this
      exact exp_ba_atom this.1.2
    | _ => cases id <;> simp_all [instrOkD, instr_block_addresses]
           all_goals exact F0fr.exp_ba_op_fr this
  · cases t <;> simp_all [termOkD, term_block_addresses, texps_block_addresses, intAtomD, exp_ba_atom]

/-- No block address in a program of F1. -/
theorem mcfg_ba_F1fr {q : VProg} (h : InF1frD q) : mcfg_block_addresses q = [] := by
  unfold InF1frD f1frD? at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hg, -⟩, -⟩, -⟩, hdefs⟩, -⟩ := h
  unfold mcfg_block_addresses
  rw [hg]
  simp only [List.flatMap_nil, List.nil_append, List.flatMap_eq_nil_iff]
  intro d hdm b hb
  have := hdefs d hdm
  simp only [defOkD, Bool.and_eq_true, List.all_eq_true] at this
  exact block_ba_calls_fr (this.2 b hb)

/-- **Every definition** of a `CorrP` pair in F1: the `k`-th function of `m` and the `k`-th
definition of `lower p` are related by `FuncRel` (witness `ws[k]`), the function is checked, and the
definition is in F1 (`defOkD` with direct calls of `defNamesD (lower p)`). -/
theorem funcs_of_F1fr (p : Equiv.Fragment.Prog) (m : Module) (ws : List FnWit)
    (hcw : CorrWith ws (lower p) m) (hd : InF1frD (lower p))
    {k : Nat} {fn : Func} (hf : m.funcs[k]? = some fn) :
    ∃ d w, (lower p).m_definitions[k]? = some d ∧ ws[k]? = some w ∧ FuncRel m w d fn ∧
      Func.wf m fn = .ok () ∧ defOkD true (some (defNamesD (lower p))) d = true ∧
      d.df_instrs.blks.all (blockOkD true (some (defNamesD (lower p)))) = true := by
  obtain ⟨d, w, hdk, hwk, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hcw hf
  refine ⟨d, w, hdk, hwk, hR, hW, ?_, ?_⟩
  all_goals
    unfold InF1frD f1frD? at hd
    simp only [Bool.and_eq_true, List.all_eq_true] at hd
    have hok := hd.1.2 d (List.mem_of_getElem? hdk)
  · exact hok
  · simp only [defOkD, Bool.and_eq_true] at hok
    exact hok.2

/-- **The entry of `equiv_F1`**: the syntactic hypotheses of the F1 glue, as `Entry.entry_of_F0`
gives them for F0, with `@main`'s definition `df` one of several (`df ∈ m_definitions`, at
LLVM2Lean's index `f`), `m` without declarations (`call_sim`'s `hnd`), and the definitions'
names distinct. -/
theorem entry_of_F1fr (p : Equiv.Fragment.Prog) (m : Module)
    (hp : Equiv.Fragment.InF1fr p) (hc : CorrP p m) (hd : InF1frD (lower p)) :
    ∃ (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func),
      (lower p).m_globals = [] ∧ (lower p).m_declarations = [] ∧
      (lower p).m_definitions[f]? = some df ∧ df ∈ (lower p).m_definitions ∧
      (defNamesD (lower p)).Nodup ∧
      dc_name (df_prototype df) = Name (string.ofString "main") ∧
      mcfg_block_addresses (lower p) = [] ∧
      cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true ∧
      (dc_param_attrs (df_prototype df)).1 = [] ∧
      (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true ∧
      (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true ∧
      mainIdx m = some f ∧ m.funcs[f]? = some fn ∧ m.globals = #[] ∧ m.kernels = [] ∧
      m.decls.size = 0 ∧
      ((df_args df = [] ∧ fn.ty = ⟨[], .int 32, false⟩ ∧ entryOK m fn [] {} = true) ∨
       ((df_args df).length = 2 ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ ∧
        fn.paramAttrs.all (· == {}) = true ∧
        m.funcs.toList.all (fun g => !g.attrs.norecurse) = true ∧
        (fn.attrs.meet {}).speculatable = false ∧
        (fn.attrs.meet {}).mem.argKinds = false)) := by
  have hsig := sigF1L_of_protoRel_fr hp hc.2
  obtain ⟨ws, hcw⟩ := hc.1
  have hk := hcw.kernels
  have hba := mcfg_ba_F1fr hd
  have hbody := bodyF1frL_of_corr ⟨ws, hcw⟩ hd
  have hnd : m.decls.size = 0 := by
    unfold bodyF1frL bodyL? at hbody
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody
    exact hbody.1.1.1.1.1.2
  have hnoattr := attrs_inert hcw (f1frD?_inert hd)
  have hd' := hd
  unfold InF1frD f1frD? at hd'
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hd'
  obtain ⟨⟨⟨⟨⟨hg, hdc⟩, -⟩, hnodup⟩, -⟩, -⟩ := hd'
  have hnodup : (defNamesD (lower p)).Nodup := by simpa using hnodup
  have hgl : m.globals.size = 0 := by
    have h := hcw.globals
    rw [hg] at h
    cases hg' : m.globals.toList with
    | nil => simpa using hg'
    | cons => rw [hg'] at h; cases h
  -- `@main` on LLVM2Lean's side
  unfold sigF1L sigL? at hsig
  simp only [Bool.and_eq_true] at hsig
  obtain ⟨hany, hall⟩ := hsig
  obtain ⟨f, hmi⟩ : ∃ f, mainIdx m = some f := by
    unfold mainIdx
    cases h : m.funcs.findIdx? (·.name == "main") with
    | none =>
      rw [Array.any_eq_true'] at hany
      obtain ⟨g, hg, hgm⟩ := hany
      exact absurd hgm (by simpa using Array.findIdx?_eq_none_iff.1 h g hg)
    | some f => exact ⟨f, rfl⟩
  obtain ⟨fn, hf, hfnm⟩ : ∃ fn, m.funcs[f]? = some fn ∧ fn.name = "main" := by
    have := Array.of_findIdx?_eq_some (p := fun g : Func => g.name == "main") hmi
    revert this
    cases h : m.funcs[f]? with
    | none => simp
    | some fn => intro h'; exact ⟨fn, rfl, by simpa using h'⟩
  obtain ⟨df, w, hdf, -, hfr, -, hdok, -⟩ := funcs_of_F1fr p m ws hcw hd hf
  have hnm' : df.df_prototype.dc_name = Name (string.ofString "main") := by
    rw [hfr.name, hfnm]
  simp only [defOkD, Bool.and_eq_true, List.isEmpty_iff] at hdok
  have hpa1 : df.df_prototype.dc_param_attrs.1 = [] := hdok.1.1.1.1
  have hpa2 : df.df_prototype.dc_param_attrs.2.all List.isEmpty = true := hdok.1.1.1.2
  have hlen := hfr.len
  have hlpa := hfr.paramAttrs_empty hpa2
  have hat : df.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true := hdok.1.1.2
  obtain ⟨_, _, _, _, _, hfat⟩ := (inertAttrsL_iff _).1 (hfr.attrs_inert hat)
  have hcc := hfr.cconv
  have hsigfn : mainSigL fn.ty = true := by
    rw [Array.all_eq_true'] at hall
    have := hall fn (Array.mem_of_getElem? hf)
    simpa [hfnm] using this
  have hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true := by
    simp only [List.all_eq_true, Array.mem_toList_iff]
    intro g hg; simp [Equiv.Corr.inertAttrsL.norecurse (hnoattr g hg)]
  refine ⟨df, f, fn, hg, hdc, hdf, List.mem_of_getElem? hdf, hnodup, hnm', hba, ?_, hpa1, hpa2,
    ?_, hmi, hf, Array.eq_empty_of_size_eq_zero hgl, hk, hnd, ?_⟩
  · rw [hcc]; rfl
  · exact hat
  · unfold mainSigL at hsigfn
    simp only [decide_eq_true_eq] at hsigfn
    rcases hsigfn with hty | hty
    · left
      rw [hty] at hlen
      refine ⟨List.eq_nil_of_length_eq_zero hlen, hty, ?_⟩
      simp only [entryOK, hnr, hfat, hty, FnAttrs.unchecked, FnAttrs.meet]
      simp
    · right
      rw [hty] at hlen
      refine ⟨hlen, hty, ?_, hnr, ?_, ?_⟩
      · simpa using hlpa
      · simp [hfat, FnAttrs.meet]
      · simp [hfat, FnAttrs.meet, MemEffects.meet]

end EntryFr

/-- Vellvm's block map (`ocfg_map`, a `foldr` of `RM.add`: the first block with an id wins) finds
the block `findBlock` finds. (A copy of `CallGlue.findBlock_ocfg_map`.) -/
theorem findBlock_ocfg_map' (bid : block_id) (bs : List (block dtyp)) :
    RM.find bid (ocfg_map bs) = findBlock bid bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have h := Equiv.Sim.RMLaw.find_insert bid (blk_id b) b (ocfg_map bs)
    show Std.TreeMap.get? (Std.TreeMap.insert (ocfg_map bs) (blk_id b) b) bid = _
    rw [h]
    unfold findBlock at ih ⊢
    rw [List.find?_cons]
    by_cases hb : blk_id b = bid
    · simp [hb]
    · simp only [hb, ite_false, decide_false]
      exact ih

/-- `@main`'s entry block exists in Vellvm's block map (`Func.wf`: block 0 exists; `FuncRel`:
its Vellvm block is the graph's `init`, `RelInit.entry_block`). -/
theorem main_b0 (p : Equiv.Fragment.Prog) (m : Module) (hc : CorrP p m)
    (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func)
    (hdf : (lower p).m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn) :
    ∃ b0, RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0 := by
  obtain ⟨ws, hcw⟩ := hc.1
  obtain ⟨d, w, hdk, -, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hcw hf
  rw [hdf] at hdk
  cases hdk
  obtain ⟨-, vb, -, -, hid, hmem, -⟩ := Equiv.Whole.RelInit.entry_block hR hW
  rw [findBlock_ocfg_map']
  unfold findBlock
  cases hfind : (blks (df_instrs df)).find? (fun b => decide (b.blk_id = init (df_instrs df))) with
  | some b => exact ⟨b, rfl⟩
  | none =>
    have := List.find?_eq_none.mp hfind vb hmem
    simp only [decide_eq_true_eq] at this
    exact absurd hid this

end Equiv.Whole.F1fr
