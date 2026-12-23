import Equiv.Whole.RelF4Lock
import Equiv.Whole.LibOkExact
import Equiv.Whole.LibOkExactExamples
import Equiv.Whole.LibOkExactF4

/-!
# `equiv_F4` at `LibOk'`: the pinned cursor

`equiv_F4`'s proof uses `LibOk`'s pointwise `∀ n, o.int n ≠ 1` / `∀ n, o.env n = 0` at the
library calls of a segment, read at LLVM2Lean's state `s` of `RelF4.MidBlockF4`'s cursor.
`LibOk'` (`Whole/LibOkExact.lean`) constrains only the configurations `ReachL` reaches, so the
relation must say that the cursor is one of them. Here:

* `CurL`: the **pinned cursor**: LLVM2Lean's machine reaches (`ReachL m f args o`, at the start
  `(f, args)` of `startL`) a function frame of `cl.f` at block `lb`, environment `ρ`, the rest of
  the block `isr` (`b.insts.drop fr.pc = isr`), in state `s`. The frame's other fields (`k`,
  `tail`, `site`, …) and the stack are free.
* `AtBlockF4At` / `MidBlockF4At`: `RelF4.AtBlockF4` / `RelF4.MidBlockF4` with the witnesses the
  cursor names (`lb b ρ s`, and `isp isr` mid-block) as parameters; `atBlockF4_iff`,
  `midBlockF4_iff` give back the originals.
* `PinF4`: the invariant beside `R_F4`: the `At`/`Mid` fact at pinned
  witnesses, together with `CurL` at the same witnesses (at a block entry `isr = b.insts`).
-/

namespace Equiv.Whole.LibOkExactF4Stmt

open Equiv.Whole.RelF4
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L)
open Equiv.Ops (MemInv PtrFragCanon MemF3)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (StepF4 GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## (a) The pinned cursor -/

/-- **The pinned cursor** of a segment `cl`: LLVM2Lean's run from `(f, args)` at `o` reaches a
function frame of `cl.f` at block `lb` (`cl.fn.blocks[lb]? = some b`), with environment `ρ`, whose
rest of the block is `isr`, in state `s`. `f args` are fixed once from `startL` (not per cursor).
The same shape as `LibOkExactReach.CursorL` at `g := cl.f`, `fn := cl.fn`. -/
def CurL (m : Module) (f : FnId) (args : M (List Val)) (o : Orc) (cl : SegL) (lb : Label)
    (b : Block) (ρ : Env) (isr : List Inst) (s : St) : Prop :=
  cl.fn.blocks[lb]? = some b ∧
    ∃ (fr : FnFrame) (stk : List CallFrame), fr.fn = cl.f ∧ fr.blk = lb ∧ fr.env = ρ ∧
      b.insts.drop fr.pc = isr ∧ ReachL m f args o (.exec (.fn fr) stk, s)

/-! ## (b) The block facts at pinned witnesses

`AtBlockF4At`, `MidBlockF4At` and their `_iff`s are defined in `RelF4` (beside `AtBlockF4`/`MidBlockF4`, so
that `RelF4`'s entry lemmas can be stated at pinned witnesses) and exported
here under their `LibOkExactF4Stmt.` names. -/

export Equiv.Whole.RelF4 (AtBlockF4At atBlockF4_iff MidBlockF4At midBlockF4_iff)

/-! ## (c) The invariant beside `R_F4` -/

/-- **The pinned invariant** (conjoined with `R_F4`): for the segment's function witnesses
`w d` (`HeadF1`), the segment is at a block entry or in a block at pinned witnesses, and LLVM2Lean's
machine reaches the cursor those witnesses name (`CurL`; at a block entry the rest is the whole
block, `isr = b.insts`). `R_F4`'s own `AtBlockF4Os ∨ MidBlockF4Os` is unchanged; `PinF4` repeats it at
the witnesses the per-call facts are read at, so that `LibOk'` applies to them, with LLVM2Lean's OS
state unstarted at the pinned block state (`s.os.started = false`, as in `RelF4.AtBlockF4Os`/
`MidBlockF4Os`; the pinned library and return leaves read it
at the pinned state, which `R_F4`'s own existential witnesses do not name). -/
def PinF4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (f : FnId) (args : M (List Val)) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) : Prop :=
  ∃ (d : VDef) (w : FnWit), HeadF1 q ws m F genv w d cv cl ∧
    ((∃ lb b ρ s,
        AtBlockF4At q μ m o genv w d (Equiv.Corr.deadF4 q d) cv cl
          (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b ρ s ∧
        CurL m f args o cl lb b ρ b.insts s ∧ s.os.started = false) ∨
     (∃ lb b isp isr ρ s,
        MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
          (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s ∧
        CurL m f args o cl lb b ρ isr s ∧ s.os.started = false))

/-! ## (d1) The per-call premise at a pinned cursor -/

/-- **The tail kinds the per-call premise covers**: every kind but `musttail`, which F4 never
admits (`callL4`; intrinsics are `notail`). F4 admits `tail` on defined and external callees in a
function without `alloca` (`callOkD4`'s `ANN_tail`, `callL4`'s `c.tail = .tail ∧ ha = false`), so
`tail call @puts`/`@putchar` is covered (in the lemmas, with no scope premise). The one shared
definition for the call-side lemmas. -/
def TailOk (tk : TailKind) : Prop := tk ≠ .musttail

/-- `fnStep`'s tail gate (`Sem/Step.lean`, `fnStep`'s `.call` arm): the caller's frame is hidden
around the call when `tailB tk`. -/
def tailB (tk : TailKind) : Bool := tk == .tail || tk == .musttail

/-- What `fnStep` runs between `beginCall` and the callee's frame at a call of tail kind `tl`:
`hideFrame fn ρ true` at a `tail`/`musttail` call, nothing otherwise. -/
def hideIf (fn : Func) (ρ : Env) (tl : Bool) : M Unit :=
  haveI : Who := Who.main
  if tl then hideFrame fn ρ true else pure ()

/-- **The library call at a pinned cursor takes no D-0047 failure**: when the rest of the block
`isr` of the caller `fn` starts with a plain call of tail kind `tk ≠ musttail` (`TailOk`) of a
declaration `dc` (the shape `LibCallL4.beginCall_decl` takes), whose arguments evaluate plainly at
`ρ`, `s` to `vs`, the first step of the environment frame the call pushes is `LibStepOk` for some
stack, at the state `s'` the call's hide leaves (`hideIf fn ρ (tailB tk)` run from `s`; `s' = s`
when not `tail`, and when the caller's frame is empty, `St.hideMem_of_empty`). `beginCall_decl`
leaves the state at `s`, and `retAttrs`/`CallFrame.init` do not touch it, so `s'` is the state the
frame `CallFrame.init` builds (`attrs := dc.attrs.meet c.site`, `c.site = {}`) is reached in.
`LibStepOk`'s `LibChoiceOk` carries its own tick guards, so nothing is asked of a call that never
reads the answer (`putchar(poison)`, a `puts` whose string read is UB). `malloc`:
`MallocTickAt.libStepOk_malloc` turns it into `o.int (tick s .int) ≠ 1`;
`puts`/`putchar`: into `RelF4EnvAt`'s env facts when the read happens.
Rule 6 (`LibOkExactF4StmtExamples`, kernel-evaluated on `main: call i32 @putchar(i32 65)`): at the
oracle `o2` (env answers `2`), which is `LibOk'` but not `LibOk`, `LibCallOkAt` holds at `main`'s
reached entry cursor (`libCallOkAt_o2`, from `LibOk'`); at `oA` (env answers `3`, `abort`), the same
cursor is reached and `LibCallOkAt` is false (`not_libCallOkAt_oA`). -/
def LibCallOkAt (m : Module) (o : Orc) (fn : Func) (ρ : Env) (isr : List Inst) (s : St) : Prop :=
  ∀ (d : DeclId) (dc : Decl) (fty : FnTy) (cargs : List Arg) (tk : TailKind)
    (cc : Option CallConv) (rest : List Inst) (vs : List Val),
    isr = .call ⟨.external d, fty, cargs, {}, {}, tk, {}, cc⟩ :: rest → TailOk tk →
    m.decls[d]? = some dc → dc.ty = fty → fty.varargs = false →
    cargs.all (fun a => a.attrs == {}) = true →
    dc.paramAttrs.all (· == {}) = true → dc.retAttrs = {} → dc.attrs.returnsTwice = false →
    cargs.length = vs.length →
    (haveI : Who := Who.main; ∀ p ∈ cargs.zip vs, (p.1.val.eval ρ : M Val).run o s
      = .ret [] (.ok p.2, s) ∧ LibCallL4.PlainVAt o s p.2) →
    ∀ (lh : List Event) (s' : St), (hideIf fn ρ (tailB tk)).run o s = .ret lh (.ok (), s') →
    ∃ st : List CallFrame, LibStepOk m o
      (.exec (.env { decl := d, args := vs, argTys := cargs.map (·.ty), attrs := dc.attrs.meet {} }) st, s')

/-- At a non-`tail` call the hide is a no-op: `LibCallOkAt`'s state is the cursor's. -/
theorem hideIf_false (fn : Func) (ρ : Env) (o : Orc) (s : St) :
    (hideIf fn ρ false).run o s = .ret [] (.ok (), s) := rfl

/-- **(d1) obligation**: `LibOk'` gives `LibCallOkAt` at every pinned cursor (`CurL`), by
`LibOkExactReach.reachL_libCall` (the frame is reached at the state after `beginCall` and the
tail hide, `fnStep`'s `.call` arm) and `LibOk'` at that configuration, using
`LibOkExactReachCurL.libCallOkAt_of_libOk'`. -/
def libCallOkAt_of_libOk'_stmt : Prop :=
  ∀ (m : Module) (file : String) (o : Orc) (f : FnId) (args : M (List Val)) (cl : SegL)
    (lb : Label) (b : Block) (ρ : Env) (isr : List Inst) (s : St),
    LibOk' m file o → startL m file = some (f, args) →
    m.funcs[cl.f]? = some cl.fn → CurL m f args o cl lb b ρ isr s → LibCallOkAt m o cl.fn ρ isr s

end Equiv.Whole.LibOkExactF4Stmt

/-! ## (d2) The step without the pointwise excuse

Stated in `GlueF3`/`GlueF4`'s namespaces, beside the originals they copy. -/

namespace Equiv.Whole.GlueF3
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
open Equiv.Ops (MemInv MemF3)
open Equiv.Ops.LiveBound (SizeBound)
open Equiv.Ops (PtrFragCanon)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack blockL jumpV entryV entryL thenL FunTable entryMainV)
open Equiv.Whole.RunHypF3 (VPos VStep VSteps VStepN VStepsN RunsTo)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **`GlueF3.StepF3G` with a real-return guard on `call_sim`**: the
same five alternatives, verbatim, except that alternative 4's `call_sim` is asked only for the
return of the callee's own run: `(Module.call {} m ⟨.fn g, vs, tys, {}⟩).run o s1` returns `w` at
`s2` (some events). `StepF3G` asks it for every `w s2` related at `μ'`; at `LibOk'` the resumed
pair must carry `PinF4`'s `ReachL` at `s2`, which only the real return gives
(`LibOkExactReach.reachL_ret_of_call`). `StepF3G` implies `StepF3G'` (the new premise is only dropped):
`CallSimRunF4.stepF3G'_of_stepF3G`. No tail restriction here: alternative 4's `cl.run` equation
is at the call's `s1`, after the hide at a `tail` call
(`RelF4.call_step4_def_gen_a` covers both). -/
def StepF3G' (Ss S1 : VPos → VPos → Prop) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL)
    (κ : (CallTarget → M Ret) → CallTarget → M Ret := id) (keepG : St → St → Prop := fun _ _ => True)
    (logK : MemMap → VPos → Mem → Prop := fun _ _ _ => True) :
    Prop :=
  -- 1. return: the callee's frame popped on both sides, the invariant at some `μ' ≥ μ`
  (∃ (v : dvalue) (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap),
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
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
    -- what the level requires a callee to keep (`keepG`, `True` at F3; F4's `GlueF4.CalleeKeep4`)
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
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
    (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
  -- 3. jump, at some `μ' ≥ μ` (the block's `alloca`s)
  (∃ (tgt : block_id) (b : block dtyp) (st' : FusedS) (j' : Label × Env) (s' : St) (μ' : MemMap),
    RM.find tgt cv.bmap = some b ∧
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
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
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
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
      -- The return is the callee's real one
      (∃ l, (haveI : Who := Who.main; (Module.call {} m ⟨.fn g, vs, tys, {}⟩).run o s1) =
        .ret l (.ok (.ret w), s2)) →
      ∃ x2 : VPos, S1 y x2 ∧ x2.callers = x.callers ∧ Equiv.Whole.RunHypF3.LogExt y.log x2.log ∧
        ∃ n < cl.fuel, R μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
          { cl with run := fun X => kL X (.ret w) s2, fuel := n })) ∨
  -- 5. excused: from `x`, Vellvm's run reaches an instruction that violates a run hypothesis
  Equiv.Whole.RunHypF3.ExcusedVG Ss F x cv

end Equiv.Whole.GlueF3

namespace Equiv.Whole.GlueF4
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
open Equiv.Whole.GlueF3 (RunHypF3 memAfter mainPos0 mainPosArgc ArgcFileOk StepF3G StepF3G' PadG)
open Equiv.Whole.RunHypF3 (FTab VInstrT VFrm VCaller LogE VPos VStep VSteps RunsTo EvalTo SegAt
  VMainEntry ptrOf)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **`StepF4` at `LibOk'`**: `StepF4` with `StepF3G'` (the real-return
guard on `call_sim`) and without alternative 7 (`ExcusedL4`). `ExcusedL4` is pointwise in the
oracle and holds at `LibOk'` oracles that answer `env ≠ 0` at positions no library call reads
(`LibOkExactF4Stmt.excusedL4_libOk'`), so a relation stepping by `StepF4` could end in it; the
locks step by `StepF4'`, whose every alternative is either related or ends on both sides. -/
def StepF4' (F : FTab) (m : Module) (o : Orc) (q : mcfg dtyp)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) :
    Prop :=
  StepF3G' (VSteps4 q F) (VStep4 q F) F m o R μ x cv cl (declFix m) CalleeKeep4Os (HeapRetLog4 q F) ∨
  ExcusedV4 q F x cv ∨
  LibStep q F m o R μ x cv cl ∨
  CallUb4 F cv cl

/-- **`StepF4` without alternative 7, before the guard** (the leaves' conclusion for the `.f4`
locks): `StepF4`'s alternatives 1-5, 5', 6 and 8, with `StepF3G` (no real-return guard). The
leaves (`RelF4.atTerm_step4_a`, `call_step4_def_a`, the per-cursor `puts`/`putchar` copies) never
produce alternative 7 at a `LibCallOkAt` cursor, so they can conclude this. The lock closure turns
it into `StepF4'` into `R_F4I PinF4` (alternative 4's guard and `PinF4` at the successors). -/
def StepF4N (F : FTab) (m : Module) (o : Orc) (q : mcfg dtyp)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) :
    Prop :=
  StepF3G (VSteps4 q F) (VStep4 q F) F m o R μ x cv cl (declFix m) CalleeKeep4Os (HeapRetLog4 q F) ∨
  ExcusedV4 q F x cv ∨
  LibStep q F m o R μ x cv cl ∨
  CallUb4 F cv cl

/-- `StepF4N` is a `StepF4` (it only drops alternative 7). -/
theorem stepF4_of_N {F : FTab} {m : Module} {o : Orc} {q : mcfg dtyp}
    {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : StepF4N F m o q R μ x cv cl) : StepF4 F m o q R μ x cv cl := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr h)))

section G3use'
open Equiv.Whole.GlueF1 (tv restL)

/-- **(d3) The alt-7-free divergence lemma** (`GlueF4.noEndF4_div` /
`G3.noEndF4_div'` / `noEndF4_step`): the same conclusion, from a relation stepping by `StepF4'`,
without `hLo : ∀ cl, ¬ ExcusedL4 o cl`. Proof route: `noEndF4_step`'s case split, minus the
alternative-7 case (its only use of `hLo`, `GlueF4.lean:2514`); the call case uses the
`call_sim` guard with `CallSimRunF4.callRun_of_endsF4` at the
callee's `EndsF4 … (.ret …)`. -/
def NoEndF4'Stmt : Prop :=
  ∀ {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc}
    {R : MemMap → VPos → SegV → SegL → Prop} {P : VPos → Prop},
    (∀ μ x cv cl, R μ x cv cl → StepF4' F m o q R μ x cv cl) →
    (∀ {a b}, P a → VSteps4 q F a b → P b) →
    (∀ {a} (cv : SegV), P a → ¬ ExcusedV4 q F a cv) →
    ∀ {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}, NoEndF4 q F m o R P μ x cv cl →
    ∃ s : Str Event, restL m o cl = .div s ∧ (∀ i, ∃ w, L.streamOut s i = .ok w) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (k : FusedS × T → V.Tree),
        ∃ c, ObsV (ITree.bind (tv F cv K) k) (.div c) ∧ Out.SameLimit c (L.streamOut s)

end G3use'

end Equiv.Whole.GlueF4

namespace Equiv.Whole.LibOkExactF4Stmt

open Equiv.Whole.RelF4
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## (e) The locks at `LibOk'` -/

/-- **(e1) The lock for `i32 main()` at `LibOk'`**: `RelF4Lock.lock_main0_F4`'s statement with
`(∀ n, o.int n ≠ 1)` replaced by `LibOk' m file o`, the start `(f, args)` of `startL` and the start
configuration reached (`ReachL` at the call of `f` above `rootStack`, from `s1`), concluding
`StepF4'`. Proof: `R := R_F4 ∧ PinF4 … f args` (`LibOkExactLockGlue.RPin`), closed under `StepF4'`
by the pinned dispatcher `LibOkExactLockGlue.lockF4'_pinF4` from the leaves (`PinLeavesF4Stmt`) and
`CurOk` (`libCallOkAt_of_libOk'_stmt`). -/
def LockMain0F4'Stmt : Prop :=
  ∀ (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩),
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
      (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] → s1.os.started = false →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      MemF3 μ0 σ2 s1.mem.pushFrame → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      LibTable q F s0.2.2 → GlobalsInv μ0 q s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem →
      GlueF4.MemInLogG q (mainPos0 df b0 s0 σ2 va) → GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem →
      GlueF4.NoFragG s1 → Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      ∀ (file : String) (args : M (List Val)), LibOk' m file o → startL m file = some (f, args) →
      ReachL m f args o (.call ⟨.fn f, [], [], {}⟩ rootStack, s1) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → GlueF4.StepF4' F m o q R μ x cv cl

/-- **(e2) The lock for `i32 main(i32, ptr)` at `LibOk'`**: as `LockMain0F4'Stmt`, from
`RelF4Lock.lock_main_argc_F4`. -/
def LockMainArgcF4'Stmt : Prop :=
  ∀ (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")),
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] → s1.os.started = false → (s1.mem.meta? pl.blk).isSome = true →
      (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) →
      (∀ k, s1.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      MemF3 μ0 s0.1 s1.mem →
      s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      (∀ o, μ0.pad pl.blk o = false) →
      PtrRel μ0.ι pv (.val pl) →
      LibTable q F s0.2.2 → GlobalsInv μ0 q s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem →
      GlueF4.MemInLogG q (mainPosArgc df b0 s0 pv) → GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem →
      GlueF4.NoFragG s1 → Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      ∀ (file : String) (args : M (List Val)), LibOk' m file o → startL m file = some (f, args) →
      ReachL m f args o (.call ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩ rootStack, s1) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPosArgc df b0 s0 pv) (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (GlueF4.entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → GlueF4.StepF4' F m o q R μ x cv cl

/-- **(f) The assembly**: the alt-7-free divergence lemma and the two locks give `equiv_F4'_stmt`.
Proof: `e1ok_main0_F4_key`/`e1ok_main_argc_F4_key` at `LibOk'`, with
`hlock` from the locks above, the start `ReachL` from `LibOkExact.reachL_start`, and
`NoEndF4'Stmt` instead of `noEndF4_div` (no `libOk_not_excusedL4`). -/
def AssemblyF4'Stmt : Prop :=
  GlueF4.NoEndF4'Stmt → LockMain0F4'Stmt → LockMainArgcF4'Stmt →
    Equiv.Whole.LibOkExactF4.equiv_F4'_stmt

/-! ## Rule 6: why alternative 7 goes -/

/-- **`ExcusedL4` holds at a `LibOk'` oracle** (rule 6 for `StepF4'`): D-0047's program at
`orcEnv1` (every environment answer `1`; `libOk'_orcEnv1`) is `LibOk'`, and `ExcusedL4` holds of
every segment, so `StepF4`'s alternative 7 cannot be refuted from `LibOk'`: a lock stepping by
`StepF4` proves nothing at `LibOk'` oracles. `StepF4'` drops it. -/
theorem excusedL4_libOk' :
    ∃ o, LibOk' Equiv.Differences.D0047.prog "D-0047.ll" o ∧ ∀ cl, GlueF4.ExcusedL4 o cl :=
  ⟨Equiv.Whole.LibOkExactExamples.orcEnv1, Equiv.Whole.LibOkExactExamples.libOk'_orcEnv1,
    fun _ => .inr ⟨0, by decide⟩⟩

/-- Mutation: at `orcFail` (`malloc`'s answer `1`), `LibOk'` fails. -/
theorem not_libOk'_orcFail : ¬ LibOk' Equiv.Differences.D0047.prog "D-0047.ll" Equiv.Differences.D0047.orcFail :=
  Equiv.Whole.LibOkExactExamples.not_libOk'_orcFail

end Equiv.Whole.LibOkExactF4Stmt
