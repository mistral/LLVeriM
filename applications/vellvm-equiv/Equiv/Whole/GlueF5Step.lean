import Equiv.Whole.RelF5
import Equiv.Whole.RelF5Det
import Equiv.Whole.RelF5DetExamples

/-!
# F5's step relation and block relation (statements)

The relation half:

* **`StepF5G`** is `GlueF3.StepF3G`, copied, with one change: its hook `logK` reads LLVM2Lean's
  whole state `St` at the callee's returning position, not only `s.mem`. `StepF3G`'s return and
  resume alternatives (1 and 4) hand the caller only `keepG cl.s0 s'` and `logK μ' y s'.mem`, so no
  hook relates the returning position `y` to LLVM2Lean's internal counter `tick s' .int`, and the
  oracle invariant could not be carried across a return. `stepF5G_iff` shows the copy is faithful:
  at a `logK` that reads only the memory, `StepF5G` is `StepF3G` (by `Iff.rfl`).
* **`RetK5`**: F5's `logK`, F4's `HeapRetLog4` and the oracle invariant `OracleFrom` (`RelF5Reads`)
  at the returning position, from the returning state's counter.
* **`S5s`**: the reflexive-transitive closure of F5's pinned run machine `RelF5.S5` (`RelF5Det`),
  which replaces F4's `VSteps4` in F5's excused segments (`ExcusedV5`) and library steps
  (`LibStep5`, `GlueF4.LibStep` with `VSteps4` replaced by `S5s`).
* **`StepF5`**: `GlueF4.StepF4` over `StepF5G` at `Ss := S5s q F`, `S1 := S5 q F` and
  `logK := RetK5`, with F4's `ExcusedL4` and `CallUb4` unchanged (they read no position).
* **`AtTermF5`**: `RelF4.AtTermF4` with `Tr` at the state's counter, as `AtBlockF5`/`MidBlockF5`.
* **`R_F5`**: `RelF4.R_F4`'s body with `AtBlockF5`/`MidBlockF5` at `Tr := OracleFrom (S5 q F) Rq o x`:
  the oracle answers the requests `Rq` of Vellvm's pinned run from `x`, from LLVM2Lean's counter.
  `Rq` is generic: `reqF fp l genv e` at a float instruction, `libReq n` at a library
  intrinsic (`WalkLibF5`), `[]` at call and terminator heads (`WalkCallF5`).
* **The initial oracle** (`oracleSplice`): `initModule` reads `k0` answers (one per global,
  function, declaration and block address, `Sem/Run.lean:92-110`) before `@main`'s first block.
  For `main(i32, ptr)`, `k0` also counts the two `chooseInt` draws of `argv`'s setup
  (`LCfg.mainSetupL` → `argvSetupL`, `Sim/LCfg.lean:608,612`: the placements of the file name and of
  the `argv` array).
  F4's initial lemmas hold at every `LibOk` oracle, so the witness agrees with a given `LibOk`
  oracle `o0` on `[0, k0)` (`oracleSplice_lt`, explicit prefix agreement) and answers Vellvm's run
  from `k0` on (`oracleFrom_splice`); it is `LibOk` when both parts are (`libOk_splice`).

**Status:** statements.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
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
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Ops (MemInv MemF3)
open Equiv.Whole.Glue (RetFrame)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack blockL jumpV entryV entryL thenL)
open Equiv.Whole.GlueF3 (memAfter LogMatch StackKept FixedKept StackLogged AlignInv ArgsOKrP)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (FTab VPos VStep RunsTo SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (InvF4 RootsF4 ActsF4 LocalsInLogG maskSc)
open Equiv.Sim.Instr (EnvRel)
open Equiv.Whole.RelF5 (S5 OracleFrom AtBlockF5 MidBlockF5 AtBlockF5Os MidBlockF5Os)
open Equiv.Ops.FOracle (Req)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.GlueF5Step

/-! ## F5's run machine, many steps -/

/-- **Many steps of F5's pinned machine** (`RelF5.S5`), F5's counterpart of `GlueF4.VSteps4`. -/
inductive S5s (q : mcfg dtyp) (F : FTab) : VPos → VPos → Prop where
  | refl (x : VPos) : S5s q F x x
  | step {x y z : VPos} : S5 q F x y → S5s q F y z → S5s q F x z

theorem S5s.trans {q : mcfg dtyp} {F : FTab} {x y z : VPos} (h1 : S5s q F x y) (h2 : S5s q F y z) :
    S5s q F x z := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

theorem S5s.single {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : S5 q F x y) : S5s q F x y := by
  exact .step h (.refl _)

/-- An `S5s` run is a `VSteps4` run (`S5.vstep4`), so F4's facts along runs apply. -/
theorem S5s.vsteps4 {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : S5s q F x y) :
    Equiv.Whole.GlueF4.VSteps4 q F x y := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step h.vstep4 ih

/-- **The oracle invariant along a run**: `OracleFrom` moves past the requests of every step. -/
theorem oracleFrom_S5s {q : mcfg dtyp} {F : FTab} {Rq : VPos → List Req} {o : Orc} {x y : VPos}
    {k : Nat} (h : OracleFrom (S5 q F) Rq o x k) (hs : S5s q F x y) :
    ∃ rs, Equiv.Whole.RelF5.ReadsTo (S5 q F) Rq x rs y ∧ OracleFrom (S5 q F) Rq o y (k + rs.length) := by
  induction hs generalizing k with
  | refl x => exact ⟨[], .refl _, by simpa using h⟩
  | @step x y z hxy _ ih =>
    obtain ⟨rs, hr, ho⟩ := ih (Equiv.Whole.RelF5.oracleFrom_step h hxy)
    refine ⟨Rq x ++ rs, .step hxy hr, ?_⟩
    rw [List.length_append, ← Nat.add_assoc]
    exact ho

/-! ## `StepF3G` with a state-level return hook -/

/-- **`GlueF3.StepF3G` with `logK` over LLVM2Lean's state** (module docstring): the text of
`StepF3G` (`Whole/GlueF3.lean`), with `logK : MemMap → VPos → St → Prop` applied to the returning
state `s'` (alternative 1) and `s2` (alternative 4) instead of their memories. -/
def StepF5G (Ss S1 : VPos → VPos → Prop) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL)
    (κ : (CallTarget → M Ret) → CallTarget → M Ret := id) (keepG : St → St → Prop := fun _ _ => True)
    (logK : MemMap → VPos → St → Prop := fun _ _ _ => True) :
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
    -- what the level requires a callee to keep (`keepG`, `True` at F3; F4's `GlueF4.CalleeKeep4Os`)
    keepG cl.s0 s' ∧ s'.accessFree = true ∧
    -- the returning position: the run machine is at the `ret` with value `v`, its log extends
    -- `x`'s and matches `μ'` and LLVM2Lean's memory after the pop
    ∃ y : VPos, Ss x y ∧ y.callers = x.callers ∧ y.top.code = [] ∧
      RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' ∧
      Equiv.Whole.RunHypF3.LogExt x.log y.log ∧ LogMatch μ' y s'.mem ∧ StackLogged μ' y s'.mem ∧
      AlignInv μ' y s'.mem ∧ logK μ' y s') ∨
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
      LogMatch μ' y s2.mem → StackLogged μ' y s2.mem → AlignInv μ' y s2.mem → logK μ' y s2 →
      ∃ x2 : VPos, S1 y x2 ∧ x2.callers = x.callers ∧ Equiv.Whole.RunHypF3.LogExt y.log x2.log ∧
        ∃ n < cl.fuel, R μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
          { cl with run := fun X => kL X (.ret w) s2, fuel := n })) ∨
  -- 5. excused: from `x`, Vellvm's run reaches an instruction that violates a run hypothesis
  Equiv.Whole.RunHypF3.ExcusedVG Ss F x cv

/-- **The copy is faithful**: at a `logK` that reads only the memory, `StepF5G` is `StepF3G`. -/
theorem stepF5G_iff (Ss S1 : VPos → VPos → Prop) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos)
    (cv : SegV) (cl : SegL) (κ : (CallTarget → M Ret) → CallTarget → M Ret)
    (keepG : St → St → Prop) (L : MemMap → VPos → Mem → Prop) :
    StepF5G Ss S1 F m o R μ x cv cl κ keepG (fun μ y s => L μ y s.mem) ↔
      Equiv.Whole.GlueF3.StepF3G Ss S1 F m o R μ x cv cl κ keepG L := by
  exact Iff.rfl

/-! ## F5's step -/

/-- **F5's return hook** (`StepF5G`'s `logK`): F4's `HeapRetLog4` at the returning position `y`,
and the oracle answers the requests of Vellvm's run from `y` from the returning state's counter. -/
def RetK5 (q : mcfg dtyp) (F : FTab) (Rq : VPos → List Req) (o : Orc) (μ : MemMap) (y : VPos)
    (s : St) : Prop :=
  Equiv.Whole.GlueF4.HeapRetLog4 q F μ y s.mem ∧ OracleFrom (S5 q F) Rq o y (FVM.HasTicks.tick s .int)

/-- **An excused Vellvm segment, F5**: `GlueF4.ExcusedV4` over F5's machine. -/
def ExcusedV5 (q : mcfg dtyp) (F : FTab) (x : VPos) (cv : SegV) : Prop :=
  ∃ y, S5s q F x y ∧ SegAt F cv y ∧ Equiv.Whole.GlueF4.Bad4 q F y

/-- **A library call with output, F5**: `GlueF4.LibStep`, with the resumed position reached by
F5's machine (`S5s`) instead of `VSteps4`. -/
def LibStep5 (q : mcfg dtyp) (F : FTab) (m : Module) (o : Orc)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) :
    Prop :=
  ∃ (dt' : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 st2 : FusedS)
      (ld : function_denotation) (bs : List Vellvm.Semantics.VellvmIntegers.int8) (v : dvalue)
      (d : DeclId) (dc : Decl) (vs : List Val) (tys : List Ty) (site : FnAttrs) (w : Val)
      (s1 s2 : St)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
    -- Vellvm: the segment reaches the call, and the call emits `bs` and returns `v`
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → LibCallLaw r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1) ∧
      ∃ k' : Unit → MCFGbot O,
        TauTo (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)
          (Vis (.inl1 (IO_stdout bs)) k') ∧
        TauTo (k' ()) (r.run (ITree.bind (kV (.inr v)) k) st2)) ∧
    lookup_defn fv F = some ld ∧
    (ld = Vellvm.Semantics.Libraries.puts_denotation ∨
      ld = Vellvm.Semantics.Libraries.putchar_denotation) ∧
    -- LLVM2Lean: the call of the built-in `d` emits the same bytes and returns `w`
    m.decls[d]? = some dc ∧
    (dc.builtin? = some .puts ∨ dc.builtin? = some .putchar) ∧
    (∀ X, cl.run X = thenL ((haveI : Who := Who.main; Module.call {} m ⟨.decl d, vs, tys, site⟩).run o s1) (kL X)) ∧
    (haveI : Who := Who.main;
      (Module.call {} m ⟨.decl d, vs, tys, site⟩).run o s1 =
        .ret [Event.out 1 (Equiv.V.bytes bs)] (.ok (.ret w), s2)) ∧
    -- the resumed pair is related, with fewer calls left, at a position after the call, in the
    -- same frame (`x'.callers = x.callers`, log extended), at some `μ' ≥ μ`: the call itself writes
    -- no memory, but the call-free stretch before it may `alloca`/`malloc` (`RelF4.stepF4_pre`)
    ∃ (μ' : MemMap) (x' : VPos), μ.Le μ' ∧ S5s q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧
      ∃ n < cl.fuel, R μ' x' { cv with seg := kV (.inr v), st := st2 }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n }

/-- **The library alternatives of `StepF5`** (F4's `RelF4.StepF4Lib` over F5's machine). -/
def StepF5Lib (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module) (o : Orc) (q : mcfg dtyp)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) :
    Prop :=
  ExcusedV5 q F x cv ∨ LibStep5 q F m o R μ x cv cl ∨ Equiv.Whole.GlueF4.ExcusedL4 o cl ∨
    Equiv.Whole.GlueF4.CallUb4 F cv cl

/-- **F5's step** (`GlueF4.StepF4` over F5's machine, module docstring). -/
def StepF5 (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module) (o : Orc) (q : mcfg dtyp)
    (Rq : VPos → List Req) (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos)
    (cv : SegV) (cl : SegL) : Prop :=
  StepF5G (S5s q F) (S5 q F) F m o R μ x cv cl (Equiv.Whole.GlueF4.declFix m)
    Equiv.Whole.GlueF4.CalleeKeep4Os (RetK5 q F Rq o) ∨
  StepF5Lib F m o q R μ x cv cl

theorem stepF5_of_lib {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc}
    {q : mcfg dtyp} {Rq : VPos → List Req} {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap}
    {x : VPos} {cv : SegV} {cl : SegL} (h : StepF5Lib F m o q R μ x cv cl) :
    StepF5 F m o q Rq R μ x cv cl := .inr h

/-! ## F5's block relation -/

/-- **At the terminator, F5** (`RelF4.AtTermF4` with `Tr` at the state's internal counter; the OS state
unstarted at `s`, as `AtTermF4`). -/
def AtTermF5 (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id) (x : VPos) (cv : SegV)
    (cl : SegL) (Tr : Nat → Prop) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (st : FusedS) (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    EnvRel μ.ι (maskSc dead (sc0 ++ Equiv.Corr.codeSlots vb.blk_code)) (cl.fn.endCtx lb)
      (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (denote_terminator vb.blk_term) k) st)) ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF3 μ st.1 s.mem ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
    InvF4 μ (Equiv.Corr.argvOf d) x cl ρ s.mem ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (termB {} m (GlueF4.declFix m X) cl.f cl.fn ρ b.term)).run o s) ∧
    SegAt F cv x ∧ RelF3.PosAt (some x) vb.blk_id [] vb.blk_term st ∧
    RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) (locals st) ρ s ∧ ActsF4 s ∧
    LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x ∧ GlueF4.ConstGlobals μ q genv s.mem ∧
    s.os.started = false ∧ Tr (FVM.HasTicks.tick s .int)

/-- **Forget the counter, at the terminator.** -/
theorem AtTermF5.toF4 {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id}
    {x : VPos} {cv : SegV} {cl : SegL} {Tr : Nat → Prop}
    (h : AtTermF5 q μ F m o genv w d dead x cv cl Tr) :
    Equiv.Whole.RelF4.AtTermF4 q μ F m o genv w d dead x cv cl := by
  obtain ⟨lb, b, vb, sc0, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, -⟩ := h
  exact ⟨lb, b, vb, sc0, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22⟩

/-- **Mutation**: `AtTermF5` at `Tr := fun _ => False` is empty (the counter conjunct is read). -/
theorem AtTermF5.not_false {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id}
    {x : VPos} {cv : SegV} {cl : SegL}
    (h : AtTermF5 q μ F m o genv w d dead x cv cl (fun _ => False)) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := h
  exact ht

/-- **The F5 block relation** (module docstring): `RelF4.R_F4`'s body, with `AtBlockF5`/`MidBlockF5`
at `Tr := OracleFrom (S5 q F) Rq o x`. As in `R_F4`, the block position is the pinned one with
LLVM2Lean's OS state unstarted at its block state (`RelF5.AtBlockF5Os`/`MidBlockF5Os`), which the
library output calls need. -/
def R_F5 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (Rq : VPos → List Req) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) : Prop :=
  SegAt F cv x ∧
  ∃ (d : VDef) (w : FnWit), HeadF1 q ws m F genv w d cv cl ∧
    GlobalsInv μ q genv cl.s0 ∧ Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem ∧ LibTable q F genv ∧
    (AtBlockF5Os q μ m o genv w d (Equiv.Corr.deadF4 q d) cv cl (OracleFrom (S5 q F) Rq o x)
        (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) ∨
      MidBlockF5Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (OracleFrom (S5 q F) Rq o x)
        (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))

/-- **A step from a later position of the same frame is a step from `x`, F5** (`RelF4.stepF4_pre`
over F5's machine). -/
theorem stepF5_pre {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
    {o : Orc} {Rq : VPos → List Req} {R : MemMap → VPos → SegV → SegL → Prop} {μ μ' : MemMap}
    {x x' : VPos} {cv : SegV} {cl : SegL} (hxx : S5s q F x x') (hc : x'.callers = x.callers)
    (hlx : Equiv.Whole.RunHypF3.LogExt x.log x'.log)
    (hμ : μ.Le μ') (h : StepF5 F m o q Rq R μ' x' cv cl) : StepF5 F m o q Rq R μ x cv cl := by
  rcases h with h | ⟨y, hy, hs, hb⟩ | h | h | h
  · refine .inl ?_
    rcases h with ⟨v, w, st', s', μ'', hV, hRF, hg, hrun, hFB, hle, hval, hmem, hSK, hFK, hKG, hAF', y, hy,
        hyc, hcode, hruns, hly, hLM, hSL, hAI, hLK⟩ |
      hub |
      ⟨tgt, b, st', j', s', μ'', hf, hV, hrun, hle, x'', n, hs, hcc, hlj, hR⟩ |
      ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, h1, h2, h3, h4, h5, h6, h7, h8,
        h9, h10, h11, h12, h13, h14, h15, hle, x1, hs, hlen, hl1, hent, hres⟩ |
      ⟨y, hy, hs, hb⟩
    · exact .inl ⟨v, w, st', s', μ'', hV, hRF, hg, hrun, hFB, hμ.trans hle, hval, hmem, hSK, hFK, hKG, hAF',
        y, hxx.trans hy, hyc.trans hc, hcode, hruns, hlx.trans hly, hLM, hSL, hAI, hLK⟩
    · exact .inr (.inl hub)
    · exact .inr (.inr (.inl ⟨tgt, b, st', j', s', μ'', hf, hV, hrun, hμ.trans hle, x'', n,
        hxx.trans hs, hcc.trans hc, hlx.trans hlj, hR⟩))
    · exact .inr (.inr (.inr (.inl ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hμ.trans hle, x1,
        hxx.trans hs, by rw [hlen, hc], hlx.trans hl1, hent,
        fun μ' v w st2 fm s2 y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 => by
            obtain ⟨x2, hx2, hcx2, hr⟩ :=
              hres μ' v w st2 fm s2 y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
            exact ⟨x2, hx2, hcx2.trans hc, hr⟩⟩)))
    · exact .inr (.inr (.inr (.inr ⟨y, hxx.trans hy, hs, hb⟩)))
  · exact .inr (.inl ⟨y, hxx.trans hy, hs, hb⟩)
  · obtain ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1, s2, kL, h1, h2,
      h3, h4, h5, h6, h7, μ'', x'', hle, hs, hcc, hl, hR⟩ := h
    exact .inr (.inr (.inl ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1,
      s2, kL, h1, h2, h3, h4, h5, h6, h7, μ'', x'', hμ.trans hle, hxx.trans hs, hcc.trans hc,
      hlx.trans hl, hR⟩))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

/-! ## The initial oracle -/

/-- **The spliced oracle**: `o0`'s internal answers below `k0` (the reads of `initModule`, and for
`main(i32, ptr)` the two placement draws of `argvSetupL`, `Sim/LCfg.lean:608,612`), then `o'`'s
from `0`; `o0`'s environment answers. -/
def oracleSplice (o0 : Orc) (k0 : Nat) (o' : Orc) : Orc :=
  ⟨fun n => if n < k0 then o0.int n else o'.int (n - k0), o0.env⟩

/-- **Prefix agreement**: below `k0` the splice answers as `o0`. -/
theorem oracleSplice_lt (o0 : Orc) (k0 : Nat) (o' : Orc) {n : Nat} (hn : n < k0) :
    (oracleSplice o0 k0 o').int n = o0.int n := by
  simp [oracleSplice, hn]

/-- **Shifted answers**: from `k0` on, the splice answers Vellvm's run as `o'` from `0`. -/
theorem oracleFrom_splice {α : Type} {S : α → α → Prop} {Rq : α → List Req} {o0 o' : Orc}
    {k0 : Nat} {x : α} (h : OracleFrom S Rq o' x 0) : OracleFrom S Rq (oracleSplice o0 k0 o') x k0 := by
  intro rs z hr j hj
  have := h rs z hr j hj
  simp only [Nat.zero_add] at this
  simp only [oracleSplice, show ¬ (k0 + j < k0) by omega, ite_false, Nat.add_sub_cancel_left]
  exact this

/-- **The splice is `LibOk`** when both parts are. -/
theorem libOk_splice (m : Module) (file : String) {o0 o' : Orc} (k0 : Nat)
    (h0 : Equiv.Whole.LibOk m file o0) (h' : Equiv.Whole.LibOk m file o') :
    Equiv.Whole.LibOk m file (oracleSplice o0 k0 o') := by
  refine ⟨fun n => ?_, h0.2⟩
  simp only [oracleSplice]
  split
  · exact h0.1 n
  · exact h'.1 _

/-- **F5's witness oracle**: `Orc.zero` (F4's `LibOk` oracle) on `initModule`'s `k0` reads, then
`RelF5Reads.oracleRun` of F5's pinned machine from `@main`'s entry position `x0`. -/
noncomputable def oracleF5 (q : mcfg dtyp) (F : FTab) (Rq : VPos → List Req) (x0 : VPos) (k0 : Nat) : Orc :=
  oracleSplice FVM.Orc.zero k0 (Equiv.Whole.RelF5.oracleRun (S5 q F) Rq x0)

/-- **The witness, F5**: on an `InF5D` program, `oracleF5` agrees with `Orc.zero` below `k0`,
answers the requests of F5's run from `x0` from `k0` on, and is `LibOk` when those requests are
well formed. -/
theorem oracleF5_spec (m : Module) (file : String) {q : mcfg dtyp} (hq : Equiv.Corr.InF5D q)
    (F : FTab) (Rq : VPos → List Req) (x0 : VPos) (k0 : Nat) :
    (∀ n < k0, (oracleF5 q F Rq x0 k0).int n = FVM.Orc.zero.int n) ∧
    OracleFrom (S5 q F) Rq (oracleF5 q F Rq x0 k0) x0 k0 ∧
    (Equiv.Whole.RelF5.ReadsOk (S5 q F) Rq x0 → Equiv.Whole.LibOk m file (oracleF5 q F Rq x0 k0)) := by
  refine ⟨fun n hn => oracleSplice_lt _ _ _ hn, ?_, fun hOk => libOk_splice m file k0 (Equiv.Whole.libOk_zero m file)
      (Equiv.Whole.RelF5.libOk_oracleRun m file hOk)⟩
  -- `oracleFrom_splice` at `VPos : Type 1` (it is stated at `α : Type`): the same argument
  intro rs z hr j hj
  have := Equiv.Whole.RelF5.oracleFrom_S5 (F := F) hq Rq x0 rs z hr j hj
  simp only [Nat.zero_add] at this
  simp only [oracleF5, oracleSplice, show ¬ (k0 + j < k0) by omega, ite_false, Nat.add_sub_cancel_left]
  exact this

/-! ## Rule 6: instances and mutations -/

namespace Examples

open Equiv.Whole.RelF5.Examples (S2 Rq2)

/-- **Instance**: spliced after `5` initial reads, the oracle of `RelF5Reads.Examples.S2` answers its
run from counter `5`. -/
theorem oracleFrom_splice_S2 :
    OracleFrom S2 Rq2 (oracleSplice FVM.Orc.zero 5 (Equiv.Whole.RelF5.oracleRun S2 Rq2 0)) 0 5 :=
  oracleFrom_splice (Equiv.Whole.RelF5.oracleFrom_oracleRun Equiv.Whole.RelF5.Examples.readsDet_S2)

/-- **Instance**: the NaN request of `S2`'s run is answered at counter `5 + 1`, with `3`. -/
theorem splice_S2_six :
    (oracleSplice FVM.Orc.zero 5 (Equiv.Whole.RelF5.oracleRun S2 Rq2 0)).int 6 = 3 := by
  simp only [oracleSplice, show ¬ (6 < 5) by decide, ite_false]
  exact Equiv.Whole.RelF5.Examples.oracleRun_S2.2

/-- **Mutation (no shift)**: the spliced oracle does not answer `S2`'s run from counter `0`: answer
`1` is `Orc.zero`'s `0`, not the NaN request's `3`. So the shift by `initModule`'s reads matters. -/
theorem not_oracleFrom_splice_S2_zero :
    ¬ OracleFrom S2 Rq2 (oracleSplice FVM.Orc.zero 5 (Equiv.Whole.RelF5.oracleRun S2 Rq2 0)) 0 0 := by
  intro h
  have := h _ _ Equiv.Whole.RelF5.Examples.readsTo_S2 1 (by decide)
  simp [oracleSplice, FVM.Orc.zero] at this
  revert this
  decide

/-- **Instance**: `stepF5G_iff` at F4's return hook: `StepF5G` at `HeapRetLog4` read on the memory is
`StepF3G` at `HeapRetLog4`, i.e. `StepF4`'s first disjunct. -/
theorem stepF5G_F4 (q : mcfg dtyp) (F : FTab) (m : Module) (o : Orc)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) :
    StepF5G (Equiv.Whole.GlueF4.VSteps4 q F) (Equiv.Whole.GlueF4.VStep4 q F) F m o R μ x cv cl
        (Equiv.Whole.GlueF4.declFix m) Equiv.Whole.GlueF4.CalleeKeep4Os
        (fun μ y s => Equiv.Whole.GlueF4.HeapRetLog4 q F μ y s.mem) ↔
      Equiv.Whole.GlueF3.StepF3G (Equiv.Whole.GlueF4.VSteps4 q F) (Equiv.Whole.GlueF4.VStep4 q F) F m o
        R μ x cv cl (Equiv.Whole.GlueF4.declFix m) Equiv.Whole.GlueF4.CalleeKeep4Os
        (Equiv.Whole.GlueF4.HeapRetLog4 q F) :=
  stepF5G_iff _ _ F m o R μ x cv cl _ _ _

/-- **Mutation**: `RetK5` reads the oracle invariant: at an oracle that answers nothing
(`OracleFrom` false at every counter), no state satisfies it. -/
theorem not_retK5 {q : mcfg dtyp} {F : FTab} {Rq : VPos → List Req} {o : Orc} {μ : MemMap} {y : VPos}
    (hno : ∀ k, ¬ OracleFrom (S5 q F) Rq o y k) (s : St) : ¬ RetK5 q F Rq o μ y s := by
  exact fun h => hno _ h.2

/-- **Instance**: one step of F5's machine from `RelF5DetExamples.csP`'s entry (its user call) is an
`S5s` run that enters the callee. -/
theorem s5s_cs : ∃ F x0 y, S5s (Equiv.Corr.lower Equiv.Whole.VStep4CallExamples.csP) F x0 y ∧
    y.callers.length = 1 :=
  let ⟨F, x0, y, _, hs, hl, _⟩ := Equiv.Whole.RelF5.DetExamples.s5_cs
  ⟨F, x0, y, S5s.single hs, hl⟩

end Examples

end Equiv.Whole.GlueF5Step
