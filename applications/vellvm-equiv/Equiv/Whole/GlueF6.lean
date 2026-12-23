import Equiv.Whole.GlueF6Step
import Equiv.Whole.RelF6Lock
import Equiv.Whole.WalkStepF6
import Equiv.Whole.CallStepF6
import Equiv.Whole.TermStepF6
import Equiv.Whole.F6Oracle
import Equiv.Whole.EndsF6
import Equiv.Whole.GlueF6Argv
import Equiv.Whole.GlueF6Bx

/-!
# The assembly of `equiv_F6` (skeleton)

F6's glue, the twin of `GlueF5E3` over F6's relation and step (`GlueF6Step.R_F6R`,
`StepF6`) with F6's witness oracle `F6.oracleOf6`. This file fixes **the parts and their shapes**:
every proof that the top consumes is a named `Prop` here, and the
assembly takes them as hypotheses. A part is discharged by replacing the hypothesis with its
theorem. Nothing here is assumed elsewhere: `equiv_F6_of_parts` is a
theorem *from* the parts.

**The parts**:

* **The block lock** `BlockLock6` (`R_F6R` closed under `StepF6`), from `StepParts6` by
  `blockLockF6_of_parts`. That is `RelF6Lock.blockLockF6_of_steps` with
  * `WalkStep6` from `WalkStepF6.walk_step6`: `OpStep6`, `PtrOpStep6`, `LoadStep6`,
    `StoreStep6` (against `LoadStep6`'s statement), `AllocaStep6` (through `CodeSim6A`, with its
    alloca preservation lemmas), `MemIntrStep6`, `OtherIntrStep6` (its named hypothesis
    `ProvGe2 p F`, Vellvm's counter ≥ 2 on `Reach6`, is `provGe2_reach6`);
  * `CallStep6` from `CallStepF6.callStep6`: `CallDef6` ((d); (a) and (b); (c)),
    `CallPuts6`/`CallPutchar6`;
  * `TermStep6` = `TermStepF6.termStep6`, under its named premise `RetProd6` (the returned value:
    `RetValOk6` and `RetLive6`, CallDef6 (c)).
* **The R_F6 entries** `GlueF6Step.R_F6_main_entry0`/`R_F6_entry_argc` (proved). They take
  `hMF : MemF6 …` at the entry.
* **The entry of `equiv_F6`**: `EntryOfF6` (`EntryF5.entry_of_F5` at F6), `EntryMain0F6` and
  `EntryArgcF6` (`EntryF5.entry_main0_F5`/`entry_main_argc_F5` at F6, at the oracle `oracleOf6`
  rather than `Orc.zero`, from an `Entry6` witness). Their `MemF6` conjunct is hMF; the rest is
  under the temporary scope premise `NoPtrGlob6 p` (see `equiv_F6a_of_parts`).
  `EntryF6.entryOf_scoped`/`entryMain0_scoped`/`entryArgc_scoped` are exactly
  `equiv_F6a_of_parts_scoped`'s `hOf`/`hE0`/`hEA` at `S p := NoPtrGlob6 p = true`, from the named
  `hMF` parts `EntryF6.MemF6InitMain0`/`MemF6InitArgc`, which
  `EntryF6Init.memF6InitMain0_of_F6`/`memF6InitArgc_of_F6` prove over
  `memF6_init_main0`/`memF6_init_argc`. Removing it concerns pointer-typed globals: `GInit` over
  genv-pinned states and `ModF4.ok`'s F6 case.
* **The oracle**: `LibOk6Stmt` (`F6OracleGenv.libOk_oracleOf6'`, with `HeadsEval6`
  from `F6Heads.headsEval6_of_InF6`); `TickInit6Stmt`/`TickSetup6Stmt`
  (`F6OracleTick.tick_initModule6`/`tick_mainSetup6`): the setup's reads up to `s1`
  are `initAns6`, so `oracleFrom6_oracleOf6`'s counter is `tick s1 .int`.
* **The E3 keys** `e3_main0_F6_key`/`e3_main_argc_F6_key`: `GlueF5E3`'s keys over F6. Their
  proofs need F6's `EndsF6`/`NoEndF6` (`EndsF5`'s at `StepF6`, `RetK6`, `ExcusedV6`),
  which are in `EndsF6` (proved).

The `.code` glue obligations named in `F6RelIface` are discharged inside the step parts, not by this
assembly. `StepParts6` is taken under `InF6 p`, `CorrP p m`, `CorrWith` and `RunHypF6 p`, and every
class step is stated at a `Reach6` position with `Mid6` (so with `MemF6`):
* `NullBlk` and no mapped label block (`GlueInvF6`) are a **step-carried**
  memory invariant that `MemF6` does not imply, so they become the `MemF6` field `glue`. A part
  reads them from `MemF6` and re-establishes the field by `GlueInvF6.step`.
* `hun`, a mapped block whose `unnamedAt` is `true` has an `UnnamedAid` id (`UnnamedMapped` in
  `callPuts6`; `PtrOpStepF6.UnnamedOk6 (lower p) μ x.st s.mem` in `PtrOpStep6`): a **step-carried**
  fact of the same kind as `NoLabelMapped`, so it becomes `GlueInvF6`'s third conjunct
  `UnnamedMapped` (kept across `Mem.escape`).
* `ArgvSealed` is a **`Reach6` invariant**. The two class-step premises it
  feeds are proved in `GlueF6Argv` from `CorrWith`, `InF6`, `EntrySealedP p` and `NoWildAccess`
  (`RunHypF6`'s clause 3, `hrun.2.2.2.1`): `PtrOpStep6`'s `hAS` is `GlueF6Argv.argvSealedOpd_of_F6`
  (`ArgvSealedF6.argvSealed_opdF6`), and `callPuts6`'s `hargv` is `GlueF6Argv.putsArgv6_of_F6`
  (`ArgvSealedF6.argvSealed_reach6F6`'s second and third conjuncts). `OpDeepAids` and `ProvGe2` are
  already discharged there (`ArgvSealedCleanF6`). The entry premise `ArgvSealedF6.EntrySealedP p` (the
  initial state holds no `ArgvAid` pointer outside `argv`'s own) is
  `ArgvSealedF6.entrySealedP_of_F6` (from `GlobInitPtr6`, proved by
  `EntryF6PtrLow.globInitPtr6_of_F6`, which needs `CorrP`). `GlueF6Argv`'s two lemmas are
  consumed by `StepPartsF6.stepParts6_of_F6a`, which takes `EntrySealedP p` as its premise `hS0`;
  at the glue it is discharged by `entrySealedP_of_F6 hp (globInitPtr6_of_F6 hp hc)`, so it is not
  a premise of `equiv_F6_stmt` or of `StepParts6` and needs no separate part.
* `PtrFragCanon` comes from `MemF6.lock` (`PtrFragCanon.of_ptrBytes`).
* `hr` (`ptrtoint` to a width over 64 of an address outside `[0, 2^64)`) comes from `RunHypF6`'s
  clause 2: `StoreInRange p` is `¬ BadStoreRange ∧ ¬ BadPtrIntRange` at every `Reach6` position
  (a D-0045 variant). `PtrOpStep6` takes `PtrToIntRange6 p` as a premise or derives it from
  `(hrun.2.2.1 F x hR).2`.

**No `scalarParamsD6` premise**. No part reads it: F5's assembly used it in `inF5L_of_corrP`, while
at F6 `callDef6` admits aggregate arguments itself (`CallDefF6.argsOKrP_aggP`). So neither
`F6.equiv_F6_stmt`/`equiv_F6a_stmt` nor the assemblies below take it; every part's premises are its
own (`EntryOfF6`, `StepParts6`, ...), and none of them names it.

**Status:** `blockLockF6_of_parts`, the two E3 keys and `equiv_F6_of_parts`/`equiv_F6a_of_parts` are
proved from the parts. The two E3 keys are sorry-free: their axioms are `propext`,
`Classical.choice`, `Quot.sound`.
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
open Equiv.Corr (CorrWith CorrP FnWit VDef)
open Equiv.Whole.GlueF1 (SegV SegL entryV FunTable entryMainV)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc ArgcFileOk PadG)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6 (Entry6 initAns6 oracleOf6 Reach6 RunHypF6 AddrAdmissible VStep6 VSteps6 Rq6 Req6 OracleFrom6)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.GlueF6Step (StepF6 R_F6R)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.GlueF6

/-! ## The oracle parts -/

/-- **The setup's reads, `i32 main()`** (`F6OracleTick.tick_initModule6`):
`initModule` reads exactly `initAns6`'s count of oracle answers. -/
def TickInit6Stmt : Prop :=
  ∀ (m : Module) (f : FnId) (fn : Func), mainIdx m = some f → m.funcs[f]? = some fn →
    fn.ty = ⟨[], .int 32, false⟩ → ∀ (env : FusedS) (o : Orc) (s1 : St) (l : List Event),
    (letI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } = .ret l (.ok (), s1) →
    FVM.HasTicks.tick s1 .int = (initAns6 m env).length

/-- **The setup's reads, `i32 main(i32, ptr)`** (`F6OracleTick.tick_mainSetup6`):
`initModule` and `argv`'s two blocks. -/
def TickSetup6Stmt : Prop :=
  ∀ (m : Module) (f : FnId) (fn : Func), mainIdx m = some f → m.funcs[f]? = some fn →
    fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ → ∀ (file : String) (env : FusedS) (o : Orc) (sL : St)
    (l : List Event) (ct : CallTarget),
    (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init = .ret l (.ok ct, sL) →
    FVM.HasTicks.tick sL .int = (initAns6 m env).length

/-- **The witness oracle is `LibOk`** (`F6OracleGenv.libOk_oracleOf6'`, its
`HeadsEval6` premise by `F6Heads.headsEval6_of_InF6`). -/
def LibOk6Stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String), Equiv.Fragment.InF6 p →
    AddrAdmissible p → LibOk m file (oracleOf6 p m file)

/-! ## The entry parts (`EntryF5` at F6) -/

/-- **`@main` and its case, F6** (`EntryF5.entry_of_F5` at F6, plus an `Entry6` witness, which F5
built inline from `entry_main0_F5`'s conclusions). -/
def EntryOfF6 (p : Equiv.Fragment.Prog) (m : Module) : Prop :=
  (∃ e, Entry6 p e) ∧
  ∃ (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func),
    (Equiv.Corr.lower p).m_definitions[f]? = some df ∧ df ∈ (Equiv.Corr.lower p).m_definitions ∧
    (((Equiv.Corr.lower p).m_declarations ++ (Equiv.Corr.lower p).m_definitions.map df_prototype).map
      dc_name ++ (Equiv.Corr.lower p).m_globals.map (·.g_ident)).Nodup ∧
    dc_name (df_prototype df) = Name (string.ofString "main") ∧
    cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true ∧
    (dc_param_attrs (df_prototype df)).1 = [] ∧
    (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true ∧
    (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true ∧
    mainIdx m = some f ∧ m.funcs[f]? = some fn ∧ m.kernels = [] ∧
    (∃ b0, RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) ∧
    ((df_args df = [] ∧ fn.ty = ⟨[], .int 32, false⟩ ∧ entryOK m fn [] {} = true) ∨
     ((df_args df).length = 2 ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ ∧
      fn.paramAttrs.all (· == {}) = true ∧
      m.funcs.toList.all (fun g => !g.attrs.norecurse) = true ∧
      (fn.attrs.meet {}).speculatable = false ∧
      (fn.attrs.meet {}).mem.argKinds = false))

/-- An oracle that starts with `initAns6 m s0` (`oracleOf6`'s first answers,
`F6Oracle.oracleFrom6_oracleOf6`'s second conjunct). -/
def StartsInit6 (m : Module) (s0 : FusedS) (o : Orc) : Prop :=
  ∀ j (hj : j < (initAns6 m s0).length), o.int j = (initAns6 m s0)[j]

/-- **The entry, `i32 main()`, F6** (`EntryF5.entry_main0_F5` at F6): at an `Entry6` witness
`e = (F, fv, a, s0, x0)` and an oracle starting with `initAns6 m s0`, LLVM2Lean's `initModule`
returns `s1`, `x0` is `mainPos0`, and every premise of `GlueF6Step.R_F6_main_entry0` but the oracle
holds. `Ad` is the entry's address agreement in the `MemF6` conjunct (default `AddrAgreeNoArgv`;
pass it by name; the relocation route adds its entry-map facts there). Unlike F5's, the oracle is
not `Orc.zero`: `AddrAgree` needs the globals at Vellvm's addresses, which are `initAns6`'s answers.
assembly's `hE0`/`hEA`/`hOf` take `AddrAdmissible p` (`RunHypF6`'s clause 1, `hrun.2.1`): LLVM2Lean
places a global at Vellvm's address only where `BadPlaceInit` fails
(`RelF6Entry.initModule_places`), so `MemF6.addr` at entry needs it. The `UnnamedOk6` conjunct
(`hUO`) is the entry lemma; the `MemPtrsLive6` conjunct (`hMP`) is `memPtrsLive6_entry0_stmt`. -/
def EntryMain0F6 (p : Equiv.Fragment.Prog) (m : Module)
    (Ad : PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv) : Prop :=
  ∀ (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func),
    (Equiv.Corr.lower p).m_definitions[f]? = some df → m.funcs[f]? = some fn → mainIdx m = some f →
    RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0 →
    df_args df = [] → fn.ty = ⟨[], .int 32, false⟩ →
    ∀ e, Entry6 p e → ∀ o : Orc, StartsInit6 m e.2.2.2.1 o →
    let F := e.1; let s0 := e.2.2.2.1
    ∃ (σ1 σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
      (μ0 : MemMap),
      e.2.2.2.2 = mainPos0 df b0 s0 σ2 va ∧
      lookup_defn e.2.1 F = some (denote_function df) ∧
      Vellvm.Semantics.Attributes.check_callee e.2.1 = Vellvm.Semantics.EOU.raise_ret () ∧
      e.2.2.1 = mainArgs (Z.ofInt 8, some [N.ofNat 1]) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca mainVaT 1 none))
        (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) =
          Ret (σ1, DVALUE_Base (DVALUE_Pointer va)) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store mainVaT
        (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg mainVaT (List.map Prod.snd e.2.2.1)))) σ1 =
          Ret (σ2, ()) ∧
      (letI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } = .ret [] (.ok (), s1) ∧
      FunTable (Equiv.Corr.lower p) F s0.2.2 ∧
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = [] ∧
      s1.atexit.handlers = [] ∧ s1.active = [] ∧ s1.acts = [] ∧
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' ∧
      MemF6 μ0 σ2 s1.mem.pushFrame false Ad ∧ s1.accessFree = true ∧
      Equiv.Ops.MemInvInitMain.NoStack s1.mem ∧ Equiv.Ops.NoHeap s1.mem ∧ PadG μ0 s1.mem ∧
      LibTable (Equiv.Corr.lower p) F s0.2.2 ∧ GlobalsInv μ0 (Equiv.Corr.lower p) s0.2.2 s1 ∧
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 ∧
      GlueF4.GlobalsLogInv μ0 (Equiv.Corr.lower p) s0.2.2 s1.mem ∧
      GlueF4.MemInLogG (Equiv.Corr.lower p) (mainPos0 df b0 s0 σ2 va) ∧
      GlueF4.ConstGlobals μ0 (Equiv.Corr.lower p) s0.2.2 s1.mem ∧
      GlueF6Step.UnnamedOk6 (Equiv.Corr.lower p) μ0 s0 s1.mem ∧
      Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem ∧
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
      MemPtrsF6Defs.MemPtrsLive6 μ0 (mainPos0 df b0 s0 σ2 va) s1.mem

/-- **The entry, `i32 main(i32, ptr)`, F6** (`EntryF5.entry_main_argc_F5` at F6): as
`EntryMain0F6`, with `mainSetupL` (`initModule`, then `argv`'s two blocks at `argvLow`) and every
premise of `GlueF6Step.R_F6_entry_argc` but the oracle. `MemF6.addr` excludes `argv`'s aids
(`ArgvAid`). `UnnamedOk6` and `MemPtrsLive6` are as in `EntryMain0F6`. -/
def EntryArgcF6 (p : Equiv.Fragment.Prog) (m : Module) (file : String)
    (Ad : PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv) : Prop :=
  ∀ (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func),
    (Equiv.Corr.lower p).m_definitions[f]? = some df → m.funcs[f]? = some fn → mainIdx m = some f →
    file = "todo" →
    RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0 →
    (df_args df).length = 2 → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    ∀ e, Entry6 p e → ∀ o : Orc, StartsInit6 m e.2.2.2.1 o →
    let F := e.1; let s0 := e.2.2.2.1; let pv : ptr := (Z.ofInt 8, some [N.ofNat 1])
    ∃ (pl : Ptr) (s1 : St) (μ0 : MemMap),
      e.2.2.2.2 = mainPosArgc df b0 s0 pv ∧
      lookup_defn e.2.1 F = some (denote_function df) ∧
      Vellvm.Semantics.Attributes.check_callee e.2.1 = Vellvm.Semantics.EOU.raise_ret () ∧
      e.2.2.1 = mainArgs pv ∧
      (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
        .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) ∧
      FunTable (Equiv.Corr.lower p) F s0.2.2 ∧
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = [] ∧
      s1.atexit.handlers = [] ∧ s1.active = [] ∧ s1.acts = [] ∧ (s1.mem.meta? pl.blk).isSome = true ∧
      (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) ∧
      (∀ k, s1.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
      pl.tags = [] ∧
      MemF6 μ0 s0.1 s1.mem false Ad ∧ s1.accessFree = true ∧
      Equiv.Ops.MemInvInitMain.NoStack s1.mem ∧ Equiv.Ops.NoHeap s1.mem ∧ PadG μ0 s1.mem ∧
      (∀ o, μ0.pad pl.blk o = false) ∧ PtrRel μ0.ι pv (.val pl) ∧
      LibTable (Equiv.Corr.lower p) F s0.2.2 ∧ GlobalsInv μ0 (Equiv.Corr.lower p) s0.2.2 s1 ∧
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 ∧
      GlueF4.GlobalsLogInv μ0 (Equiv.Corr.lower p) s0.2.2 s1.mem ∧
      GlueF4.MemInLogG (Equiv.Corr.lower p) (mainPosArgc df b0 s0 pv) ∧
      GlueF4.ConstGlobals μ0 (Equiv.Corr.lower p) s0.2.2 s1.mem ∧
      GlueF6Step.UnnamedOk6 (Equiv.Corr.lower p) μ0 s0 s1.mem ∧
      Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem ∧
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
      MemPtrsF6Defs.MemPtrsLive6 μ0 (mainPosArgc df b0 s0 pv) s1.mem

/-! ## The block lock from its parts -/

/-- **The block lock, F6**: `R_F6R` is closed under `StepF6` at every oracle that never answers `1`
(the conclusion of `RelF6Lock.blockLockF6_of_steps`, for all `F`, `genv`, `o`). `wild` is
`R_F6R`'s (default `false`, F6a; full F6's lock is at `true`). `Rq` is the request
map of `R_F6R`'s oracle invariant and of `StepF6`'s `logK` (default `Rq6`; pass it by name).
`Ad` is `R_F6R`'s and `StepF6`'s address agreement
(default `AddrAgreeNoArgv`) and `Bx F` is `StepF6`'s excuse predicate at the table `F` (default
`Bad6 (lower p) F`). Order `wild, Rq, Ad, Bx`, all
passed by name. -/
def BlockLock6 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (wild : Bool := false)
    (Rq : VPos → List Req6 := Rq6) (Ad : PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : FTab → VPos → Prop := fun F => GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  ∀ (F : FTab) (genv : rmap dvalue) (o : Orc), (∀ n, o.int n ≠ 1) →
    ∀ μ x cv cl, R_F6R p ws m F genv o μ x cv cl wild (Rq := Rq) (Ad := Ad) →
      StepF6 F m o (Equiv.Corr.lower p)
        (fun μ x cv cl => R_F6R p ws m F genv o μ x cv cl wild (Rq := Rq) (Ad := Ad))
        μ x cv cl wild (Rq := Rq) (Ad := Ad) (Bx := Bx F)

/-- **The block lock at one table `F`**: `BlockLock6`'s body at a fixed `F`, for every `genv` and
oracle that never answers `1`.
Same parameters as `BlockLock6` (order `wild, Rq, Ad, Bx`, passed by name), with `F` after `m`.
`BlockLock6 = ∀ F, BlockLock6At … F` (`blockLock6_iff_at`, by `Iff.rfl`). A glue that runs from one
entry reads the lock only at that entry's table, so it can take `BlockLock6At` there (`F0 p`, the
chosen entry's table) instead of `BlockLock6`. -/
def BlockLock6At (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab)
    (wild : Bool := false) (Rq : VPos → List Req6 := Rq6) (Ad : PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : FTab → VPos → Prop := fun F => GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  ∀ (genv : rmap dvalue) (o : Orc), (∀ n, o.int n ≠ 1) →
    ∀ μ x cv cl, R_F6R p ws m F genv o μ x cv cl wild (Rq := Rq) (Ad := Ad) →
      StepF6 F m o (Equiv.Corr.lower p)
        (fun μ x cv cl => R_F6R p ws m F genv o μ x cv cl wild (Rq := Rq) (Ad := Ad))
        μ x cv cl wild (Rq := Rq) (Ad := Ad) (Bx := Bx F)

/-- **`BlockLock6` is `BlockLock6At` at every table** (definitional). -/
theorem blockLock6_iff_at {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module} {wild : Bool}
    {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop} {Bx : FTab → VPos → Prop} :
    BlockLock6 p ws m wild (Rq := Rq) (Ad := Ad) (Bx := Bx) ↔
      ∀ F, BlockLock6At p ws m F wild (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  Iff.rfl

/-- `BlockLock6` gives `BlockLock6At` at any table. -/
theorem BlockLock6.at {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module} {wild : Bool}
    {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop} {Bx : FTab → VPos → Prop}
    (h : BlockLock6 p ws m wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) (F : FTab) :
    BlockLock6At p ws m F wild (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  h F

/-- **The step parts, F6**: the per-class code steps (`WalkStepF6`) and the call steps
(`CallStepF6`), at every `F`, `genv` and oracle that never answers `1`. Owners in the module
docstring. The terminator step is proved (`TermStepF6.termStep6`) and is not a field; its one named
premise, the returned value's `RetProd6`, is (`retProd`). -/
structure StepParts6 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) : Prop where
  op : ∀ F genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.OpStep6 p ws m F genv o
  ptrOp : ∀ F genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.PtrOpStep6 p ws m F genv o
  alloca : ∀ F genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.AllocaStep6 p ws m F genv o
  load : ∀ F genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.LoadStep6 p ws m F genv o
  store : ∀ F genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.StoreStep6 p ws m F genv o
  memIntr : ∀ F genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.MemIntrStep6 p ws m F genv o
  otherIntr : ∀ F genv o, (∀ n, o.int n ≠ 1) → WalkStepF6.OtherIntrStep6 p ws m F genv o
  callDef : ∀ F genv o, (∀ n, o.int n ≠ 1) → CallStepF6.CallDef6 p ws m F genv o
  callPuts : ∀ F genv o, (∀ n, o.int n ≠ 1) → CallStepF6.CallPuts6 p ws m F genv o
  callPutchar : ∀ F genv o, (∀ n, o.int n ≠ 1) → CallStepF6.CallPutchar6 p ws m F genv o
  retProd : ∀ F genv o, (∀ n, o.int n ≠ 1) → TermStepF6.RetProd6 p ws m F genv o

/-- **The block lock from its parts** (the named premise `hS : StepParts6`, assembled):
`RelF6Lock.blockLockF6_of_steps` with `WalkStepF6.walk_step6`, `CallStepF6.callStep6` and
`TermStepF6.termStep6`. -/
theorem blockLockF6_of_parts (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) (hS : StepParts6 p ws m) :
    BlockLock6 p ws m := fun F genv o hLO =>
  RelF6Lock.blockLockF6_of_steps p ws m F genv o hC
    (WalkStepF6.walk_step6 p ws m F genv o (hS.op F genv o hLO) (hS.ptrOp F genv o hLO)
      (hS.alloca F genv o hLO) (hS.load F genv o hLO) (hS.store F genv o hLO)
      (WalkStepF6.intrStep6_of_split p ws m F genv o (hS.memIntr F genv o hLO)
        (hS.otherIntr F genv o hLO)))
    (CallStepF6.callStep6 p ws m F genv o hp (hS.callDef F genv o hLO) (hS.callPuts F genv o hLO)
      (hS.callPutchar F genv o hLO))
    (TermStepF6.termStep6 p ws m F genv o hC hp (hS.retProd F genv o hLO))

/-! ## Changing the address agreement of the block relation

`RelF6AdCarry.MemF6.mapAd` lifted through `AtBlockF6`/`MidBlockF6` (their `MemF6` conjunct) to
`R_F6`/`R_F6R`: an `R_F6` pair moved to any `Ad'` that its `Ad` implies. (The keys below map the entry's
`MemF6` instead, `MemF6.mapAd hAd0`, before building the entry pair at `Ad`.) -/

section MapAd
open RelF6 (AtBlockF6 MidBlockF6 R_F6)
variable {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
  {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
  {Tr : Nat → Prop} {inv : Env → Mem → Prop} {x? : Option VPos} {wild : Bool}
  {Ad Ad' : PtrMap → Mem → Prop}

/-- `AtBlockF6`'s `MemF6` conjunct along an implication of address agreements. -/
theorem atBlockF6_mapAd (hA : ∀ ι mem, Ad ι mem → Ad' ι mem)
    (h : AtBlockF6 q μ m o genv w d dead cv cl Tr inv x? wild Ad) :
    AtBlockF6 q μ m o genv w d dead cv cl Tr inv x? wild Ad' := by
  obtain ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, hU, ht⟩ := h
  exact ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, { h10 with addr := hA _ _ h10.addr },
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, hU, ht⟩

/-- `MidBlockF6`'s `MemF6` conjunct along an implication of address agreements. -/
theorem midBlockF6_mapAd (hA : ∀ ι mem, Ad ι mem → Ad' ι mem)
    (h : MidBlockF6 q μ F m o genv w d dead cv cl Tr inv x? wild Ad) :
    MidBlockF6 q μ F m o genv w d dead cv cl Tr inv x? wild Ad' := by
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hU, ht⟩ := h
  exact ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    { h12 with addr := hA _ _ h12.addr }, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hU, ht⟩

/-- **`R_F6` along an implication of address agreements** (every other conjunct unchanged). -/
theorem r_F6_mapAd {ws : List FnWit} {x : VPos} {Rq : VPos → List Req6}
    (hA : ∀ ι mem, Ad ι mem → Ad' ι mem) (h : R_F6 q ws m F genv o μ x cv cl wild Rq Ad) :
    R_F6 q ws m F genv o μ x cv cl wild Rq Ad' := by
  obtain ⟨hS, d, w, hH, hG, hGL, hLib, hA'⟩ := h
  refine ⟨hS, d, w, hH, hG, hGL, hLib, hA'.imp (fun hA0 => ?_) (fun hM0 => ?_)⟩
  · obtain ⟨lb, ρ, s, ⟨b, vb, sc0, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      h17, h18, h19, h20, h21, hU, ht⟩, ho⟩ := hA0
    exact ⟨lb, ρ, s, ⟨b, vb, sc0, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9, { h10 with addr := hA _ _ h10.addr },
      h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, hU, ht⟩, ho⟩
  · obtain ⟨lb, isp, ρ, s, ⟨b, vb, sc0, pre, rest, isr, st, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hU, ht⟩, ho⟩ := hM0
    exact ⟨lb, isp, ρ, s, ⟨b, vb, sc0, pre, rest, isr, st, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      { h12 with addr := hA _ _ h12.addr }, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hU, ht⟩, ho⟩

end MapAd

/-! ## The E3 keys (`GlueF5E3`'s, at F6) -/

open Equiv.Whole.GlueF4 Equiv.Whole.EndsF6 Equiv.Whole.EndsF6.G3 in
open Equiv.Whole.GlueF1 (tv restL) in
/-- **The observation part, `i32 main()`, F6, at any request map and oracle**
`e3_main0_F6_key`'s proof from the chosen entry on,
with the oracle facts as hypotheses: an entry `e` (`he`), an oracle `o` starting with
`initAns6 m e.s0` (`hstart`) that answers the run from `e.x0` at the request map `Rq` (`hOF`), the
library premise at `o` (`hLib`), the lock at `Rq` (`hBL`), and no `Bad6` along the run (`hNB`,
`RunHypF6`'s clauses through `runHypF6_not_bad6`). The entry pair is `RelF6EntryProof.R_F6_main_entry0`
at `Rq` and `Ad`: the entry gives `MemF6` at `Ad0` (`hEnt : EntryMain0F6 p m (Ad := Ad0)`), moved to `Ad`
by `hAd0 : ∀ ι mem, Ad0 ι mem → Ad ι mem`, and `Ad` carries along the run (`[AdCarry Ad E New]`).
`e3_main0_F6_key` is this at `Rq6` and `oracleOf6 p m file`, with `Ad0 = Ad = AddrAgreeNoArgv`. -/
theorem e3_main0_F6_key_gen {Rq : VPos → List Req6} {Ad Ad0 : PtrMap → Mem → Prop} {E : N → Prop}
    {New : N → Z → BlockMeta → Prop} [RelF6.AdCarry Ad E New] {Bx : FTab → VPos → Prop}
    (ι : PtrMap) (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (file : String) (hp : Equiv.Fragment.InF6 p) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hNB : ∀ F x, Reach6 p F x → ¬ Bx F x)
    (hNG : ∀ F x cv, Reach6 p F x → ¬ RunHypF3.ExcusedVG (VSteps6 (Equiv.Corr.lower p) F) F x cv)
    (hAd0 : ∀ ι mem, Ad0 ι mem → Ad ι mem)
    (e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos) (he : Entry6 p e) (o : Orc)
    (hstart : StartsInit6 m e.2.2.2.1 o)
    (hOF : OracleFrom6 (VStep6 (Equiv.Corr.lower p) e.1) Rq o e.2.2.2.2 (initAns6 m e.2.2.2.1).length)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : (Equiv.Corr.lower p).m_definitions[f]? = some df) (hmi : mainIdx m = some f)
    (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) (hok : entryOK m fn [] {} = true)
    (hEnt : EntryMain0F6 p m (Ad := Ad0)) (hTick : TickInit6Stmt) (hLib : LibOk m file o)
    {wild : Bool} (hBL : BlockLock6At p ws m e.1 wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f (pure []) o)) := by
  letI : Who := Who.main
  obtain ⟨F, fv, pa, s0, x0⟩ := e
  obtain ⟨σ1, σ2, va, f', s1, μ0, hx0, hfv, hchk, hpa', hal, hst, hi, hFT, hfs0, hls0, hh1, ha1, hac1,
    hf', hM, hAF, hNS, hNH, hPG, hLT, hGI, hGL, hLogI, hMLG, hCG, hUO, hBK, hpadF, hMP⟩ :=
    hEnt df b0 f fn hdf hf hmi hb0 hargs hty _ he o hstart
  obtain ⟨h1, hVE, hpin4, hgenv, hap, hP4⟩ := he
  simp only at hx0 hfv hchk hpa' h1 hVE hpin4 hgenv hap hP4 hOF hFT hLT hGI hGL hLogI hMLG hCG hfs0 hls0
  subst hx0 hpa'
  have hT1 := hTick m f fn hmi hf hty s0 o s1 [] hi
  rw [← hT1] at hOF
  have hReach : Reach6 p F (mainPos0 df b0 s0 σ2 va) := ⟨fv, _, s0, _, h1, hVE, .refl _, hpin4, hgenv, hap, hP4⟩
  obtain ⟨n0, hR0⟩ := RelF6EntryProof.R_F6_main_entry0 (Rq := Rq) (Ad := Ad) p ws m hC hp df b0 f fn hdf hf hb0 hargs hty
    o F s0 σ2 va f' s1 μ0 hFT ha1 hf' (RelF6.MemF6.mapAd hM hAd0) hAF hNS hNH hPG hLT hGI hGL hLogI hMLG hCG hUO hBK hpadF hac1 hMP hOF
    (RelF4.os_of_run (keepsOs_initModule m) hi rfl)
  have hRs := hBL s0.2.2 o hLib.1
  let pa : ptr := (Z.ofInt 8, some [N.ofNat 1])
  have hcomb : combine_lists_varargs (df_args df) (mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by rw [hargs]; rfl
  let cvM := entryMainV df b0 s0 σ2 va
  let x0 := mainPos0 df b0 s0 σ2 va
  let r0 := bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK
  let K := retK df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) Ret
  have hK := Run_function_va_enter' r0 df CC_Ccc (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 [] (mainArgs pa)
    σ1 σ2 va hcc hpa hcomb hal hst Ret
  let clM := entryL4 m o f fn [] s1 n0
  have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0 =
      VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa))) Ret) s0 := by
    rw [bind_ret_r]; rfl
  have h1' := h1
  rw [he, mcfg_ctx_internal _ _ _ _ _ _ hfv, bind_bind, hchk] at h1'
  simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l] at h1'
  have h0 : TauTo (Equiv.Whole.runV p) (ITree.bind (tv F cvM K) mainK) := by
    refine (h1'.trans hK).trans (.of_eq ?_)
    simp only [r0, bindRunner, VRunner, tv, cvM, entryMainV, Equiv.Whole.GlueF1.cfg_eq,
      Equiv.Whole.GlueF1.ocfg_some_eq _ _ _ _ _ hb0, bind_bind]
    rfl
  have hnr : NorecOK m f s1 := NorecOK.of_not_mem (by simp [ha1])
  have hcall : (Module.call {} m ⟨.fn f, [], [], {}⟩).run o s1 = restL m o clM :=
    (Equiv.Whole.GlueF1.callL_eq m o n0 hf (Equiv.Sim.L.entryOKa_of_entryOK hok) hnr).trans
      (restL_entryL4 m o f fn [] s1 n0).symm
  by_cases hE6 : ∃ res, EndsF6 (Equiv.Corr.lower p) F m o wild Ad μ0 x0 cvM clM res (Rq := Rq)
  · obtain ⟨res, hE⟩ := hE6
    cases res with
    | ret v w st' s' μ' y wo =>
      obtain ⟨hV, ⟨⟨fm, hfm⟩, hls⟩, -, ⟨l, hL, hEv⟩, hFB, -, hval, -⟩ := EndsF6.sem hE
      refine ⟨.fin wo (.ret v), ?_, ?_⟩
      · rw [ObsV_TauTo h0]
        have hu : ObsV (ITree.bind (VRun (mcfg_ctx F) (K (.inr v)) st') mainK) (.fin {} (.ret v)) := by
          refine (ObsV_TauTo (TauTo.bind_left (Run_retK (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) df
            (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 st' v fm hra hfa hfm hls Ret) mainK) _ _).mpr ?_
          show ObsV (ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK) _
          rw [VRun_ret, bind_ret_l]
          simp only [mainK, ITree.pure_eq, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics,
            interp_ret, interp_state_ret, ObsV_Ret, and_self]
        have h := ObsV_OutTo (OutTo.bind_left (hV K) mainK) hu
        rwa [Out.append_empty'] at h
      · have hh : s'.atexit.handlers = [] := by rw [hFB.2.2.1]; exact hh1
        rw [Glue.runL_nil, Equiv.Sim.L.runAt_of_call hi (hcall.trans hL) hh]
        simp only [Equiv.ObsL, List.nil_append, hEv, L.finish, Agree, End.Agree]
        exact ⟨trivial, RetRel_indep μ'.ι ι v w hval⟩
    | ub msg msg' s' wo =>
      obtain ⟨hV, l, hL, hEv⟩ := EndsF6.sem hE
      refine ⟨.fin wo .ub, ?_, ?_⟩
      · rw [ObsV_TauTo h0]
        have hu : ObsV (ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK) (.fin {} .ub) := by
          have : ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK = raiseUB msg :=
            bind_void _ _
          rw [this]; exact ObsV_raiseUB msg
        have h := ObsV_OutTo (OutTo.bind_left (hV K) mainK) hu
        rwa [Out.append_empty'] at h
      · rw [Glue.runL_nil, Glue.runAt_of_call_err hi (hcall.trans hL)]
        simp only [Equiv.ObsL, List.nil_append, hEv, L.finish, Agree, End.Agree, and_self]
  · let P := Reach6 p F
    have hPs : ∀ {a b}, P a → VSteps6 (Equiv.Corr.lower p) F a b → P b :=
      fun ha hab => F6Mutations.Reach6.steps ha hab
    have hPxB : ∀ {a} (cv : SegV), P a → ¬ GlueF6Step.ExcusedV6 (Equiv.Corr.lower p) F a cv (Bx F) :=
      fun cv ha => GlueF6Bx.not_excusedV6_of_reach (hNB F) ha cv
    have hPxG : ∀ {a} (cv : SegV), P a →
        ¬ RunHypF3.ExcusedVG (VSteps6 (Equiv.Corr.lower p) F) F a cv :=
      fun cv ha => hNG F _ cv ha
    have hN0 : NoEndF6 (Equiv.Corr.lower p) F m o wild Ad
        (fun μ x cv cl => R_F6R p ws m F s0.2.2 o μ x cv cl wild (Rq := Rq) (Ad := Ad)) P μ0 x0 cvM clM (Rq := Rq) :=
      ⟨⟨hR0.toWild wild, hReach⟩, hReach, hE6⟩
    obtain ⟨d, hd, hdok, hdV⟩ := GlueF6Bx.G3.noEndF6_div_bx hRs hPs hPxB hPxG (libOk_not_excusedL4 hLib) hN0
    obtain ⟨c, hc, hlim⟩ := hdV K mainK
    obtain ⟨c', hc', hc'ok, hlim'⟩ := ObsV_TauTo_div h0 hc
    refine ⟨.div c', hc', ?_⟩
    rw [Glue.runL_nil, runAt_of_call_divS hi (hcall.trans hd)]
    exact ⟨hc'ok, hdok, fun b => (hlim' b).trans (hlim b)⟩

open Equiv.Whole.GlueF4 Equiv.Whole.EndsF6 Equiv.Whole.EndsF6.G3 in
open Equiv.Whole.GlueF1 (tv restL) in
/-- **The observation part, `i32 main()`** (`GlueF5E3.e3_main0_F5_key`): Vellvm's run of
`p` shows an observation that agrees with LLVM2Lean's run at the witness oracle `oracleOf6 p m file`.

Proof: `F6Oracle.oracleFrom6_oracleOf6 hp m file hE` gives the chosen entry `e`,
`StartsInit6` and `OracleFrom6 … e.x0 (initAns6 m s0).length`; `hEnt` runs `initModule` at the
oracle to `s1` and gives the entry premises; `hTick` turns the counter into `tick s1 .int`;
`GlueF6Step.R_F6_main_entry0` gives the entry pair, `hBL` (with `hLib.1`) the lock, and `Reach6` at
`x0` is `e`'s own (`VSteps6.refl`). Then `GlueF5E3`'s end/no-end split, over `EndsF6`/`NoEndF6`
(`EndsF5`'s at `StepF6`/`RetK6`/`ExcusedV6`), with `runHypF6_not_bad6` for the excused alternatives. -/
theorem e3_main0_F6_key (ι : PtrMap) (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (file : String) (hp : Equiv.Fragment.InF6 p) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hrun : RunHypF6 p) (hE : ∃ e, Entry6 p e)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : (Equiv.Corr.lower p).m_definitions[f]? = some df) (hmi : mainIdx m = some f)
    (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) (hok : entryOK m fn [] {} = true)
    (hEnt : EntryMain0F6 p m) (hTick : TickInit6Stmt) (hLib : LibOk m file (oracleOf6 p m file))
    {wild : Bool} (hBL : BlockLock6 p ws m wild) :
    ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f (pure []) (oracleOf6 p m file))) := by
  obtain ⟨e, he, hstart, hOF⟩ := F6.oracleFrom6_oracleOf6 hp m file hE
  exact e3_main0_F6_key_gen ι p ws m file hp hC (fun _ _ hx => GlueF6Step.runHypF6_not_bad6 hrun hx)
    (fun _ _ cv hx => GlueF6Bx.not_excusedVG_of_runHypF6X ((F6.runHypF6_iff_X p).1 hrun) hx cv)
    (fun _ _ h => h) e he _ hstart hOF df b0 f fn hdf hmi hf hb0 hcc hra hpa hfa hargs hty hok hEnt hTick hLib (hBL.at e.1)

open Equiv.Whole.GlueF4 Equiv.Whole.EndsF6 Equiv.Whole.EndsF6.G3 in
open Equiv.Whole.GlueF1 (tv restL callee_enter runBM_run_eq) in
/-- **The observation part, `i32 main(i32, ptr)`, F6, at any request map and oracle**
`e3_main0_F6_key_gen`'s generalisation of
`e3_main_argc_F6_key`, with `RelF6EntryProof.R_F6_entry_argc` at `Rq`. `e3_main_argc_F6_key` is this
at `Rq6` and `oracleOf6 p m file`. -/
theorem e3_main_argc_F6_key_gen {Rq : VPos → List Req6} {Ad Ad0 : PtrMap → Mem → Prop} {E : N → Prop}
    {New : N → Z → BlockMeta → Prop} [RelF6.AdCarry Ad E New] {Bx : FTab → VPos → Prop}
    (ι : PtrMap) (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (file : String) (hp : Equiv.Fragment.InF6 p) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hNB : ∀ F x, Reach6 p F x → ¬ Bx F x)
    (hNG : ∀ F x cv, Reach6 p F x → ¬ RunHypF3.ExcusedVG (VSteps6 (Equiv.Corr.lower p) F) F x cv)
    (hAd0 : ∀ ι mem, Ad0 ι mem → Ad ι mem)
    (e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos) (he : Entry6 p e) (o : Orc)
    (hstart : StartsInit6 m e.2.2.2.1 o)
    (hOF : OracleFrom6 (VStep6 (Equiv.Corr.lower p) e.1) Rq o e.2.2.2.2 (initAns6 m e.2.2.2.1).length)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : (Equiv.Corr.lower p).m_definitions[f]? = some df) (hmi : mainIdx m = some f)
    (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (_hfile : FileOk file) (hargv : file = "todo")
    (hlpa : fn.paramAttrs.all (· == {}) = true)
    (hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true)
    (hsp : (fn.attrs.meet {}).speculatable = false)
    (hmem : (fn.attrs.meet {}).mem.argKinds = false)
    (hEnt : EntryArgcF6 p m file (Ad := Ad0)) (hTick : TickSetup6Stmt) (hLib : LibOk m file o)
    {wild : Bool} (hBL : BlockLock6At p ws m e.1 wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV
      (ObsL (runL m f (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file])
        o)) := by
  letI : Who := Who.main
  obtain ⟨F, fv, pa, s0, x0⟩ := e
  obtain ⟨pl, s1, μ0, hx0, hfv, hchk, hpa', hs1, hFT, hfs0, hls0, hh1, ha1, hac1, hm1, hkind, hlive, htg,
    hM, hAF, hNS, hNH, hPG, hpad, hpr, hLT, hGI, hGL, hLogI, hMLG, hCG, hUO, hBK, hpadF, hMP⟩ :=
    hEnt df b0 f fn hdf hf hmi hargv hb0 hlen hty _ he o hstart
  obtain ⟨h1, hVE, hpin4, hgenv, hap, hP4⟩ := he
  simp only at hx0 hfv hchk hpa' h1 hVE hpin4 hgenv hap hP4 hOF hFT hLT hGI hGL hLogI hMLG hCG hfs0 hls0
  subst hx0 hpa'
  have hT1 := hTick m f fn hmi hf hty file s0 o s1 [] _ hs1
  rw [← hT1] at hOF
  let pa : ptr := (Z.ofInt 8, some [N.ofNat 1])
  have hReach : Reach6 p F (mainPosArgc df b0 s0 pa) :=
    ⟨fv, _, s0, _, h1, hVE, .refl _, hpin4, hgenv, hap, hP4⟩
  obtain ⟨n0, hR0⟩ := RelF6EntryProof.R_F6_entry_argc (Rq := Rq) (Ad := Ad) p ws m hC hp df b0 f fn hdf hf hb0 hlen hty hn o F s0 pa pl
    s1 μ0 hFT hfs0 hls0 hh1 ha1 hac1 hm1 hkind hlive ⟨_, _, rfl⟩ htg (RelF6.MemF6.mapAd hM hAd0) hAF hNS hNH hPG hpad hpr hLT hGI hGL
    hLogI hMLG hCG hUO hBK hpadF hMP hOF
    (RelF4.os_of_run (RelF6EntryProof.keepsOs_mainSetupL m f file) hs1 rfl)
  have hRs := hBL s0.2.2 o hLib.1
  let cvM := entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0
  let x0 := mainPosArgc df b0 s0 pa
  let clM := entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n0
  let K := retK df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) Ret
  have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0 =
      VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa))) Ret) s0 := by
    rw [bind_ret_r]; rfl
  have h1' := h1
  rw [he] at h1'
  have h0 : TauTo (Equiv.Whole.runV p) (ITree.bind (tv F cvM K) mainK) :=
    h1'.trans (TauTo.bind_left (callee_enter F (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa) s0
      df b0 hfv hchk hcc hpa (by simp [mainArgs, hlen]) hb0 Ret) mainK)
  have hcall : (Module.call {} m ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩).run o s1 =
      restL m o clM :=
    ((Equiv.Sim.L.run_call_main_argv hf hty hlpa hnr hsp hmem ha1 (by simp [FrameRoom]) hm1).trans
      (runBM_run_eq m o f fn _ _)).trans (restL_entryL4 m o f fn _ s1 n0).symm
  by_cases hE6 : ∃ res, EndsF6 (Equiv.Corr.lower p) F m o wild Ad μ0 x0 cvM clM res (Rq := Rq)
  · obtain ⟨res, hE⟩ := hE6
    cases res with
    | ret v w st' s' μ' y wo =>
      obtain ⟨hV, ⟨⟨fm, hfm⟩, hls⟩, -, ⟨l, hL, hEv⟩, hFB, -, hval, -⟩ := EndsF6.sem hE
      refine ⟨.fin wo (.ret v), ?_, ?_⟩
      · rw [ObsV_TauTo h0]
        have hu : ObsV (ITree.bind (VRun (mcfg_ctx F) (K (.inr v)) st') mainK) (.fin {} (.ret v)) := by
          refine (ObsV_TauTo (TauTo.bind_left (Run_retK (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) df
            (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 st' v fm hra hfa hfm hls Ret) mainK) _ _).mpr ?_
          show ObsV (ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK) _
          rw [VRun_ret, bind_ret_l]
          simp only [mainK, ITree.pure_eq, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics,
            interp_ret, interp_state_ret, ObsV_Ret, and_self]
        have h := ObsV_OutTo (OutTo.bind_left (hV K) mainK) hu
        rwa [Out.append_empty'] at h
      · have hh : s'.atexit.handlers = [] := by rw [hFB.2.2.1]; exact hh1
        rw [Glue.runL_argv, Equiv.Sim.L.runMainL_of_call hs1 (hcall.trans hL) hh]
        simp only [Equiv.ObsL, hEv, L.finish, Agree, End.Agree]
        exact ⟨trivial, RetRel_indep μ'.ι ι v w hval⟩
    | ub msg msg' s' wo =>
      obtain ⟨hV, l, hL, hEv⟩ := EndsF6.sem hE
      refine ⟨.fin wo .ub, ?_, ?_⟩
      · rw [ObsV_TauTo h0]
        have hu : ObsV (ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK) (.fin {} .ub) := by
          have : ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK = raiseUB msg :=
            bind_void _ _
          rw [this]; exact ObsV_raiseUB msg
        have h := ObsV_OutTo (OutTo.bind_left (hV K) mainK) hu
        rwa [Out.append_empty'] at h
      · rw [Glue.runL_argv, Glue.runMainL_of_call_err hs1 (hcall.trans hL)]
        simp only [Equiv.ObsL, hEv, L.finish, Agree, End.Agree, and_self]
  · let P := Reach6 p F
    have hPs : ∀ {a b}, P a → VSteps6 (Equiv.Corr.lower p) F a b → P b :=
      fun ha hab => F6Mutations.Reach6.steps ha hab
    have hPxB : ∀ {a} (cv : SegV), P a → ¬ GlueF6Step.ExcusedV6 (Equiv.Corr.lower p) F a cv (Bx F) :=
      fun cv ha => GlueF6Bx.not_excusedV6_of_reach (hNB F) ha cv
    have hPxG : ∀ {a} (cv : SegV), P a →
        ¬ RunHypF3.ExcusedVG (VSteps6 (Equiv.Corr.lower p) F) F a cv :=
      fun cv ha => hNG F _ cv ha
    have hN0 : NoEndF6 (Equiv.Corr.lower p) F m o wild Ad
        (fun μ x cv cl => R_F6R p ws m F s0.2.2 o μ x cv cl wild (Rq := Rq) (Ad := Ad)) P μ0 x0 cvM clM (Rq := Rq) :=
      ⟨⟨hR0.toWild wild, hReach⟩, hReach, hE6⟩
    obtain ⟨d, hd, hdok, hdV⟩ := GlueF6Bx.G3.noEndF6_div_bx hRs hPs hPxB hPxG (libOk_not_excusedL4 hLib) hN0
    obtain ⟨c, hc, hlim⟩ := hdV K mainK
    obtain ⟨c', hc', hc'ok, hlim'⟩ := ObsV_TauTo_div h0 hc
    refine ⟨.div c', hc', ?_⟩
    rw [Glue.runL_argv, runMainL_of_call_divS hs1 (hcall.trans hd)]
    exact ⟨hc'ok, hdok, fun b => (hlim' b).trans (hlim b)⟩

open Equiv.Whole.GlueF4 Equiv.Whole.EndsF6 Equiv.Whole.EndsF6.G3 in
open Equiv.Whole.GlueF1 (tv restL callee_enter runBM_run_eq) in
/-- **The observation part, `i32 main(i32, ptr)`, F6** (`GlueF5E3.e3_main_argc_F5_key` at F6):
as `e3_main0_F6_key`, with `mainSetupL` (`hEnt : EntryArgcF6`, `hTick : TickSetup6Stmt`) and
`GlueF6Step.R_F6_entry_argc`. -/
theorem e3_main_argc_F6_key (ι : PtrMap) (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (file : String) (hp : Equiv.Fragment.InF6 p) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hrun : RunHypF6 p) (hE : ∃ e, Entry6 p e)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : (Equiv.Corr.lower p).m_definitions[f]? = some df) (hmi : mainIdx m = some f)
    (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (_hfile : FileOk file) (hargv : file = "todo")
    (hlpa : fn.paramAttrs.all (· == {}) = true)
    (hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true)
    (hsp : (fn.attrs.meet {}).speculatable = false)
    (hmem : (fn.attrs.meet {}).mem.argKinds = false)
    (hEnt : EntryArgcF6 p m file) (hTick : TickSetup6Stmt) (hLib : LibOk m file (oracleOf6 p m file))
    {wild : Bool} (hBL : BlockLock6 p ws m wild) :
    ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV
      (ObsL (runL m f (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file])
        (oracleOf6 p m file))) := by
  obtain ⟨e, he, hstart, hOF⟩ := F6.oracleFrom6_oracleOf6 hp m file hE
  exact e3_main_argc_F6_key_gen ι p ws m file hp hC (fun _ _ hx => GlueF6Step.runHypF6_not_bad6 hrun hx)
    (fun _ _ cv hx => GlueF6Bx.not_excusedVG_of_runHypF6X ((F6.runHypF6_iff_X p).1 hrun) hx cv)
    (fun _ _ h => h) e he _ hstart hOF df b0 f fn hdf hmi hf hb0 hn hcc hra hpa hfa hlen hty _hfile hargv hlpa hnr hsp hmem
    hEnt hTick hLib (hBL.at e.1)

/-! ## `equiv_F6` from its parts -/

/-- **`equiv_F6` from its parts** (`equiv_F5`'s assembly, `GlueF5E3`, at F6): the entry
(`EntryOfF6`, `EntryMain0F6`, `EntryArgcF6`), the oracle (`LibOk6Stmt`, `TickInit6Stmt`,
`TickSetup6Stmt`) and the step parts (`StepParts6`) give `F6.equiv_F6_stmt`. `AddrAdmissible` is
`RunHypF6`'s second clause. -/
theorem equiv_F6_of_parts
    (hOf : ∀ p m, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → EntryOfF6 p m)
    (hE0 : ∀ p m, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → EntryMain0F6 p m)
    (hEA : ∀ p m file, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → FileOk file →
      EntryArgcF6 p m file)
    (hLib : LibOk6Stmt) (hTI : TickInit6Stmt) (hTS : TickSetup6Stmt)
    (hS : ∀ p ws m, Equiv.Fragment.InF6 p → CorrP p m → CorrWith ws (Equiv.Corr.lower p) m →
      RunHypF6 p → StepParts6 p ws m) :
    F6.equiv_F6_stmt := by
  intro ι p m file hp hc hfile hav hrun
  obtain ⟨hE, df, f, fn, hdf, -, -, hn, hcc, hra, hpa, hfa, hmi, hfn, -, ⟨b0, hb0⟩, hcase⟩ :=
    hOf p m hp hc hrun.2.1
  obtain ⟨ws, hcw⟩ := hc.1
  have hBL := blockLockF6_of_parts p ws m hcw hp (hS p ws m hp hc hcw hrun)
  have hL := hLib p m file hp hrun.2.1
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · exact ⟨f, _, Glue.startL_main0 hmi hfn hty,
      e3_main0_F6_key ι p ws m file hp hcw hrun hE df b0 f fn hdf hmi hfn hb0 hcc hra hpa hfa hargs hty
        hok (hE0 p m hp hc hrun.2.1) hTI hL hBL⟩
  · exact ⟨f, _, Glue.startL_argv hmi hfn hty,
      e3_main_argc_F6_key ι p ws m file hp hcw hrun hE df b0 f fn hdf hmi hfn hb0 hn hcc hra hpa hfa
        hlen hty hfile (hav f fn hmi hfn hty) hlpa hnr hsp hmem (hEA p m file hp hc hrun.2.1 hfile) hTS hL hBL⟩

/-- **`equiv_F6a` from its parts**: `equiv_F6_of_parts`'s proof over F6a. The step parts are needed
only over `F6.InF6a p` (`InF6` and `noIntToPtr`), so a part may assume `noIntToPtr p = true`:
`PtrOpStep6`'s `inttoptr` arm (premise `hi2p`) is proved for F6a. F6
parts give F6a parts by `stepParts6a_of_F6`; the entry parts stay over `InF6`.

**Scope:** the entry parts hold under the named
scope premise `NoPtrGlob6 p` (no global with a pointer leaf; `GlobInitPtr6`), with that premise
explicit in `equiv_F6a`. No `InF6` program of the corpus tap
has such a global; only the probes `entry_f4_ptrinit`
and `global_ptr_init` do. The scoped form is `equiv_F6a_of_parts_scoped` (scope `S`, to be
`NoPtrGlob6 p = true`). -/
theorem equiv_F6a_of_parts
    (hOf : ∀ p m, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → EntryOfF6 p m)
    (hE0 : ∀ p m, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → EntryMain0F6 p m)
    (hEA : ∀ p m file, Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → FileOk file →
      EntryArgcF6 p m file)
    (hLib : LibOk6Stmt) (hTI : TickInit6Stmt) (hTS : TickSetup6Stmt)
    (hS : ∀ p ws m, F6.InF6a p → CorrP p m → CorrWith ws (Equiv.Corr.lower p) m →
      RunHypF6 p → StepParts6 p ws m) :
    F6.equiv_F6a_stmt := by
  intro ι p m file hpa' hc hfile hav hrun
  have hp := hpa'.1
  obtain ⟨hE, df, f, fn, hdf, -, -, hn, hcc, hra, hpa, hfa, hmi, hfn, -, ⟨b0, hb0⟩, hcase⟩ :=
    hOf p m hp hc hrun.2.1
  obtain ⟨ws, hcw⟩ := hc.1
  have hBL := blockLockF6_of_parts p ws m hcw hp (hS p ws m hpa' hc hcw hrun)
  have hL := hLib p m file hp hrun.2.1
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · exact ⟨f, _, Glue.startL_main0 hmi hfn hty,
      e3_main0_F6_key ι p ws m file hp hcw hrun hE df b0 f fn hdf hmi hfn hb0 hcc hra hpa hfa hargs hty
        hok (hE0 p m hp hc hrun.2.1) hTI hL hBL⟩
  · exact ⟨f, _, Glue.startL_argv hmi hfn hty,
      e3_main_argc_F6_key ι p ws m file hp hcw hrun hE df b0 f fn hdf hmi hfn hb0 hn hcc hra hpa hfa
        hlen hty hfile (hav f fn hmi hfn hty) hlpa hnr hsp hmem (hEA p m file hp hc hrun.2.1 hfile) hTS hL hBL⟩

/-- `equiv_F6a_of_parts`'s step-parts premise from `equiv_F6_of_parts`'s (F6 parts restrict to
F6a). -/
theorem stepParts6a_of_F6
    (hS : ∀ p ws m, Equiv.Fragment.InF6 p → CorrP p m → CorrWith ws (Equiv.Corr.lower p) m →
      RunHypF6 p → StepParts6 p ws m) :
    ∀ p ws m, F6.InF6a p → CorrP p m → CorrWith ws (Equiv.Corr.lower p) m →
      RunHypF6 p → StepParts6 p ws m :=
  fun p ws m hp => hS p ws m hp.1

/-- **`equiv_F6a` under an entry scope premise, step parts scoped too**: `equiv_F6a_of_parts_scoped`
with `hS` asked only at programs in the scope `S` (the assembly uses it only at the program at hand,
which satisfies `S`). A strictly weaker premise, same conclusion. With `S p := NoPtrGlob6 p = true`,
`EntrySealedP` (`StepPartsF6.stepParts6_of_F6a`'s `hS0`) is then in-tree
(`GlueF6OracleParts.entrySealedP_of_noPtrGlob6`); the closed NoPtrGlob6 form does not require
`globInitPtr6_of_F6`. -/
theorem equiv_F6a_of_parts_scopedS (S : Equiv.Fragment.Prog → Prop)
    (hOf : ∀ p m, S p → Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → EntryOfF6 p m)
    (hE0 : ∀ p m, S p → Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p →
      EntryMain0F6 p m)
    (hEA : ∀ p m file, S p → Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → FileOk file →
      EntryArgcF6 p m file)
    (hLib : LibOk6Stmt) (hTI : TickInit6Stmt) (hTS : TickSetup6Stmt)
    (hS : ∀ p ws m, S p → F6.InF6a p → CorrP p m → CorrWith ws (Equiv.Corr.lower p) m →
      RunHypF6 p → StepParts6 p ws m) :
    ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String), S p →
      F6.InF6a p → CorrP p m → FileOk file →
      GlueF3.ArgcFileOk m file → RunHypF6 p →
      ∃ f args, startL m file = some (f, args) ∧
        ∃ oV, ObsV (runV p) oV ∧
          Agree (RetRel ι) oV (ObsL (runL m f args (oracleOf6 p m file))) := by
  intro ι p m file hSp hpa' hc hfile hav hrun
  have hp := hpa'.1
  obtain ⟨hE, df, f, fn, hdf, -, -, hn, hcc, hra, hpa, hfa, hmi, hfn, -, ⟨b0, hb0⟩, hcase⟩ :=
    hOf p m hSp hp hc hrun.2.1
  obtain ⟨ws, hcw⟩ := hc.1
  have hBL := blockLockF6_of_parts p ws m hcw hp (hS p ws m hSp hpa' hc hcw hrun)
  have hL := hLib p m file hp hrun.2.1
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · exact ⟨f, _, Glue.startL_main0 hmi hfn hty,
      e3_main0_F6_key ι p ws m file hp hcw hrun hE df b0 f fn hdf hmi hfn hb0 hcc hra hpa hfa hargs hty
        hok (hE0 p m hSp hp hc hrun.2.1) hTI hL hBL⟩
  · exact ⟨f, _, Glue.startL_argv hmi hfn hty,
      e3_main_argc_F6_key ι p ws m file hp hcw hrun hE df b0 f fn hdf hmi hfn hb0 hn hcc hra hpa hfa
        hlen hty hfile (hav f fn hmi hfn hty) hlpa hnr hsp hmem (hEA p m file hSp hp hc hrun.2.1 hfile) hTS hL
        hBL⟩

/-- **`equiv_F6a` under an entry scope premise** `S` (to be `EntryF6.NoPtrGlob6 p = true`).
It is `equiv_F6a_of_parts` with the entry parts `hOf`/`hE0`/`hEA` and the
conclusion restricted to `S p`. The scope cut is explicit in the statement; no
`InF6` program of the corpus tap fails `NoPtrGlob6`. With unscoped entry parts,
`equiv_F6a_of_parts` applies directly. -/
theorem equiv_F6a_of_parts_scoped (S : Equiv.Fragment.Prog → Prop)
    (hOf : ∀ p m, S p → Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → EntryOfF6 p m)
    (hE0 : ∀ p m, S p → Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p →
      EntryMain0F6 p m)
    (hEA : ∀ p m file, S p → Equiv.Fragment.InF6 p → CorrP p m → AddrAdmissible p → FileOk file →
      EntryArgcF6 p m file)
    (hLib : LibOk6Stmt) (hTI : TickInit6Stmt) (hTS : TickSetup6Stmt)
    (hS : ∀ p ws m, F6.InF6a p → CorrP p m → CorrWith ws (Equiv.Corr.lower p) m →
      RunHypF6 p → StepParts6 p ws m) :
    ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String), S p →
      F6.InF6a p → CorrP p m → FileOk file →
      GlueF3.ArgcFileOk m file → RunHypF6 p →
      ∃ f args, startL m file = some (f, args) ∧
        ∃ oV, ObsV (runV p) oV ∧
          Agree (RetRel ι) oV (ObsL (runL m f args (oracleOf6 p m file))) :=
  equiv_F6a_of_parts_scopedS S hOf hE0 hEA hLib hTI hTS (fun p ws m _ => hS p ws m)

end Equiv.Whole.GlueF6
