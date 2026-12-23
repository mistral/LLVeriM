import Equiv.Whole.GlueF5Step
import Equiv.Whole.GlueF6ArgsW
import Equiv.Whole.RelF6
import Equiv.Whole.F6Mutations
import Equiv.Whole.RelF6EntryProof

/-!
# F6's step relation, entry and lock (statements)

The shapes that the entry and code relations state against. It is stacked on `GlueF5Step` and on
`RelF6`.

* **`StepF6G`** is `GlueF5Step.StepF5G`, copied, with one change: the memory invariant handed over
  at a return (alternative 1) and assumed at a related return (alternative 4) is a parameter `MemI`,
  not `Ops.MemF3`. `StepF5G` hard-codes `MemF3`, whose `nofrag` field is false on F6 runs (a
  pointer store leaves `Byte.frag` bytes in a stack block, `sir_store_ok.ll`), so `StepF5G` cannot be
  instantiated at F6. `stepF6G_memF3` shows the copy is faithful: at `MemI := MemF3` and the default
  `wOk := True` it is `StepF5G` (by `simp` on the `True` conjunct/premise). F6 uses
  `MemI := RelF6.MemF6`.
* **`Bad6`**: F4's `Bad4` and the six F6 clauses of `RunHypF6` (`BadPlace`, `BadStoreRange`,
  `BadWild`, `BadUnnamedObs`, `BadDangling`, `BadPtrMix`) at one position. `runHypF6_not_bad6`:
  `RunHypF6 p` rules it out at every `Reach6` position. `StoreInRange`'s `ptrtoint` arm
  (`BadPtrIntRange`) is not a `Bad6` summand: the one step that needs it
  (`PtrOpStepF6`'s `hr : PtrToIntRange6 p`) reads it from `RunHypF6` directly, as
  `(h.2.2.1 F x hx).2`, so `Bad6`'s positional shape is unchanged for its consumers. Clause 7
  (`BadInboundsWild`) is not a `Bad6` summand either: no F6a step reads it
  (it is a theorem there), and the full-F6 gep step reads it from `RunHypF6`'s last conjunct.
* **`ExcusedV6`/`LibStep6`/`StepF6Lib`**: F5's, over F6's machine `VSteps6` and with `Bad6`.
* **`RetK6`**: F4's `HeapRetLog4` and the oracle invariant `OracleFrom6 (VStep6 q F) Rq6` at the
  returning position, from the returning state's counter (`RetK5`'s shape over `Req6`), and
  `RetLive6`: the returned value's pointers may be bound in the caller (`LiveValF6`, the caller's
  (L0)/(L1)/`LocalsInLogG` for one local; CallDef6 (c)).
* **`wOk`**: `StepF6G`'s second change over `StepF5G`. Alternative 1 concludes `wOk v w` of the
  returned pair (Vellvm's `v`, LLVM2Lean's `w`), and alternative 4's resume assumes it. It defaults
  to `True` (`stepF6G_memF3`); F6a uses `RetValOk6 w := valNoprov w = false`, the caller's (L4),
  which reads only `w`. At `wild := true` (full F6) it is
  `RetValOk6V v w true := WildPairsF6.WildPairV v w`: an `inttoptr` result may be returned, and the
  pair must meet the pairing clause that `EnvRel6 true` asks of the caller's new local.
* **`argsOk`**: the third change. Alternative 4's callee entry assumes `argsOk` of the argument
  pairs; it defaults to `GlueF3.ArgsOKrP` (F6a and below). At `wild := true` an argument may be a
  `noprov` pointer under empty attributes (`GlueF6ArgsW.ArgsOKrP6`).
* **`StepF6`**: `StepF6G` at `MemI := MemF6 · · · wild`, `Ss := VSteps6 q F`, `S1 := VStep6 q F`,
  `keepG := CalleeKeep6Os`, `logK := RetK6 … wild`, `wOk := (RetValOk6V · · wild)`,
  `argsOk := (GlueF6ArgsW.ArgsOKrP6 · · wild)`, or `StepF6Lib`. The
  index `wild : Bool := false` also reaches `LiveValF6` (its leaf
  clause is `RelF6.LeafProv6 wild`), `RetLive6`, `RetMemPtrs6` and `RetK6`; the default is F6a's
  text.
* **`AtTermF6`**: `GlueF5Step.AtTermF5` with `MemF6` and `InvF6`.
* **`R_F6R`**: the lock's relation, `R_F6` at a position of `p`'s run (`Reach6 p F x`), so that
  `runHypF6_not_bad6` applies at every related position.
* **Entry**: `R_F6_main_entry0` and `R_F6_entry_argc` are `RelF4.R_F4_main_entry0`/
  `RelF4Lock.R_F4_entry_argc` with `MemF6` in place of `MemF3` and without `NoFragG`, for an
  `InF6` program, plus the oracle at the entry (`OracleFrom6 … (tick s1 .int)`, given by
  `F6Oracle.oracleFrom6_oracleOf6` from counter `(initAns6 m s0).length`). `MemF6`'s lock at the
  entry (`LockF6 = PtrBytesOk ∧ FragsIn ∧ PtrBytesFrag`).
* **`RecKeep6`/`CodeKeep6`**: `CodeSim4`'s `RecKeep4`/`CodeKeep4` up to the `escaped` flag, the
  keep relation of F6's code step: LLVM2Lean's `ptrtoint` may leave `s.mem.escape q.blk`
  (`CodeKeep6.escape`). `RecKeep6.fixedKept` gives `StepF6G`'s `FixedKept`, so `StepF6G` is unchanged.
* **Lock**: not here. `R_F6R`'s closure under `StepF6` is `RelF6Lock.blockLockF6_of_steps` from
  three named step premises; the headline takes it as the named premise `hS : StepParts6`
  (`GlueF6.blockLockF6_of_parts`).

**Status:** no `sorry`. `R_F6_main_entry0` and `R_F6_entry_argc` are `RelF6EntryProof`'s proofs;
`stepF6_pre` is proved. Rule 6 is in section `Examples`.

## Open points

1. `LocalsLiveF6`'s (L0)/(L4) are F6a-only at the default `wild := false`. The `wild := true`
   widening for `inttoptr` is the index above; its call/ret classes are `CallStepWildF6`'s.
2. The entry's oracle premise is stated at `s1`'s counter. That is the right counter: `entryL`
   runs `blockL` from `enterSt … s1`, which changes no counter (`tick_enterSt`, `rfl`), and the
   block's first read is its first instruction's. The top hands the oracle over at
   `(initAns6 m s0).length` (`F6Oracle.oracleFrom6_oracleOf6`); `RelF6Entry.initModule_oracle`
   counts the globals.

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
open Equiv.Whole.RelF5 (S5 OracleFrom AtBlockF5 MidBlockF5)
open Equiv.Ops.FOracle (Req)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

open Equiv.Bridge (VState)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.GlueF4 (VSteps4)
open Equiv.Whole.GlueF5Step (S5s StepF5G)
open Equiv.Whole.F6
open Equiv.Whole.RelF6 (MemF6 InvF6 CalleeKeep6 CalleeKeep6Os R_F6 AtBlockF6 MidBlockF6 AddrAgreeNoArgv)
open Equiv.Whole.RelEntry (ArgsRel)
open Equiv.Whole.GlueF1 (FunTable entryMainV entryV)

namespace Equiv.Whole.GlueF6Step

/-! ## F6's machine and F5's -/

/-- **Many F6 steps are many F5 steps** (`F6Oracle.VStep6.s5`). -/
theorem VSteps6.s5s {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VSteps6 q F x y) : S5s q F x y := by
  induction h with
  | refl x => exact .refl x
  | step h _ ih => exact .step (VStep6.s5 h) ih

/-! ## The excused positions -/

/-- **A position that violates one of F6's run hypotheses**: F4's six (`GlueF4.Bad4`) or one of
the six F6 clauses of `RunHypF6`. -/
def Bad6 (q : mcfg dtyp) (F : FTab) (x : VPos) : Prop :=
  Equiv.Whole.GlueF4.Bad4 q F x ∨ BadPlace F x ∨ BadStoreRange F x ∨ BadWild F x ∨
    BadUnnamedObs q F x ∨ BadDangling F x ∨ BadPtrMix F x

/-- **`RunHypF6` rules out `Bad6` along `p`'s run.** -/
theorem runHypF6_not_bad6 {p : Equiv.Fragment.Prog} (h : RunHypF6 p) {F : FTab} {x : VPos}
    (hx : Reach6 p F x) : ¬ Bad6 (Equiv.Corr.lower p) F x := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, ⟨-, hP⟩, hS, hW, hU, hD, hM, -⟩ := h
  rintro ((b | b | b | b | b | b) | b | b | b | b | b | b)
  · exact h1 F x hx b
  · exact h2 F x hx b
  · exact h3 F x hx b
  · exact h4 F x hx b
  · exact h5 F x hx b
  · exact h6 F x hx b
  · exact hP F x hx b
  · exact (hS F x hx).1 b
  · exact hW F x hx b
  · exact hU F x hx b
  · exact hD F x hx b
  · exact hM F x hx b

/-- **An excused Vellvm segment, F6**: from `x`, F6's machine reaches a `Bad6` position of the
segment. `Bx` (default `Bad6 q F`) is the excuse predicate;
every existing use is at the default, and the relocation route instantiates it at its own (pass it
by name, `(Bx := …)`). -/
def ExcusedV6 (q : mcfg dtyp) (F : FTab) (x : VPos) (cv : SegV) (Bx : VPos → Prop := Bad6 q F) :
    Prop :=
  ∃ y, VSteps6 q F x y ∧ SegAt F cv y ∧ Bx y

theorem excusedV6_of_bad {q : mcfg dtyp} {F : FTab} {x : VPos} {cv : SegV} (hS : SegAt F cv x)
    (hB : Bad6 q F x) : ExcusedV6 q F x cv :=
  ⟨x, .refl x, hS, hB⟩

/-! ## F6's generic step -/

/-- **`GlueF5Step.StepF5G` with the memory invariant as a parameter `MemI`** (module docstring):
alternatives 1 and 4 read `MemI` where `StepF5G` reads `Ops.MemF3`. -/
def StepF6G (MemI : MemMap → VState → Mem → Prop) (Ss S1 : VPos → VPos → Prop) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL)
    (κ : (CallTarget → M Ret) → CallTarget → M Ret := id) (keepG : St → St → Prop := fun _ _ => True)
    (logK : MemMap → VPos → St → Prop := fun _ _ _ => True)
    (wOk : dvalue → Val → Prop := fun _ _ => True)
    (argsOk : Mem → List (Val × ParamAttrs) → Prop := ArgsOKrP) :
    Prop :=
  -- 1. return: the callee's frame popped on both sides, the invariant at some `μ' ≥ μ`
  (∃ (v : dvalue) (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap),
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) ∧
    Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
    (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) ∧
    FrameBack cl.s0 s' ∧ μ.Le μ' ∧ ValRel μ'.ι cv.dt v w ∧
    -- what the level requires of the returned pair (`wOk`, `True` up to F5; F6a's
    -- `valNoprov w = false`, the caller's (L4); full F6's `WildPairV v w`, `RetValOk6V`)
    wOk v w ∧
    (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
      MemI μ' (memAfter cv.s0 st' fm) s'.mem) ∧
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
    rootsNeeded {} fng {} vs = false ∧ argsOk s1.mem (argPairs fng.paramAttrs vs) ∧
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
      μ1.Le μ' → ValRel μ'.ι dt' v w → wOk v w →
      Ss x1 y → y.callers = x1.callers → y.top.code = [] →
      RunsTo F (denote_terminator y.top.term) y.st (.inr v) st2 →
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
      st2.2.1.2 = st1.2.1.1 :: st1.2.1.2 → st2.2.2 = st1.2.2 → FrameBack s1 s2 → s2.accessFree = true →
      MemI μ' (memAfter st1 st2 fm) s2.mem →
      StackKept s1.mem s2.mem → FixedKept s1.mem s2.mem → keepG s1 s2 →
      Equiv.Whole.RunHypF3.LogExt x1.log y.log →
      LogMatch μ' y s2.mem → StackLogged μ' y s2.mem → AlignInv μ' y s2.mem → logK μ' y s2 →
      ∃ x2 : VPos, S1 y x2 ∧ x2.callers = x.callers ∧ Equiv.Whole.RunHypF3.LogExt y.log x2.log ∧
        ∃ n < cl.fuel, R μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
          { cl with run := fun X => kL X (.ret w) s2, fuel := n })) ∨
  -- 5. excused: from `x`, Vellvm's run reaches an instruction that violates a run hypothesis
  Equiv.Whole.RunHypF3.ExcusedVG Ss F x cv

/-- **The copy is faithful**: at `MemI := MemF3`, `StepF6G` is `StepF5G`. -/
theorem stepF6G_memF3 (Ss S1 : VPos → VPos → Prop) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos)
    (cv : SegV) (cl : SegL) (κ : (CallTarget → M Ret) → CallTarget → M Ret)
    (keepG : St → St → Prop) (logK : MemMap → VPos → St → Prop) :
    StepF6G MemF3 Ss S1 F m o R μ x cv cl κ keepG logK ↔ StepF5G Ss S1 F m o R μ x cv cl κ keepG logK := by
  simp only [StepF6G, StepF5G, true_and, true_implies]

/-! ## F6's step -/

/-- **A returned value may be bound in the caller, F6** (CallDef6 (c); the shape of
`CallDefF6Ret.RetValLive6`): what `RelF6.LocalsLiveF6`'s
(L0)/(L1), `RelF4.ArgvOnly4` and `RelF4.LocalsInLogG` ask of one local, for a Vellvm value `v` at
the position `y` and LLVM2Lean memory `mem`.

1. every pointer leaf has a single or empty provenance (L0);
2. every allocation id of `v` is a global/const block, a heap block (`HeapAid`), or a logged,
   unpadded, visible, writable stack block (L1). The stack disjunct asks for no liveness: a pointer
   into the popped callee frame is a dangling value, whose access `NoDanglingObs` excludes;
3. a global/const allocation id of `v` is alive, visible and unpadded (`ArgvOnly4`'s clause, which
   the caller's `LiveF6` needs for the new local);
4. every allocation id of `v` is in `GlueF4.logG q y` (`LocalsInLogG`).

It is read at `y` itself, not at the state after the `ret`: `denote_terminator`'s `ret` changes
neither `y`'s log nor its globals. -/
def LiveValF6 (q : mcfg dtyp) (μ : MemMap) (y : VPos) (mem : Mem) (v : dvalue) (wild : Bool := false) :
    Prop :=
  (∀ p ∈ RelF3.dvPtrs v, RelF6.LeafProv6 wild p) ∧
  (∀ aid ∈ RelF3.dvAids v,
    Equiv.Whole.RelF4.GlobalConstAid μ mem aid ∨ Equiv.Whole.RelF4.HeapAid μ y mem aid ∨
    ∃ le b k, y.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ mem.meta? b = some k ∧
      k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧ ∀ o, μ.pad b o = false) ∧
  (∀ aid ∈ RelF3.dvAids v, Equiv.Whole.RelF4.GlobalConstAid μ mem aid →
    ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧ k.live = .alive ∧
      k.hidden = false ∧ ∀ o, μ.pad b o = false) ∧
  (∀ aid ∈ RelF3.dvAids v, (GlueF4.logG q y aid).isSome = true)

/-- **`RetLive6`, F6's returned-value invariant** (the third conjunct of `RetK6`; CallDef6 (c)):
whatever value `y`'s `ret` terminator returns, it satisfies `LiveValF6` at `y` and at LLVM2Lean's
memory after the pop. It has `GlueF4.RetMemInLogG`'s shape (quantified over the terminator's runs,
so it is vacuous where the terminator has no `.inr` run). At the resume, alternative 4 of `StepF6G`
reads it to rebuild the caller's `LocalsLiveF6` and `LocalsInLogG` for the call's result; its
producer is the callee's `ret` (`TermStepF6.atTerm_ret6`). -/
def RetLive6 (q : mcfg dtyp) (F : FTab) (μ : MemMap) (y : VPos) (mem : Mem) (wild : Bool := false) :
    Prop :=
  ∀ (v : dvalue) (st' : FusedS), RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' →
    LiveValF6 q μ y mem v wild

-- `UnnamedOk6` (the one `hun` text) lives in `RelF6Defs`, so
-- that the block relations carry it; it is re-exported here for its consumers.
export Equiv.Whole.RelF6 (UnnamedOk6)

/-- **`UnnamedOk6` at a return** (the fourth conjunct of `RetK6`): whatever
state `y`'s `ret` terminator ends in, `UnnamedOk6` holds there at LLVM2Lean's memory after the pop and
the callee's final map. It has `GlueF4.RetConstGlobals`' shape, for the same reason: `CalleeKeep6`
has no `μ'` or `q`, and the callee can map new aids. `TermStepF6.atTerm_ret6` produces it from
`AtTermF6`'s `UnnamedOk6` (`popFrame` keeps every `unnamed` flag, `RelF6Unnamed.unnamedOk6_pop`);
`CallDefF6.callDef6`'s resume reads it at the state its `RunsTo` premise ends in. -/
def RetUnnamed6 (q : mcfg dtyp) (F : FTab) (μ : MemMap) (y : VPos) (mem : Mem) : Prop :=
  ∀ (v : dvalue) (st' : FusedS), RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' →
    UnnamedOk6 q μ st' mem

/-- **`MemPtrsLive6` at a return** (the fifth conjunct of `RetK6`):
whatever state `y`'s `ret` terminator ends in, Vellvm's memory there meets `RelF6`'s
`MemPtrsF6Defs.MemPtrsLive6` (`LiveF6`'s seventh conjunct)
at LLVM2Lean's memory after the pop.
CallDef6 (c)'s resume reads it: the resumed position's Vellvm memory is that state's with the callee's
frame freed (`free_frame_memory`), so its bytes are a subset. `TermStepF6.atTerm_ret6` produces it from
`AtTermF6`'s `InvF6` (`popFrame` keeps kinds, visibility and write permission, and kills only stack
blocks, `memPtrsLive6_pop`). Same shape as `RetUnnamed6`. -/
def RetMemPtrs6 (q : mcfg dtyp) (F : FTab) (μ : MemMap) (y : VPos) (mem : Mem)
    (wild : Bool := false) : Prop :=
  ∀ (v : dvalue) (st' : FusedS), RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' →
    MemPtrsF6Defs.MemPtrsLive6 μ { y with st := st' } mem wild

/-- **F6's return hook** (`StepF6G`'s `logK`): F4's `HeapRetLog4` at the returning position `y`,
the oracle answers the requests of Vellvm's run in F6's machine from `y`, from the returning
state's counter, the returned value may be bound in the caller (`RetLive6`), `UnnamedOk6` holds
after the return (`RetUnnamed6`), and so does `MemPtrsLive6` (`RetMemPtrs6`). `Rq` as in `RelF6.R_F6`
(default `Rq6`). -/
def RetK6 (q : mcfg dtyp) (F : FTab) (o : Orc) (μ : MemMap) (y : VPos) (s : St) (wild : Bool := false)
    (Rq : VPos → List Req6 := Rq6) : Prop :=
  Equiv.Whole.GlueF4.HeapRetLog4 q F μ y s.mem ∧
    OracleFrom6 (VStep6 q F) Rq o y (FVM.HasTicks.tick s .int) ∧ RetLive6 q F μ y s.mem wild ∧
    RetUnnamed6 q F μ y s.mem ∧ RetMemPtrs6 q F μ y s.mem wild

/-- **F6's condition on a returned LLVM2Lean value** (`StepF6G`'s `wOk`): the caller's (L4)
(`RelF6.LocalsLiveF6`'s second clause, `RelF6.NoprovOk6 wild`). At the default `wild := false` (F6a)
it is no provenance-free pointer; at `wild := true` (full F6) it is
`True`, since a callee may return an `inttoptr` result (`ret ptr %p` with `%p = inttoptr …`), which
the caller binds as a `noprov` local. Reducible, like `NoprovOk6`, so at `false` it unfolds to the
F6a text by `rfl`. -/
@[reducible] def RetValOk6 (w : Val) : (wild : Bool := false) → Prop
  | false => RelF3.valNoprov w = false
  | true => True

/-- **F6's condition on a returned pair** (`StepF6G`'s `wOk` in `StepF6`): Vellvm's returned `v`
and LLVM2Lean's `w`.
At the default `wild := false` it is `RetValOk6 w`, F6a's text (reducible, so `rfl`). At `true` it
is the pairing clause `WildPairsF6.WildPairV v w`: the caller binds `w` as a new local, and
`EnvRel6 true` asks `WildPairV` of every local in scope, so the returned pair must carry it.
`RetValOk6 w true` (`True`) does not: `PtrRel.nullBlockWild`'s pair `(a, none)` against the null
block's `.val` is `ValRel`-related and fails `WildPairV` (`not_retValOk6V_nullBlockWild`). -/
@[reducible] def RetValOk6V (v : dvalue) (w : Val) : (wild : Bool := false) → Prop
  | false => RetValOk6 w false
  | true => WildPairsF6.WildPairV v w

/-- **The returned pair's condition at a returning position** (`TermStepF6.RetProd6`'s first
conjunct): at `false` F6a's `RetValOk6 w`; at `true`, `RetValOk6V v w true` for every value `v` that
Vellvm's `ret` at `y` returns (the same quantification as `RetLive6`). -/
@[reducible] def RetValOkAt6 (F : FTab) (y : VPos) (w : Val) : (wild : Bool := false) → Prop
  | false => RetValOk6 w false
  | true => ∀ (v : dvalue) (st' : FusedS), RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' →
      RetValOk6V v w true

/-- `RetValOkAt6` at a run of `y`'s `ret` gives `RetValOk6V` of its value. -/
theorem RetValOkAt6.apply {F : FTab} {y : VPos} {w : Val} {wild : Bool} {v : dvalue} {st' : FusedS}
    (h : RetValOkAt6 F y w wild) (hr : RunsTo F (denote_terminator y.top.term) y.st (.inr v) st') :
    RetValOk6V v w wild := by
  cases wild
  · exact h
  · exact h v st' hr

/-- `RetValOk6V` gives `RetValOk6` (`F6a`'s (L4) at `false`, `True` at `true`). -/
theorem RetValOk6V.toRetValOk6 {v : dvalue} {w : Val} {wild : Bool} (h : RetValOk6V v w wild) :
    RetValOk6 w wild := by
  cases wild
  · exact h
  · trivial

/-- **A library call with output, F6**: `GlueF5Step.LibStep5` with the resumed position reached by
F6's machine (`VSteps6`). -/
def LibStep6 (q : mcfg dtyp) (F : FTab) (m : Module) (o : Orc)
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
    ∃ (μ' : MemMap) (x' : VPos), μ.Le μ' ∧ VSteps6 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧
      ∃ n < cl.fuel, R μ' x' { cv with seg := kV (.inr v), st := st2 }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n }

/-- **The library alternatives of `StepF6`** (`GlueF5Step.StepF5Lib` over F6's machine). `Bx` is
`ExcusedV6`'s excuse predicate (default `Bad6 q F`). -/
def StepF6Lib (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module) (o : Orc) (q : mcfg dtyp)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL)
    (Bx : VPos → Prop := Bad6 q F) : Prop :=
  ExcusedV6 q F x cv Bx ∨ LibStep6 q F m o R μ x cv cl ∨ Equiv.Whole.GlueF4.ExcusedL4 o cl ∨
    Equiv.Whole.GlueF4.CallUb4 F cv cl

/-- **F6's step** (module docstring). `wild` is the level of the
return's hand-over: `MemI := MemF6 … wild`, `logK := RetK6 … wild` and `wOk := RetValOk6V · · wild`
(at `true` the returned pair meets `WildPairV`);
and of the callee's entry: `argsOk := GlueF6ArgsW.ArgsOKrP6 · · wild` (at `true` an argument may be
a `noprov` pointer under empty attributes).
The default `wild := false` is F6a's text; full F6's lock (`R_F6R … true`) steps at `true`.
`Rq` (default `Rq6`) is `RetK6`'s request map; pass it by
name, `(Rq := …)`.
`Ad` (default `AddrAgreeNoArgv`) is the returned memory's address agreement (`MemF6 … wild Ad`) and
`Bx` (default `Bad6 q F`) the excuse predicate of `StepF6Lib`.
Parameter order `wild, Rq, Ad, Bx`, all passed by name. -/
def StepF6 (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module) (o : Orc) (q : mcfg dtyp)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL)
    (wild : Bool := false) (Rq : VPos → List Req6 := Rq6) (Ad : PtrMap → Mem → Prop := AddrAgreeNoArgv)
    (Bx : VPos → Prop := Bad6 q F) : Prop :=
  StepF6G (fun μ σ mem => MemF6 μ σ mem wild Ad) (VSteps6 q F) (VStep6 q F) F m o R μ x cv cl
    (Equiv.Whole.GlueF4.declFix m) CalleeKeep6Os (fun μ y s => RetK6 q F o μ y s wild (Rq := Rq))
    (fun v w => RetValOk6V v w wild) (fun mem ps => Equiv.Whole.GlueF6ArgsW.ArgsOKrP6 mem ps wild) ∨
  StepF6Lib F m o q R μ x cv cl Bx

theorem stepF6_of_lib {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc}
    {q : mcfg dtyp} {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap}
    {x : VPos} {cv : SegV} {cl : SegL} {wild : Bool} {Rq : VPos → List Req6}
    {Ad : PtrMap → Mem → Prop} {Bx : VPos → Prop}
    (h : StepF6Lib F m o q R μ x cv cl Bx) :
    StepF6 F m o q R μ x cv cl wild (Rq := Rq) (Ad := Ad) (Bx := Bx) := .inr h

/-- **A step from a later position of the same frame is a step from `x`, F6**
(`GlueF5Step.stepF5_pre` over F6's machine). -/
theorem stepF6_pre {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
    {o : Orc} {R : MemMap → VPos → SegV → SegL → Prop} {μ μ' : MemMap}
    {x x' : VPos} {cv : SegV} {cl : SegL} (hxx : VSteps6 q F x x') (hc : x'.callers = x.callers)
    (hlx : Equiv.Whole.RunHypF3.LogExt x.log x'.log)
    {wild : Bool} {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop} {Bx : VPos → Prop}
    (hμ : μ.Le μ') (h : StepF6 F m o q R μ' x' cv cl wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    StepF6 F m o q R μ x cv cl wild (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  have htr : ∀ {y : VPos}, VSteps6 q F x' y → VSteps6 q F x y :=
    fun hy => Equiv.Whole.F6Mutations.vsteps6_trans hxx hy
  rcases h with h | ⟨y, hy, hs, hb⟩ | h | h | h
  · refine .inl ?_
    rcases h with ⟨v, w, st', s', μ'', hV, hRF, hg, hrun, hFB, hle, hval, hwk, hmem, hSK, hFK, hKG, hAF', y, hy,
        hyc, hcode, hruns, hly, hLM, hSL, hAI, hLK⟩ |
      hub |
      ⟨tgt, b, st', j', s', μ'', hf, hV, hrun, hle, x'', n, hs, hcc, hlj, hR⟩ |
      ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, h1, h2, h3, h4, h5, h6, h7, h8,
        h9, h10, h11, h12, h13, h14, h15, hle, x1, hs, hlen, hl1, hent, hres⟩ |
      ⟨y, hy, hs, hb⟩
    · exact .inl ⟨v, w, st', s', μ'', hV, hRF, hg, hrun, hFB, hμ.trans hle, hval, hwk, hmem, hSK, hFK, hKG, hAF',
        y, htr hy, hyc.trans hc, hcode, hruns, hlx.trans hly, hLM, hSL, hAI, hLK⟩
    · exact .inr (.inl hub)
    · exact .inr (.inr (.inl ⟨tgt, b, st', j', s', μ'', hf, hV, hrun, hμ.trans hle, x'', n,
        htr hs, hcc.trans hc, hlx.trans hlj, hR⟩))
    · exact .inr (.inr (.inr (.inl ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hμ.trans hle, x1,
        htr hs, by rw [hlen, hc], hlx.trans hl1, hent,
        fun μ' v w st2 fm s2 y h1 h2 h0 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 => by
            obtain ⟨x2, hx2, hcx2, hr⟩ :=
              hres μ' v w st2 fm s2 y h1 h2 h0 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
            exact ⟨x2, hx2, hcx2.trans hc, hr⟩⟩)))
    · exact .inr (.inr (.inr (.inr ⟨y, htr hy, hs, hb⟩)))
  · exact .inr (.inl ⟨y, htr hy, hs, hb⟩)
  · obtain ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1, s2, kL, h1, h2,
      h3, h4, h5, h6, h7, μ'', x'', hle, hs, hcc, hl, hR⟩ := h
    exact .inr (.inr (.inl ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1,
      s2, kL, h1, h2, h3, h4, h5, h6, h7, μ'', x'', hμ.trans hle, htr hs, hcc.trans hc,
      hlx.trans hl, hR⟩))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

/-! ## F6's block relation at the terminator -/

/-- **At the terminator, F6** (`GlueF5Step.AtTermF5` with `MemF6`, `InvF6` and `ActsF6` (F6's
activation invariant, `ActsF4 ∧ NofreeDefs`, as in `AtBlockF6`/`MidBlockF6`)). `wild` is
the form of both the memory lock (`MemF6 … wild`) and the block invariant. `Ad` is
`MemF6`'s address agreement (default `AddrAgreeNoArgv`, as in `RelF6.AtBlockF6`). -/
def AtTermF6 (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id) (x : VPos) (cv : SegV)
    (cl : SegL) (Tr : Nat → Prop) (wild : Bool := false) (Ad : PtrMap → Mem → Prop := AddrAgreeNoArgv) :
    Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (st : FusedS) (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    WildPairsF6.EnvRel6 wild μ.ι (maskSc dead (sc0 ++ Equiv.Corr.codeSlots vb.blk_code)) (cl.fn.endCtx lb)
      (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (denote_terminator vb.blk_term) k) st)) ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF6 μ st.1 s.mem wild Ad ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
    InvF6 μ (Equiv.Corr.argvOf d) x cl ρ s.mem wild ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (termB {} m (GlueF4.declFix m X) cl.f cl.fn ρ b.term)).run o s) ∧
    SegAt F cv x ∧ RelF3.PosAt (some x) vb.blk_id [] vb.blk_term st ∧
    RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) (locals st) ρ s ∧ RelF6.ActsF6 m s ∧
    LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x ∧ GlueF4.ConstGlobals μ q genv s.mem ∧
    UnnamedOk6 q μ x.st s.mem ∧ s.os.started = false ∧
    Tr (FVM.HasTicks.tick s .int)

/-! ## The lock's relation -/

/-- **The lock's relation**: `R_F6` at a position of `p`'s run in F6's machine (`wild`, `Rq` and `Ad`
as in `R_F6`). -/
def R_F6R (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) (wild : Bool := false)
    (Rq : VPos → List Req6 := Rq6) (Ad : PtrMap → Mem → Prop := AddrAgreeNoArgv) : Prop :=
  R_F6 (Equiv.Corr.lower p) ws m F genv o μ x cv cl wild Rq Ad ∧ Reach6 p F x

/-- `R_F6R` weakens to `wild := true` (`RelF6.R_F6.weaken`). -/
theorem R_F6R.weaken {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {Rq : VPos → List Req6}
    {Ad : PtrMap → Mem → Prop} (h : R_F6R p ws m F genv o μ x cv cl false Rq Ad) :
    R_F6R p ws m F genv o μ x cv cl true Rq Ad :=
  ⟨h.1.weaken, h.2⟩

/-! ## The entries -/

/-- **`@main`'s entry pair is in `R_F6`**, `i32 main()` (`RelF4.R_F4_main_entry0` at F6: `MemF6`
for `MemF3`, no `NoFragG`, and the oracle at `@main`'s entry position). -/
theorem R_F6_main_entry0 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : (Equiv.Corr.lower p).m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩)
    (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
    (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
    (μ0 : MemMap) (hT : FunTable (Equiv.Corr.lower p) F s0.2.2) (hact : s1.active = [])
    (hσ : σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f')
    (hMF : MemF6 μ0 σ2 s1.mem.pushFrame) (hAF : s1.accessFree = true)
    (hNS : Equiv.Ops.MemInvInitMain.NoStack s1.mem) (hNH : Equiv.Ops.NoHeap s1.mem) (hPG : PadG μ0 s1.mem)
    (hLib : LibTable (Equiv.Corr.lower p) F s0.2.2) (hG : GlobalsInv μ0 (Equiv.Corr.lower p) s0.2.2 s1)
    (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1)
    (hGLog : GlueF4.GlobalsLogInv μ0 (Equiv.Corr.lower p) s0.2.2 s1.mem)
    (hMLG : GlueF4.MemInLogG (Equiv.Corr.lower p) (mainPos0 df b0 s0 σ2 va))
    (hCG : GlueF4.ConstGlobals μ0 (Equiv.Corr.lower p) s0.2.2 s1.mem)
    (hUO : UnnamedOk6 (Equiv.Corr.lower p) μ0 s0 s1.mem)
    (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem)
    (hPd : μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m) (hacts : s1.acts = [])
    (hMP : MemPtrsF6Defs.MemPtrsLive6 μ0 (mainPos0 df b0 s0 σ2 va) s1.mem)
    (hO : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq6 o (mainPos0 df b0 s0 σ2 va)
      (FVM.HasTicks.tick s1 .int)) (hos : s1.os.started = false) :
    ∃ n, R_F6 (Equiv.Corr.lower p) ws m F s0.2.2 o μ0 (mainPos0 df b0 s0 σ2 va)
      (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n) :=
  RelF6EntryProof.R_F6_main_entry0 p ws m hC hp df b0 f fn hdf hf hb0 hargs hty o F s0 σ2 va f' s1 μ0
    hT hact hσ hMF hAF hNS hNH hPG hLib hG hGL hGLog hMLG hCG hUO hBK hPd hacts hMP hO hos

/-- **`@main`'s entry pair is in `R_F6`**, `i32 main(i32, ptr)` (`RelF4Lock.R_F4_entry_argc` at
F6: `MemF6` for `MemF3`, no `NoFragG`, and the oracle at `@main`'s entry position). -/
theorem R_F6_entry_argc (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : (Equiv.Corr.lower p).m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap),
      FunTable (Equiv.Corr.lower p) F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) →
      (∀ k, s1.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      MemF6 μ0 s0.1 s1.mem →
      s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      (∀ o, μ0.pad pl.blk o = false) →
      PtrRel μ0.ι pv (.val pl) →
      LibTable (Equiv.Corr.lower p) F s0.2.2 → GlobalsInv μ0 (Equiv.Corr.lower p) s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 →
      GlueF4.GlobalsLogInv μ0 (Equiv.Corr.lower p) s0.2.2 s1.mem →
      GlueF4.MemInLogG (Equiv.Corr.lower p) (mainPosArgc df b0 s0 pv) →
      GlueF4.ConstGlobals μ0 (Equiv.Corr.lower p) s0.2.2 s1.mem →
      UnnamedOk6 (Equiv.Corr.lower p) μ0 s0 s1.mem →
      Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      MemPtrsF6Defs.MemPtrsLive6 μ0 (mainPosArgc df b0 s0 pv) s1.mem →
      OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq6 o (mainPosArgc df b0 s0 pv)
        (FVM.HasTicks.tick s1 .int) → s1.os.started = false →
      ∃ n, R_F6 (Equiv.Corr.lower p) ws m F s0.2.2 o μ0 (mainPosArgc df b0 s0 pv)
        (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
        (GlueF4.entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n) :=
  RelF6EntryProof.R_F6_entry_argc p ws m hC hp df b0 f fn hdf hf hb0 hlen hty hn

/-! ## What an F6 code step keeps: records up to `escaped`

LLVM2Lean's `ptrtoint` may expose its operand's block (`StG.expose q`), which leaves the memory as
`s.mem.escape q.blk` (`Mem.escape` sets the record's `escaped` flag and nothing else). `CodeSim4`'s
keep relation `CodeKeep4` asks every record to be kept exactly (or a heap block freed,
`RecKeep4`), which an exposing `ptrtoint` breaks. `RecKeep6` is `RecKeep4` up to the `escaped`
flag, and `CodeKeep6` is `CodeKeep4` with `RecKeep6`: the keep relation of F6's code step.
`StepF6G` itself names no code keep: its alternatives keep `StackKept`/`FixedKept`
(`RecKeep6.fixedKept`, which reads only the fixed fields) and `keepG := CalleeKeep6Os`.

`escaped` is read by the environment only (LLVM2Lean's `BlockMeta.escaped`), by no access, so a
consumer of `RecKeep4` that reads `fixed`, `live`, `hidden` or the bytes transfers. `MetaKeep4`
(`LocalsLive4`) asks for the record itself; its F6 transport is `MemEscapeF6.LocalsLive4.escape`. -/

/-- **`RecKeep4` up to `escaped`**: every record of `m` is in `m'` with the same fields but
`escaped`, or (a heap block) freed. -/
def RecKeep6 (m m' : Mem) : Prop :=
  ∀ b k, m.meta? b = some k → ∃ k', m'.meta? b = some k' ∧
    ({ k' with escaped := k.escaped } = k ∨
      ((∃ fam, k.kind = .heap fam) ∧ k.live = .alive ∧
        { k' with escaped := k.escaped } = { k with live := .freed }))

theorem RecKeep6.of4 {m m' : Mem} (h : Equiv.Sim.CodeSim4.RecKeep4 m m') : RecKeep6 m m' := by
  intro b k hk
  rcases h b k hk with h' | ⟨hh, hl, h'⟩
  · exact ⟨k, h', .inl rfl⟩
  · exact ⟨_, h', .inr ⟨hh, hl, rfl⟩⟩

theorem RecKeep6.refl (m : Mem) : RecKeep6 m m := fun _ k hk => ⟨k, hk, .inl rfl⟩

/-- **An escape is kept** (`ptrtoint`'s `expose`). -/
theorem RecKeep6.escape (m : Mem) (b' : BlockId) : RecKeep6 m (m.escape b') := by
  intro b k hk
  by_cases hb : b' = b
  · subst hb
    refine ⟨{ k with escaped := true }, ?_, .inl rfl⟩
    simp [Mem.escape, hk]
  · exact ⟨k, by simp [Mem.escape, Mem.meta?_modifyMeta_ne _ _ hb, hk], .inl rfl⟩

theorem RecKeep6.trans {m1 m2 m3 : Mem} (h1 : RecKeep6 m1 m2) (h2 : RecKeep6 m2 m3) :
    RecKeep6 m1 m3 := by
  intro b k hk
  obtain ⟨k1, hk1, e1⟩ := h1 b k hk
  obtain ⟨k2, hk2, e2⟩ := h2 b k1 hk1
  refine ⟨k2, hk2, ?_⟩
  -- `{k2 with escaped := e}` only reads `k2`'s other fields
  have hw : ∀ e : Bool, { k2 with escaped := e } = { ({ k2 with escaped := k1.escaped }) with escaped := e } :=
    fun _ => rfl
  rcases e1 with e1 | ⟨hh, hl, e1⟩ <;> rcases e2 with e2 | ⟨hh2, hl2, e2⟩
  · left; rw [hw, e2, ← e1]
  · right
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨fam, hf⟩ := hh2; exact ⟨fam, by rw [← e1]; exact hf⟩
    · rw [← e1]; exact hl2
    · rw [hw, e2, ← e1]
  · right; exact ⟨hh, hl, by rw [hw, e2, e1]⟩
  · exfalso
    have : k1.live = .freed := by
      have := congrArg BlockMeta.live e1; simpa using this
    rw [this] at hl2; cases hl2

/-- **The fixed fields are kept** (`StepF6G`'s `FixedKept`). -/
theorem RecKeep6.fixedKept {m m' : Mem} (h : RecKeep6 m m') : FixedKept m m' := by
  intro b k hk
  obtain ⟨k', hk', e⟩ := h b k hk
  refine ⟨k', hk', ?_⟩
  rcases e with e | ⟨-, -, e⟩
  · exact (congrArg BlockMeta.fixed e : _)
  · exact (congrArg BlockMeta.fixed e : _)

/-- **What an F6 code step keeps**: `CodeSim4.CodeKeep4` with `RecKeep6` for `RecKeep4`. -/
def CodeKeep6 (m m' : Mem) (pre : code dtyp) (l l' : Vellvm.Semantics.Handlers.local_env) : Prop :=
  (∀ y, some y ∉ Equiv.Corr.codeSlots pre → Maps.lookup y l' = Maps.lookup y l) ∧
  RecKeep6 m m' ∧
  (∀ fr ∈ m.frames.head?, ∀ b ∈ fr.blks, ∃ fr' ∈ m'.frames.head?, b ∈ fr'.blks) ∧
  ((∀ y t anns md, ((IId y, INSTR_Alloca t anns), md) ∉ pre) →
    ∀ fr' ∈ m'.frames.head?, ∀ b ∈ fr'.blks, ∃ fr ∈ m.frames.head?, b ∈ fr.blks)

theorem CodeKeep6.of4 {m m' : Mem} {pre : code dtyp} {l l' : Vellvm.Semantics.Handlers.local_env}
    (h : Equiv.Sim.CodeSim4.CodeKeep4 m m' pre l l') : CodeKeep6 m m' pre l l' :=
  ⟨h.1, RecKeep6.of4 h.2.1, h.2.2.1, h.2.2.2⟩

/-- **`ptrtoint`'s expose is a code keep**: one instruction, the memory escaped at one block, only
its own slot written. -/
theorem CodeKeep6.escape {m : Mem} (b' : BlockId) {pre : code dtyp} {l l' : Vellvm.Semantics.Handlers.local_env}
    (hl : ∀ y, some y ∉ Equiv.Corr.codeSlots pre → Maps.lookup y l' = Maps.lookup y l) :
    CodeKeep6 m (m.escape b') pre l l' :=
  ⟨hl, RecKeep6.escape m b', fun fr h b hb => ⟨fr, by simpa [Mem.escape] using h, hb⟩,
    fun _ fr h b hb => ⟨fr, by simpa [Mem.escape] using h, hb⟩⟩

/-- `CodeKeep6` composes along `vi :: rest` (`CodeKeep4.cons`). -/
theorem CodeKeep6.cons {m m1 m2 : Mem} {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd}
    {rest : code dtyp} {l l1 l2 : Vellvm.Semantics.Handlers.local_env}
    (h1 : CodeKeep6 m m1 [vi] l l1) (h2 : CodeKeep6 m1 m2 rest l1 l2) :
    CodeKeep6 m m2 (vi :: rest) l l2 := by
  refine ⟨fun y hy => ?_, h1.2.1.trans h2.2.1, fun fr h b hb => ?_, fun hna fr h b hb => ?_⟩
  · simp only [Equiv.Corr.codeSlots, List.map_cons, List.mem_cons, not_or] at hy
    rw [h2.1 y (by simpa [Equiv.Corr.codeSlots] using hy.2),
      h1.1 y (by simp [Equiv.Corr.codeSlots, hy.1])]
  · obtain ⟨fr1, h1', hb1⟩ := h1.2.2.1 fr h b hb
    exact h2.2.2.1 fr1 h1' b hb1
  · obtain ⟨fr1, h1', hb1⟩ := h2.2.2.2 (fun y t anns md hm => hna y t anns md (List.mem_cons_of_mem _ hm))
      fr h b hb
    exact h1.2.2.2 (fun y t anns md hm => hna y t anns md (by
      simp only [List.mem_singleton] at hm; rw [hm]; exact List.mem_cons_self ..)) fr1 h1' b hb1

/-- **`tick` at a callee's entry**: `enterSt` sets the active function, the activations and the
memory only, so the internal counter at the callee's first block is the caller's at the call
(open point 2: `R_F6_*_entry`'s oracle premise is at `s1`'s counter). -/
theorem tick_enterSt {cfg : SemCfg} {g : FnId} {a : LLVM2Lean.IR.FnAttrs} {s : St} :
    FVM.HasTicks.tick (LLVM2Lean.IR.enterSt cfg g a s) .int = FVM.HasTicks.tick s .int := rfl

/-! ## Examples (rule 6) -/

section Examples

/-- **`BadWild` is `Bad6`** (the clause-3 disjunct is read). -/
theorem bad6_of_badWild {q : mcfg dtyp} {F : FTab} {x : VPos} (h : BadWild F x) : Bad6 q F x :=
  .inr (.inr (.inr (.inl h)))

/-- **Instance**: `wild_const.ll` reaches a `Bad6` position (its constant `inttoptr` load,
`F6Mutations.wild_const_reach_bad`). -/
theorem wild_const_reach_bad6 :
    ∃ F x, Reach6 Equiv.Whole.F6Corpus.wild_constP F x ∧
      Bad6 (Equiv.Corr.lower Equiv.Whole.F6Corpus.wild_constP) F x :=
  let ⟨F, x, hR, hB⟩ := Equiv.Whole.F6Mutations.wild_const_reach_bad
  ⟨F, x, hR, bad6_of_badWild hB⟩

/-- **Mutation**: so `RunHypF6` fails on `wild_const.ll` through `runHypF6_not_bad6`. -/
theorem not_runHypF6_wild_const : ¬ RunHypF6 Equiv.Whole.F6Corpus.wild_constP := fun h =>
  let ⟨_, _, hR, hB⟩ := wild_const_reach_bad6
  runHypF6_not_bad6 h hR hB

/-- **`RetK6` reads the oracle**: a returning position whose requests no counter answers is not
`RetK6`. -/
theorem not_retK6 {q : mcfg dtyp} {F : FTab} {o : Orc} {μ : MemMap} {y : VPos} {s : St}
    (hno : ∀ k, ¬ OracleFrom6 (VStep6 q F) Rq6 o y k) : ¬ RetK6 q F o μ y s :=
  fun h => hno _ h.2.1

/-- **Instance**: a null pointer (empty provenance, no allocation id) may be returned to any caller
(`LiveValF6`'s (L0) holds by the empty disjunct; its clauses on allocation ids are vacuous). -/
theorem liveValF6_null (q : mcfg dtyp) (μ : MemMap) (y : VPos) (mem : Mem) (a : Z) :
    LiveValF6 q μ y mem (DVALUE_Base (DVALUE_Pointer (a, some []))) := by
  refine ⟨fun p hp => ?_, fun aid ha => ?_, fun aid ha => ?_, fun aid ha => ?_⟩
  · simp only [RelF3.dvPtrs, List.mem_singleton] at hp; subst hp; exact .inr rfl
  all_goals simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at ha

/-- **Mutation**: a returned pointer with two provenance ids fails `LiveValF6`'s (L0), as it fails the
caller's `LocalsLiveF6`. -/
theorem not_liveValF6_wide (q : mcfg dtyp) (μ : MemMap) (y : VPos) (mem : Mem) (a : Z) (i j : N) :
    ¬ LiveValF6 q μ y mem (DVALUE_Base (DVALUE_Pointer (a, some [i, j]))) := by
  rintro ⟨h0, -⟩
  rcases h0 (a, some [i, j]) (by simp [RelF3.dvPtrs]) with ⟨aid, h⟩ | h <;> simp at h

/-- **Mutation**: a provenance-free LLVM2Lean pointer is not `RetValOk6` (the caller's (L4)). -/
theorem not_retValOk6_noprov : ¬ RetValOk6 (.ptr (.noprov 0)) := by
  simp [RetValOk6, RelF3.valNoprov]

/-- **Instance**: a non-pointer LLVM2Lean value is `RetValOk6`. -/
theorem retValOk6_unit : RetValOk6 .unit := rfl

/-- **`RetValOk6V` at `false` is F6a's `RetValOk6`** (reducible, by `rfl`), so `StepF6 … false`'s
`wOk` is F6a's, which reads only `w`. -/
theorem retValOk6V_false (v : dvalue) (w : Val) : RetValOk6V v w false ↔ RetValOk6 w := Iff.rfl

/-- At `true` it is the pairing clause, by `rfl`. -/
theorem retValOk6V_true (v : dvalue) (w : Val) :
    RetValOk6V v w true ↔ WildPairsF6.WildPairV v w := Iff.rfl

/-- **`StepF6` at `false` is F6a's text**: `StepF6G` with `wOk := fun _ w => RetValOk6 w`. -/
example (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module) (o : Orc)
    (q : mcfg dtyp) (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV)
    (cl : SegL) :
    StepF6 F m o q R μ x cv cl false ↔
      (StepF6G (fun μ σ mem => MemF6 μ σ mem false) (VSteps6 q F) (VStep6 q F) F m o R μ x cv cl
        (Equiv.Whole.GlueF4.declFix m) CalleeKeep6Os (fun μ y s => RetK6 q F o μ y s false)
        (fun _ w => RetValOk6 w) (fun mem ps => Equiv.Whole.GlueF6ArgsW.ArgsOKrP6 mem ps false) ∨
      StepF6Lib F m o q R μ x cv cl) := Iff.rfl

/-- **With the default `wOk`, `StepF6G` is still `StepF5G`** at `MemI := MemF3`
(`stepF6G_memF3`, whose statement takes the default `wOk := fun _ _ => True`). -/
example (Ss S1 : VPos → VPos → Prop) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos)
    (cv : SegV) (cl : SegL) :
    StepF6G MemF3 Ss S1 F m o R μ x cv cl id (fun _ _ => True) (fun _ _ _ => True) (fun _ _ => True) ↔
      StepF5G Ss S1 F m o R μ x cv cl :=
  stepF6G_memF3 Ss S1 F m o R μ x cv cl id _ _

/-- **Instance** (rule 6 for `RetValOk6V … true`): an `inttoptr` result returned as `(a, none)`
against `.noprov` (`PtrRel.noprovWild`), the pair `g8_ret.ll`'s `@g` returns, meets it; F6a's
`RetValOk6` refutes the same `w` when unstamped (`not_retValOk6_noprov`). -/
theorem retValOk6V_noprovWild (a : Z) (x : BitVec 64) (res : Option LLVM2Lean.IR.Ptr) (sole : Bool)
    (st : Option LLVM2Lean.IR.I2PStamp) :
    RetValOk6V (DVALUE_Base (DVALUE_Pointer ((a, none) : Equiv.Bridge.VPtr))) (.ptr (.noprov x res sole st))
      true :=
  WildPairsF6.wildPair_noprovWild a x res sole st

/-- **Instance**: a pointer of an allocation against its `.val` (`PtrRel.alloc`) meets it. -/
theorem retValOk6V_alloc (a : Z) (aid : N) (q : LLVM2Lean.IR.Ptr) :
    RetValOk6V (DVALUE_Base (DVALUE_Pointer ((a, some [aid]) : Equiv.Bridge.VPtr))) (.ptr (.val q)) true :=
  WildPairsF6.wildPair_alloc a aid q

/-- **Mutation** (`nullBlockWild`): `(a, none)` against the null block's `.val` is `ValRel`-related
and meets `RetValOk6 · true` (`True`), but not `RetValOk6V … true`. So the strengthening is
load-bearing: it excludes a returned pair that the caller's `EnvRel6 true` would reject. -/
theorem not_retValOk6V_nullBlockWild (ι : PtrMap) (a : Z) :
    let v := DVALUE_Base (DVALUE_Pointer ((a, none) : Equiv.Bridge.VPtr))
    let w := Val.ptr (.val ⟨0, BitVec.ofInt 64 a.toInt, []⟩)
    ValRel ι (.DTYPE_Base .DTYPE_Pointer) v w ∧ RetValOk6 w true ∧ ¬ RetValOk6V v w true :=
  ⟨.ptr _ _ (.nullBlockWild a), trivial, (WildPairsF6.not_wildPair_nullBlockWild ι a).2⟩

/-- **Mutation** (`noprovNil`): `(a, some [])` against `.noprov` is `ValRel`-related and fails
`RetValOk6V … true`. -/
theorem not_retValOk6V_noprovNil (ι : PtrMap) (a : Z) (res : Option LLVM2Lean.IR.Ptr) (sole : Bool) :
    let v := DVALUE_Base (DVALUE_Pointer ((a, some []) : Equiv.Bridge.VPtr))
    let w := Val.ptr (.noprov (BitVec.ofInt 64 a.toInt) res sole)
    ValRel ι (.DTYPE_Base .DTYPE_Pointer) v w ∧ RetValOk6 w true ∧ ¬ RetValOk6V v w true :=
  ⟨.ptr _ _ (.noprovNil a res sole), trivial, (WildPairsF6.not_wildPair_noprovNil ι a res sole).2⟩

/-- **Instance**: a memory where no mapped block is `unnamed` satisfies `UnnamedOk6` (the population's
case: no mapped block is `unnamedAt` at any reached site). -/
theorem unnamedOk6_of_none {q : mcfg dtyp} {μ : MemMap} {st : FusedS} {mem : Mem}
    (h : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → mem.unnamedAt b = false) :
    UnnamedOk6 q μ st mem := by
  intro aid b base hb hu
  rw [h aid b base hb] at hu
  cases hu

/-- **Mutation**: a mapped `unnamed` block whose aid is no `unnamed_addr` aid of `q` (LLVM2Lean marks
it, Vellvm does not) breaks `UnnamedOk6`. -/
theorem not_unnamedOk6 {q : mcfg dtyp} {μ : MemMap} {st : FusedS} {mem : Mem} {aid : N}
    {b : BlockId} {base : Z} (hb : μ.ι.blockOf aid = some (b, base)) (hu : mem.unnamedAt b = true)
    (hn : ¬ UnnamedAid q st aid) : ¬ UnnamedOk6 q μ st mem :=
  fun h => hn (h aid b base hb hu)

/-- **Instance** (rule 6 for `RetUnnamed6`): at a memory where no mapped block is `unnamed`,
`RetUnnamed6` holds at every returning position, whatever state the `ret` ends in. -/
theorem retUnnamed6_of_none {q : mcfg dtyp} {F : FTab} {μ : MemMap} {y : VPos} {mem : Mem}
    (h : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → mem.unnamedAt b = false) :
    RetUnnamed6 q F μ y mem :=
  fun _ _ _ => unnamedOk6_of_none h

/-- **Mutation** (rule 6 for `RetUnnamed6`): if `y`'s `ret` can end in a state where a mapped
`unnamed` block's aid is no `unnamed_addr` aid of `q`, `RetUnnamed6` fails. -/
theorem not_retUnnamed6 {q : mcfg dtyp} {F : FTab} {μ : MemMap} {y : VPos} {mem : Mem}
    {v : dvalue} {st' : FusedS} {aid : N} {b : BlockId} {base : Z}
    (hr : RunsTo F (denote_terminator y.top.term) y.st (.inr v) st')
    (hb : μ.ι.blockOf aid = some (b, base)) (hu : mem.unnamedAt b = true)
    (hn : ¬ UnnamedAid q st' aid) : ¬ RetUnnamed6 q F μ y mem :=
  fun h => not_unnamedOk6 hb hu hn (h v st' hr)

/-- **Instance** (rule 6 for `RetMemPtrs6`): if every byte of Vellvm's memory in every state the
`ret` can end in has no pointer and no allocation id (as in a program that stores no pointer),
`RetMemPtrs6` holds whatever `μ` and LLVM2Lean's memory are. -/
theorem retMemPtrs6_of_noPtrs {q : mcfg dtyp} {F : FTab} {μ : MemMap} {y : VPos} {mem : Mem}
    (h : ∀ (st' : FusedS) (a : Z) (mb : Vellvm.Semantics.MemoryBytes.memory_byte) (o : Option N),
      read_byte_raw_mem (Equiv.Whole.F6.vmem st'.1) a = some (mb, o) →
        MemPtrsF6Defs.mbPtrs mb = [] ∧ GlueF4.mbAids mb = []) :
    RetMemPtrs6 q F μ y mem := fun _ st' _ a _ _ hr _ =>
  MemPtrsF6Defs.memPtrsByte6_int _ _ _ (h st' a _ _ hr).1 (h st' a _ _ hr).2

/-- **Mutation** (rule 6 for `RetMemPtrs6`): if `y`'s `ret` can end in a state whose Vellvm memory
fails `MemPtrsLive6` (e.g. it holds a pointer to an unmapped allocation,
`MemPtrsF6Defs.not_memPtrsLive6_freedHeap_unmapped`), `RetMemPtrs6` fails. -/
theorem not_retMemPtrs6 {q : mcfg dtyp} {F : FTab} {μ : MemMap} {y : VPos} {mem : Mem}
    {v : dvalue} {st' : FusedS}
    (hr : RunsTo F (denote_terminator y.top.term) y.st (.inr v) st')
    (hn : ¬ MemPtrsF6Defs.MemPtrsLive6 μ { y with st := st' } mem) : ¬ RetMemPtrs6 q F μ y mem :=
  fun h => hn (h v st' hr)

/-- **`StepF6G` reads `MemI`**: at `MemI := MemF3` it is `StepF5G` (`stepF6G_memF3`), and its
excused alternative is `StepF5G`'s. -/
theorem stepF6G_excused {MemI : MemMap → VState → Mem → Prop} {Ss S1 : VPos → VPos → Prop}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc}
    {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : Equiv.Whole.RunHypF3.ExcusedVG Ss F x cv) : StepF6G MemI Ss S1 F m o R μ x cv cl :=
  .inr (.inr (.inr (.inr h)))

end Examples

end Equiv.Whole.GlueF6Step
