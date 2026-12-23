import Equiv.Whole.PrefixLockExactThread
import Equiv.Whole.PrefixLockTop

/-!
# The lock over an abstract `J` (statements)

the lock layer only threads `Exact3`, so it
is stated over an abstract position invariant `J` that comes with an `ExactThread`, a
program premise `Kp` (`Kept` or `KeptE`) and a context `Ctx` (`True` or `CtxE`). The E instance is
`J := JE = Exact3E ∧ FreshInv`, `Ctx := CtxE`.

* `InvXJ`/`R_F4XJ`/`logKXJ`/`CallSimXJ`/`ResumeOKJ`/`LkJ`: `InvX`/`R_F4X`/`logKX`/`CallSimX`/
  `ResumeOK`/`Lk` with `J q` in place of `Exact3 q`. Same text otherwise, except that `logKXJ`
  also carries `J` across the return step out of `y`: `CallSimXJ` has no
  `Ctx`/`LocalsLiveF4` at the callee's returning position, so the ret leg (which has them) supplies it.
* `LegCtxK Kp`: `LegCtx` with `Kp p` in place of `Kept p`.
* The leg statements `leg_*_gen_stmt` are the `leg_*_stmt` texts at `LkJ`/`LegCtxK`.
* The three `J`-specific inputs are named hypotheses: the single-step walk `WalkJ_stmt` (instr and
  library intrinsic heads), the converse `ConvJ_stmt`, and layer 1 `KeptBad4 Kp`. The context at the
  lock's positions is `CtxLock Kp Ctx`.
* `prefixLockK_stmt Kp` is `prefixLock_stmt`'s text with `Kp` for `Kept`: `prefixLockK_stmt Kept`
  is `prefixLock_stmt` and `prefixLockK_stmt KeptE` is `prefixLockE_stmt`, both by `rfl`.
* `prefixLock_gen_stmt`: from the `ExactThread`, the four hypotheses and N5, `prefixLockK_stmt Kp`.
* `WalkJOs_stmt`: `WalkJ_stmt` at `MidBlockF4Os`, so the
  OS pin of `R_F4XJ` carries across the walk; `prefixLock_gen_stmt` takes it in place of `WalkJ_stmt`.

Statements only (sorry stubs); the proofs re-parametrise the lock files.
-/

namespace Equiv.Whole.PrefixLockGen

open Equiv.Bridge (MemMap ValRel)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VCaller RunsTo LogExt isCall VMainEntry ArgsPin SegAt)
open Equiv.Whole.GlueF4 (Reach4 VStep4 VSteps4 LibCallStep CalleeKeep4 CalleeKeep4Os EntryPinF4 GenvPin PinF4
  GlobalsInv LibTable withLogG Bad4)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack restL)
open Equiv.Whole.GlueF3 (memAfter StackKept FixedKept LogMatch StackLogged AlignInv)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (MidBlockF4 MidBlockF4Os InvF4)
open Equiv.Whole.UBFreeF4 (Setting BadIntrRange)
open Equiv.Whole.UBFreePrefixLockF4 (BadUB4)
open Equiv.Whole.UBFreeF4Converse4 (IntrUnbound)
open Equiv.Whole.UBFreePrefixLockProofF4 (LUb DoneL SimPos InstrStep CallStep JumpStep RetStep)
open Equiv.Whole.UBFreePrefixLockCallRet (retLockNext)
open Equiv.Whole.PrefixLockL4 (KL resumeK)
open Equiv.Whole.PrefixLockExactThread (ExactThread)
open LLVM2Lean.IR (Module Mem St Event Outcome Ret CallTarget M FnId Label Env)
open FVM (Orc)

set_option autoImplicit false

/-- The position invariant: `Exact3 q` (original) or `JE q` (E: `Exact3E q ∧ FreshInv`). -/
abbrev PosInv : Type 1 := mcfg dtyp → MemMap → VPos → Mem → Prop

/-- `InvX` with `J q` in place of `Exact3 q`'s three conjuncts. -/
def InvXJ (J : PosInv) (q : mcfg dtyp) (genv : rmap dvalue) (μ : MemMap) (d : VDef) (x : VPos)
    (cl : SegL) : Env → Mem → Prop :=
  fun ρ mem => InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem ∧ J q μ x mem ∧ IntrUnbound q genv

/-- At `J := Exact3E`, `InvXJ` is `InvXE` itself (the E instance's `J` is `JE = Exact3E ∧ FreshInv`,
whose `InvXJ` is `InvXE` plus `FreshInv`). (At `J := Exact3` it is `InvX` up to the
association of `Exact3`'s three conjuncts, as an equation: `PrefixLockGenOrig.invXJ_exact3`.) -/
theorem invXJ_E : InvXJ Equiv.Whole.UBFreeF4AllocEndVecE.Exact3E =
    Equiv.Whole.UBFreeF4AllocEndVecE.InvXE := rfl

/-- `R_F4X` at `InvXJ J` (the block relation pinned with the OS state unstarted, as in `R_F4X`). -/
def R_F4XJ (J : PosInv) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) : Prop :=
  SegAt F cv x ∧
  ∃ (d : VDef) (w : FnWit), HeadF1 q ws m F genv w d cv cl ∧
    GlobalsInv μ q genv cl.s0 ∧ Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem ∧ LibTable q F genv ∧
    (Equiv.Whole.RelF4.AtBlockF4Os q μ m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXJ J q genv μ d x cl) (some x) ∨
      Equiv.Whole.RelF4.MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXJ J q genv μ d x cl) (some x))

/-- `logKX` at `J`, plus `J` across a return step out of `y` (the caller's resume `x2` in
`CallSimXJ`; at `J := Exact3` it is `exact_frame`, at the E instance the ret leg gives it by
`ExactThread.step` at `y` then `.pop`). -/
def logKXJ (J : PosInv) (q : mcfg dtyp) (F : FTab) : MemMap → VPos → Mem → Prop :=
  fun μ y mem => Equiv.Whole.GlueF4.HeapRetLog4 q F μ y mem ∧ J q μ y mem ∧
    ∀ x2, VStep4 q F y x2 → x2.callers.length + 1 = y.callers.length → x2.log = y.log → J q μ x2 mem

/-- `CallSimX` at `J` (`logKXJ`, `R_F4XJ`). -/
def CallSimXJ (J : PosInv) (q : mcfg dtyp) (ws : List FnWit) (m : Module) (F : FTab) (genv : rmap dvalue)
    (o : Orc) (μ1 : MemMap) (xc x1 : VPos) (cvc : SegV) (clc : SegL) (dt' : dtyp)
    (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 : FusedS) (s1 : St)
    (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)) :
    Prop :=
  ∀ (μ' : MemMap) (v : dvalue) (w : LLVM2Lean.IR.Val) (st2 : FusedS)
      (fm : Vellvm.Semantics.Implementations.Memory.Frame) (s2 : St) (y : VPos),
    μ1.Le μ' → ValRel μ'.ι dt' v w →
    VSteps4 q F x1 y → y.callers = x1.callers → y.top.code = [] →
    RunsTo F (denote_terminator y.top.term) y.st (.inr v) st2 →
    st2.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
    st2.2.1.2 = st1.2.1.1 :: st1.2.1.2 → st2.2.2 = st1.2.2 → FrameBack s1 s2 → s2.accessFree = true →
    Equiv.Ops.MemF3 μ' (memAfter st1 st2 fm) s2.mem →
    StackKept s1.mem s2.mem → FixedKept s1.mem s2.mem → CalleeKeep4Os s1 s2 →
    LogExt x1.log y.log →
    LogMatch μ' y s2.mem → StackLogged μ' y s2.mem → AlignInv μ' y s2.mem →
    logKXJ J q F μ' y s2.mem →
    ∃ x2 : VPos, VStep4 q F y x2 ∧ x2.callers = xc.callers ∧ LogExt y.log x2.log ∧
      ∃ n < clc.fuel, R_F4XJ J q ws m F genv o μ' x2 { cvc with seg := kV (.inr v), st := retSt st1 st2 fm }
        { clc with run := fun X => kL X (.ret w) s2, fuel := n }

/-- `ResumeOK` at `J` (`CallSimXJ`). -/
def ResumeOKJ (J : PosInv) (q : mcfg dtyp) (ws : List FnWit) (m : Module) (F : FTab) (genv : rmap dvalue)
    (o : Orc) : MemMap → VPos → List VCaller → FusedS → dtyp → St → KL → Prop
  | _, _, [], _, _, _, _ => True
  | μ, z, _ :: cs, sv0, dt0, sl0, K =>
    ∃ (μc μ1 : MemMap) (xc x1 : VPos) (cvc : SegV) (clc : SegL) (dt' : dtyp)
      (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 : FusedS) (s1 : St)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St))
      (K' : KL),
      μ1.Le μ ∧ VSteps4 q F x1 z ∧ x1.callers = z.callers ∧ LogExt x1.log z.log ∧
      sv0 = st1 ∧ dt0 = dt' ∧ sl0 = s1 ∧
      μc.Le μ1 ∧ VSteps4 q F xc x1 ∧ LogExt xc.log x1.log ∧ xc.callers = cs ∧
      CallSimXJ J q ws m F genv o μ1 xc x1 cvc clc dt' kV st1 s1 kL ∧
      K = resumeK m o clc kL K' ∧ (∀ e s, K' (.error e, s) = .ret [] (.error e, s)) ∧
      ResumeOKJ J q ws m F genv o μc xc cs cvc.s0 cvc.dt clc.s0 K'

/-- `Lk` at `J` (`R_F4XJ`, `ResumeOKJ`). -/
def LkJ (J : PosInv) (q : mcfg dtyp) (ws : List FnWit) (m : Module) (F : FTab) (genv : rmap dvalue)
    (o : Orc) (f : FnId) (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val)) (z : VPos) : Prop :=
  ∃ (μ : MemMap) (cv : SegV) (cl : SegL) (evs : List Event) (K : KL),
    R_F4XJ J q ws m F genv o μ z cv cl ∧
    (∀ e s, K (.error e, s) = .ret [] (.error e, s)) ∧
    Equiv.Whole.runL m f args o = FVM.T.prepend evs (restL m o cl >>= K) ∧
    ResumeOKJ J q ws m F genv o μ z z.callers cv.s0 cv.dt cl.s0 K

/-- `LegCtx` with the program premise `Kp` for `Kept`. -/
def LegCtxK (Kp : Equiv.Fragment.Prog → Prop) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
    (ws : List FnWit) (o : Orc) (f : FnId) (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val)) : Prop :=
  Setting p m file ∧ Kp p ∧ CorrWith ws (Equiv.Corr.lower p) m ∧
    Equiv.Whole.startL m file = some (f, args) ∧ Equiv.Whole.LibOk m file o

/-! ## The four `J`-specific inputs (named hypotheses) -/

/-- **Layer 1 under `Kp`**: `kept_bad4`'s statement with `Kp` for `Kept` (`KeptE` keeps every
conjunct `kept_bad4` reads: it drops only `AllocEndVec`). -/
def KeptBad4 (Kp : Equiv.Fragment.Prog → Prop) : Prop :=
  ∀ (p : Equiv.Fragment.Prog), Kp p → ∀ (F : FTab) (x : VPos), Reach4 p F x →
    Bad4 (Equiv.Corr.lower p) F x →
    BadUB4 (Equiv.Corr.lower p) F x ∧
      ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG (Equiv.Corr.lower p) x) ∧ ¬ BadIntrRange F x

/-- **The context at the lock's positions**: a lock position `z` that simulates a `Reach4` position
has `Ctx`. At the original instance `Ctx := True`; at the E instance it is `ctxE_lock_stmt` (with
`KeptE`). -/
def CtxLock (Kp : Equiv.Fragment.Prog → Prop) (Ctx : mcfg dtyp → FTab → VPos → Prop) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (F : FTab) (x z : VPos),
    Setting p m file → Kp p → Reach4 p F x → SimPos F x z → Ctx (Equiv.Corr.lower p) F z

/-- **The walk at `J`, one `VStep4`, at a `Ctx` position** (premise): `walkStep4X1_stmt` with
`InvXJ J`, the program premises `Setting`/`Kp` (they give `InF4D`/`InF4L`, `AllocSzOk(E)`, `f4?`,
`AllocEndVecElem`), and `Ctx x`. At `J := Exact3` it is `walkStep4X1` (no `Ctx` needed); at
`J := JE` it is `walkStep4XE_lock_stmt` (`FreshInv` for `FreshCtx`). -/
def WalkJ_stmt (Kp : Equiv.Fragment.Prog → Prop) (J : PosInv)
    (Ctx : mcfg dtyp → FTab → VPos → Prop) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (ws : List FnWit)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc),
    Setting p m file → Kp p → CorrWith ws (Equiv.Corr.lower p) m →
    ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    Ctx (Equiv.Corr.lower p) F x →
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
    Equiv.Whole.GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem →
    LibTable (Equiv.Corr.lower p) F genv →
    MidBlockF4 (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (InvXJ J (Equiv.Corr.lower p) genv μ d x cl) (some x) →
    ∀ (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp), x.top.code = i :: c →
    Equiv.Whole.RelF4.isUCall i = false → (∀ n, o.int n ≠ 1) →
    (∃ μ' x', μ.Le μ' ∧ VStep4 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 (Equiv.Corr.lower p) μ' F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        cv cl (InvXJ J (Equiv.Corr.lower p) genv μ' d x' cl) (some x')) ∨
    LUb cl ∨ Bad4 (Equiv.Corr.lower p) F x

/-- **`WalkJ_stmt` with the OS pin**: the same premise with
`MidBlockF4Os` for `MidBlockF4`, at the start and on the ok side, so that `R_F4XJ`'s pinned block
state (`s.os.started = false`) carries across the walk. At `J := Exact3` it is
`PrefixLockWalk1Wire.walkStep4X1Os_wired`; at `J := JE` it is `PrefixLockTopE.walkStep4XE_lock_os_stmt`. -/
def WalkJOs_stmt (Kp : Equiv.Fragment.Prog → Prop) (J : PosInv)
    (Ctx : mcfg dtyp → FTab → VPos → Prop) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (ws : List FnWit)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc),
    Setting p m file → Kp p → CorrWith ws (Equiv.Corr.lower p) m →
    ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    Ctx (Equiv.Corr.lower p) F x →
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
    Equiv.Whole.GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem →
    LibTable (Equiv.Corr.lower p) F genv →
    MidBlockF4Os (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (InvXJ J (Equiv.Corr.lower p) genv μ d x cl) (some x) →
    ∀ (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp), x.top.code = i :: c →
    Equiv.Whole.RelF4.isUCall i = false → (∀ n, o.int n ≠ 1) →
    (∃ μ' x', μ.Le μ' ∧ VStep4 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4Os (Equiv.Corr.lower p) μ' F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        cv cl (InvXJ J (Equiv.Corr.lower p) genv μ' d x' cl) (some x')) ∨
    LUb cl ∨ Bad4 (Equiv.Corr.lower p) F x

/-- **The converse at `J`** (premise): `converse4_stmt` with `InvXJ J` and the program premises.
At `J := Exact3` it is `converse4`; at `J := JE` it is `converse4E_stmt` (dropping `FreshInv`). -/
def ConvJ_stmt (Kp : Equiv.Fragment.Prog → Prop) (J : PosInv) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (ws : List FnWit)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc),
    Setting p m file → Kp p → CorrWith ws (Equiv.Corr.lower p) m →
    ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
    Equiv.Whole.GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem →
    LibTable (Equiv.Corr.lower p) F genv →
    MidBlockF4 (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (InvXJ J (Equiv.Corr.lower p) genv μ d x cl) (some x) →
    BadUB4 (Equiv.Corr.lower p) F x →
    ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG (Equiv.Corr.lower p) x) → ¬ BadIntrRange F x →
    ∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s')

/-! ## The legs at `J` (statements: the `leg_*_stmt` texts at `LkJ J`, `LegCtxK Kp`) -/

def leg_entry_gen_stmt (Kp : Equiv.Fragment.Prog → Prop) (J : PosInv) : Prop :=
  ∀ p m file, Setting p m file → Kp p →
    ∃ f args, Equiv.Whole.startL m file = some (f, args) ∧
      ∀ ws o, LegCtxK Kp p m file ws o f args →
      ∀ (F : FTab) fv a s0 (x0 : VPos),
        TauTo (Equiv.Whole.runV p)
          (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) →
        VMainEntry (Equiv.Corr.lower p) F fv a s0 x0 →
        EntryPinF4 (Equiv.Corr.lower p) s0 → GenvPin (Equiv.Corr.lower p) s0 → ArgsPin a →
        PinF4 (Equiv.Corr.lower p) F s0 a →
        DoneL m f args o ∨ LkJ J (Equiv.Corr.lower p) ws m F x0.st.2.2 o f args x0

def leg_instr_gen_stmt (Kp : Equiv.Fragment.Prog → Prop) (J : PosInv) : Prop :=
  ∀ p m file ws o f args, LegCtxK Kp p m file ws o f args → ∀ (F : FTab) (genv : rmap dvalue),
  ∀ x x' z, Reach4 p F x → LkJ J (Equiv.Corr.lower p) ws m F genv o f args z → SimPos F x z →
    InstrStep (Equiv.Corr.lower p) F x x' →
    DoneL m f args o ∨ ∃ z', InstrStep (Equiv.Corr.lower p) F z z' ∧ LkJ J (Equiv.Corr.lower p) ws m F genv o f args z'

def leg_jump_gen_stmt (Kp : Equiv.Fragment.Prog → Prop) (J : PosInv) : Prop :=
  ∀ p m file ws o f args, LegCtxK Kp p m file ws o f args → ∀ (F : FTab) (genv : rmap dvalue),
  ∀ x x' z, Reach4 p F x → LkJ J (Equiv.Corr.lower p) ws m F genv o f args z → SimPos F x z →
    JumpStep (Equiv.Corr.lower p) F x x' →
    DoneL m f args o ∨ ∃ z', JumpStep (Equiv.Corr.lower p) F z z' ∧ LkJ J (Equiv.Corr.lower p) ws m F genv o f args z'

def leg_call_gen_stmt (Kp : Equiv.Fragment.Prog → Prop) (J : PosInv) : Prop :=
  ∀ p m file ws o f args, LegCtxK Kp p m file ws o f args → ∀ (F : FTab) (genv : rmap dvalue),
  ∀ x x' z, Reach4 p F x → LkJ J (Equiv.Corr.lower p) ws m F genv o f args z → SimPos F x z →
    CallStep (Equiv.Corr.lower p) F x x' → x'.st.2.2 = x.st.2.2 →
    DoneL m f args o ∨ ∃ z', LkJ J (Equiv.Corr.lower p) ws m F genv o f args z' ∧ SimPos F x' z'

def leg_ret_gen_stmt (Kp : Equiv.Fragment.Prog → Prop) (J : PosInv) : Prop :=
  ∀ p m file ws o f args, LegCtxK Kp p m file ws o f args → ∀ (F : FTab) (genv : rmap dvalue),
  ∀ x x' z, Reach4 p F x → LkJ J (Equiv.Corr.lower p) ws m F genv o f args z → SimPos F x z →
    RetStep (Equiv.Corr.lower p) F x x' → x'.st.2.2 = x.st.2.2 →
    DoneL m f args o ∨ LkJ J (Equiv.Corr.lower p) ws m F genv o f args (retLockNext z x')

def leg_lib_gen_stmt (Kp : Equiv.Fragment.Prog → Prop) (J : PosInv) : Prop :=
  ∀ p m file ws o f args, LegCtxK Kp p m file ws o f args → ∀ (F : FTab) (genv : rmap dvalue),
  ∀ x x' z, Reach4 p F x → LkJ J (Equiv.Corr.lower p) ws m F genv o f args z → SimPos F x z →
    LibCallStep F x x' → Equiv.Whole.GlueF4.LibHeadOK (Equiv.Corr.lower p) x →
    DoneL m f args o ∨ ∃ z', LibCallStep F z z' ∧ LkJ J (Equiv.Corr.lower p) ws m F genv o f args z'

/-! ## The top -/

/-- `prefixLock_stmt`'s text with `Kp` for `Kept`. `prefixLockK_stmt Kept` is
`UBFreePrefixLockF4.prefixLock_stmt` and `prefixLockK_stmt KeptE` is
`UBFreeF4AllocEndVecE.prefixLockE_stmt` (both `rfl`). -/
def prefixLockK_stmt (Kp : Equiv.Fragment.Prog → Prop) : Prop :=
  ∀ p m file, Setting p m file → Kp p →
    ∃ f args, Equiv.Whole.startL m file = some (f, args) ∧
      ∀ o, Equiv.Whole.LibOk m file o → ∀ F x, Reach4 p F x → BadUB4 (Equiv.Corr.lower p) F x →
        ∃ evs why s, Equiv.Whole.runL m f args o = .ret evs (.error (.ub why), s)

theorem prefixLockK_kept :
    prefixLockK_stmt Equiv.Whole.UBFreeF4.Kept = Equiv.Whole.UBFreePrefixLockF4.prefixLock_stmt := rfl

theorem prefixLockK_keptE :
    prefixLockK_stmt Equiv.Whole.UBFreeF4.KeptE = Equiv.Whole.UBFreeF4AllocEndVecE.prefixLockE_stmt := rfl

/-- **The lock at `J`** (statement). `prefixLockE_of` instantiates it at `Kp := KeptE`, `J := JE`,
`Ctx := CtxE` (option (J), `exactThread_E`, `ctxE_lock_stmt`). -/
def prefixLock_gen_stmt : Prop :=
  ∀ (Kp : Equiv.Fragment.Prog → Prop) (J : PosInv) (Ctx : mcfg dtyp → FTab → VPos → Prop),
    (∀ p F, ExactThread p F (Ctx (Equiv.Corr.lower p) F) (J (Equiv.Corr.lower p))) →
    KeptBad4 Kp → CtxLock Kp Ctx → WalkJOs_stmt Kp J Ctx → ConvJ_stmt Kp J →
    (∀ p m file, Setting p m file → ∀ F, Equiv.Whole.PrefixLockRetLeg.RetResumeN5 p F) →
    prefixLockK_stmt Kp

-- `prefixLock_gen : prefixLock_gen_stmt` is proved in `PrefixLockGenTop.lean` (same name), from
-- the leg files that import this one.

end Equiv.Whole.PrefixLockGen
