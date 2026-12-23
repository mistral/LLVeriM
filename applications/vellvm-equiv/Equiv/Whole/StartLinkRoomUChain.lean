import Equiv.Whole.StartLinkRoomUStack
import Equiv.Whole.StartLinkRoomUExtract
import Equiv.Whole.StartLinkRoomUArith
import Equiv.Whole.ArgvStrChainEnv
import Equiv.Whole.StartLinkStepMem
import Equiv.Whole.StartLinkOrc

/-!
# The chain `ChainF4` (skeleton: definitions, case Props, assembly)

Step 1 of `RoomU`'s route at an arbitrary oracle (`reachL_lockPairAt_stmt`): at every configuration
of the unlinked run of `main` at any oracle `oU` with `LibOk m file oU`, a related Vellvm `Reach4`
position. Under (4) the unlinked oracle is `o` itself; `reachL_lockPair_of_at` gives the
`orcPrime` form (`StartLinkRoomULock.reachL_lockPair_stmt`) through `StartLinkOrc.libOk_orcOf`.

The chain is F6's `ArgvStrEq.ChainF6` (ArgvStrChain.lean) over F4's names:
* positions `AtF4R`/`MidF4R` (`R_F4`'s `AtBlockF4At`/`MidBlockF4At` at pinned witnesses, with
  `Reach4 p F x` and the os pin), `FrameF4At`;
* links: F6's `ArgvStrEq.Link`/`LinkSeg` (reused);
* `CallF4c` (pending call), `CallResumeF4`/`RetF4At` (`StepF3G` alternatives 4 and 1 at F4),
  `CallerAt4`, `StackF4` (= `StackF4G` at `CallerAt4`, `stackMove4G` applies),
  `RetF4Seg`/`RetF4Decl`/`RetF4`;
* `ChainAt4`, `ChainF4`; its env arm carries the pending-malloc pin
  (`e.started = false → e.exit = none → e.sys = none → l = [] ∧ s = s0 ∧ e = envOf c d dc`).

The cases (each a named Prop, `ChainStepIn4 K`): start `ChainStart4`, `ChainStep2Plain4`,
`ChainStep2Intr4`, `ChainStep3_4`, `ChainStep4Def4`/`ChainStep4Ext4`/`ChainStep4Enter4` (case 4's
three arms; `chainStep4_of_arms` assembles them), `ChainStep5_4`, `ChainStep6_4`, coverage
`ChainCover4`, `AccessFree4` (`PlainActs.AccessFree4_stmt` text), the entry
`EntryExists4`. `chainF4_of_cases` assembles `ChainStmt4`. The extraction Props `ExtractAlloca4`,
`ExtractMalloc4` turn `ChainStmt4` into `reachL_lockPairAt_stmt` / `reachL_lockPairMallocAt_stmt`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUChain

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open Equiv.Bridge (PtrMap MemMap ValRel)
open Equiv.Ops (MemF3)
open Equiv.Corr (CorrWith FnWit VDef)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack)
open Equiv.Whole.GlueF3 (memAfter LogMatch StackKept FixedKept StackLogged AlignInv)
open Equiv.Whole.RunHypF3 (FTab VPos RunsTo LogExt SegAt AllocaCount declAlign)
open Equiv.Whole.GlueF4 (VSteps4 VStep4 CalleeKeep4Os HeapRetLog4 GlobalsInv LibTable Reach4)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (InvF4)
open Equiv.Whole.LibOkExactF4Stmt (AtBlockF4At MidBlockF4At)
open Equiv.Whole.ArgvStrEq (Link LinkSeg headInst CallSuspPin EnvPending envOf)
open Equiv.Whole (ReachL mainSetupG)
open Equiv.Whole.StartLinkStepMem (Hyp)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## 1. Positions at pinned witnesses -/

/-- **The F4 lock at a pinned block entry** (F6's `AtF6R` over `AtBlockF4At`): `R_F4`'s pieces at
label `lb`, registers `ρ`, state `s`, the os unstarted, and `x` a `Reach4` position. -/
def AtF4R (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab) (genv : rmap dvalue)
    (o : Orc) (lb : Label) (ρ : Env) (s : St) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) :
    Prop :=
  SegAt F cv x ∧ ∃ (d : VDef) (w : FnWit) (b : Block),
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl ∧
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 ∧
    Equiv.Whole.GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem ∧
    LibTable (Equiv.Corr.lower p) F genv ∧
    AtBlockF4At (Equiv.Corr.lower p) μ m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b ρ s ∧
    s.os.started = false ∧ Reach4 p F x

/-- **The F4 lock at a pinned mid-block position** (F6's `MidF6R` over `MidBlockF4At`): label `lb`,
executed prefix `isp`, registers `ρ`, state `s`, the os unstarted, `x` a `Reach4` position. -/
def MidF4R (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab) (genv : rmap dvalue)
    (o : Orc) (lb : Label) (isp : List Inst) (ρ : Env) (s : St) (μ : MemMap) (x : VPos) (cv : SegV)
    (cl : SegL) : Prop :=
  SegAt F cv x ∧ ∃ (d : VDef) (w : FnWit) (b : Block) (isr : List Inst),
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl ∧
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 ∧
    Equiv.Whole.GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem ∧
    LibTable (Equiv.Corr.lower p) F genv ∧
    MidBlockF4At (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv
      cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s ∧
    s.os.started = false ∧ Reach4 p F x

/-- **A running function frame's position** (F6's `FrameF6At`): `MidF4R` at `fr.blk`, a prefix of
length `fr.pc`, registers `fr.env`, for the function `fr.fn`, its segment agreeing with `lk`. -/
def FrameF4At (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab)
    (genv : rmap dvalue) (o : Orc) (μ : MemMap) (x : VPos) (lk : Link) (fr : FnFrame) (s : St) :
    Prop :=
  ∃ (cv : SegV) (cl : SegL) (isp : List Inst), LinkSeg lk cv cl ∧ cl.f = fr.fn ∧
    isp.length = fr.pc ∧ MidF4R p ws m F genv o fr.blk isp fr.env s μ x cv cl

/-! ## 2. Calls, callers, returns -/

/-- **A pending call** `c` at state `s` (F6's `CallF6` over F4): a defined callee is entered at
block 0 (`AtF4R`, `enterSt`, `StepF3G` alternative 4's entry conditions); a declaration callee is
the suspended caller `fc` at its `call` (`MidF4R`, the decl link). -/
def CallF4c (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab)
    (genv : rmap dvalue) (o : Orc) (μ : MemMap) (x : VPos) (lk : Link) (c : CallTarget) (s : St) :
    Prop :=
  match c.code with
  | .fn g =>
      c.site = {} ∧ ∃ (fng : Func), m.funcs[g]? = some fng ∧ entryOKr {} fng c.args {} = true ∧
        rootsNeeded {} fng {} c.args = false ∧
        Equiv.Whole.GlueF3.ArgsOKrP s.mem (argPairs fng.paramAttrs c.args) ∧ NorecOK m g s ∧
        ∃ (cv : SegV) (cl : SegL), LinkSeg lk cv cl ∧ cl.f = g ∧
          AtF4R p ws m F genv o 0 c.args.toArray
            (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s) μ x cv cl
  | .decl d =>
      ∃ (sv : FusedS) (sl : St) (dt : dtyp) (fc : FnFrame), lk = .decl c s sv sl dt fc ∧
        ∃ (cv : SegV) (cl : SegL) (isp : List Inst) (c' : LLVM2Lean.IR.Call),
          cv.s0 = sv ∧ cl.s0 = sl ∧ cv.dt = dt ∧ cl.f = fc.fn ∧ isp.length = fc.pc ∧
          headInst m fc = some (.call c') ∧ c'.callee = .external d ∧
          (haveI : Who := Who.main; (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run o s) =
            .ret [] (.ok (.inl c), s) ∧
          MidF4R p ws m F genv o fc.blk isp fc.env s μ x cv cl
  | .block .. => False

/-- **The resume closure of an F4 call** (`StepF3G`'s alternative 4, last conjunct, at `VSteps4`/
`VStep4`/`CalleeKeep4Os`/`HeapRetLog4`; F6's `CallResumeF6`). -/
def CallResumeF4 (q : mcfg dtyp) (F : FTab) (Rr : MemMap → VPos → SegV → SegL → Val → St → Prop)
    (μ1 : MemMap) (x x1 : VPos) (cv : SegV) (cl : SegL) (dt' : dtyp)
    (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 : FusedS) (s1 : St)
    (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)) :
    Prop :=
  ∀ (μ' : MemMap) (v : dvalue) (w : Val) (st2 : FusedS)
      (fm : Vellvm.Semantics.Implementations.Memory.Frame) (s2 : St) (y : VPos),
    μ1.Le μ' → ValRel μ'.ι dt' v w →
    VSteps4 q F x1 y → y.callers = x1.callers → y.top.code = [] →
    RunsTo F (denote_terminator y.top.term) y.st (.inr v) st2 →
    st2.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
    st2.2.1.2 = st1.2.1.1 :: st1.2.1.2 → st2.2.2 = st1.2.2 → FrameBack s1 s2 → s2.accessFree = true →
    MemF3 μ' (memAfter st1 st2 fm) s2.mem →
    StackKept s1.mem s2.mem → FixedKept s1.mem s2.mem → CalleeKeep4Os s1 s2 →
    LogExt x1.log y.log →
    LogMatch μ' y s2.mem → StackLogged μ' y s2.mem → AlignInv μ' y s2.mem → HeapRetLog4 q F μ' y s2.mem →
    ∃ x2 : VPos, VStep4 q F y x2 ∧ x2.callers = x.callers ∧ LogExt y.log x2.log ∧
      ∃ n < cl.fuel, Rr μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n } w s2

/-- **The return clause, F4** (`StepF3G`'s alternative 1 at F4). -/
def RetF4At (q : mcfg dtyp) (F : FTab) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) : Prop :=
  ∃ (v : dvalue) (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap),
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) ∧
    Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
    (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) ∧
    FrameBack cl.s0 s' ∧ μ.Le μ' ∧ ValRel μ'.ι cv.dt v w ∧
    (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
      MemF3 μ' (memAfter cv.s0 st' fm) s'.mem) ∧
    StackKept cl.s0.mem s'.mem ∧ FixedKept cl.s0.mem s'.mem ∧
    CalleeKeep4Os cl.s0 s' ∧ s'.accessFree = true ∧
    ∃ y : VPos, VSteps4 q F x y ∧ y.callers = x.callers ∧ y.top.code = [] ∧
      RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' ∧
      LogExt x.log y.log ∧ LogMatch μ' y s'.mem ∧ StackLogged μ' y s'.mem ∧
      AlignInv μ' y s'.mem ∧ HeapRetLog4 q F μ' y s'.mem

/-- **The resumed caller's relation** (F6's `CallerRr`): `MidF4R` after the call `c`, with the
returned value pushed. -/
def CallerRr4 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab)
    (genv : rmap dvalue) (o : Orc) (fr : FnFrame) (isp : List Inst) (c : LLVM2Lean.IR.Call) :
    MemMap → VPos → SegV → SegL → Val → St → Prop :=
  fun μ' x2 cv2 cl2 w2 s2 =>
    MidF4R p ws m F genv o fr.blk (isp ++ [.call c]) (fr.env.push w2) s2 μ' x2 cv2 cl2

/-- **A suspended caller's clause, by the top frame's link** (F6's `CallerAt`; the `At` argument
of `StackF4G`, argument order `μ0 x1 xc lkc fr lk`). The fn arm
`VSteps4 xc x1`, `LogExt`, `LinkSeg lkc`, `CallSuspPin`, `CallResumeF4` at `CallerRr4` (no cursor
pin); decl arm `x1 = xc ∧ fr = fc ∧` the `lkc` tie; base arm `False`. -/
def CallerAt4 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab)
    (genv : rmap dvalue) (o : Orc) (μ0 : MemMap) (x1 xc : VPos) (lkc : Link) (fr : FnFrame) :
    Link → Prop
  | .fn st1 s1 dt' => VSteps4 (Equiv.Corr.lower p) F xc x1 ∧ LogExt xc.log x1.log ∧
      ∃ (cv : SegV) (cl : SegL) (isp : List Inst) (c : LLVM2Lean.IR.Call)
        (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue))
        (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
        LinkSeg lkc cv cl ∧ cl.f = fr.fn ∧ isp.length = fr.pc ∧
        (haveI : Who := Who.main; CallSuspPin o m fr c) ∧
        CallResumeF4 (Equiv.Corr.lower p) F (CallerRr4 p ws m F genv o fr isp c) μ0 xc x1 cv cl
          dt' kV st1 s1 kL
  | .decl _ _ sv sl dt fc => x1 = xc ∧ fr = fc ∧
      ∀ (cv : SegV) (cl : SegL), cv.s0 = sv → cl.s0 = sl → cv.dt = dt → LinkSeg lkc cv cl
  | .base => False

/-- **The suspended frames** (F6's `StackF6`): `StackF4G` at `CallerAt4`, the start
frame at the bottom in exit processing. -/
abbrev StackF4 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab)
    (genv : rmap dvalue) (o : Orc) (μ : MemMap) (x : VPos) (lk : Link) (st : List CallFrame) : Prop :=
  StackF4G (Equiv.Corr.lower p) F (CallerAt4 p ws m F genv o) (fun e => e.exit.isSome = true) μ x lk st

/-- **`StackMove4`**: the instance of `stackMove4G` at `CallerAt4`. -/
theorem stackMove4 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab)
    (genv : rmap dvalue) (o : Orc) :
    StackMove4G (Equiv.Corr.lower p) F (CallerAt4 p ws m F genv o) (fun e => e.exit.isSome = true) :=
  stackMove4G _ _

/-- **The return clause at a function link** (F6's `RetF6Seg`; `RetSeg4`). -/
def RetF4Seg (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab)
    (genv : rmap dvalue) (μ : MemMap) (x : VPos) (lk : Link) (r : Ret) (s : St) : Prop :=
  ∃ (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL), LinkSeg lk cv cl ∧
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl ∧ SegAt F cv x ∧ Reach4 p F x ∧
    RetF4At (Equiv.Corr.lower p) F μ x cv cl ∧ ∀ X, cl.run X = .ret [] (.ok (.inr r), s)

/-- **The return clause at a declaration link** (F6's `RetF6Decl`): the suspended caller `fc`
resumed with the returned value `w`. -/
def RetF4Decl (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab)
    (genv : rmap dvalue) (o : Orc) (μ : MemMap) (x : VPos) (sv : FusedS) (sl : St) (dt : dtyp)
    (fc : FnFrame) (r : Ret) (s : St) : Prop :=
  ∃ w, r = .ret w ∧ (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o) s w) ∧
    ∃ (cv' : SegV) (cl' : SegL) (isp : List Inst) (c' : LLVM2Lean.IR.Call),
    cl'.f = fc.fn ∧ isp.length = fc.pc ∧
    MidF4R p ws m F genv o fc.blk (isp ++ [.call c']) (fc.env.push w) s μ x cv' cl' ∧
    cv'.s0 = sv ∧ cl'.s0 = sl ∧ cv'.dt = dt

/-- **A returned frame** (F6's `RetF6`), by link. -/
def RetF4 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab)
    (genv : rmap dvalue) (o : Orc) (μ : MemMap) (x : VPos) : Link → Ret → St → Prop
  | .base, r, s => RetF4Seg p ws m F genv μ x .base r s
  | .fn st1 s1 dt', r, s => RetF4Seg p ws m F genv μ x (.fn st1 s1 dt') r s
  | .decl _ _ sv sl dt fc, r, s => RetF4Decl p ws m F genv o μ x sv sl dt fc r s

/-! ## 3. The invariant -/

/-- **The context**: the correspondence, the fragment and the run hypothesis. -/
def ChainCtx4 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) : Prop :=
  CorrWith ws (Equiv.Corr.lower p) m ∧ Equiv.Fragment.InF4 p ∧ Equiv.Whole.GlueF4.RunHypF4 p

/-- **The configuration's clause at `μ`, `x`, link `lk`**, by machine state (F6's `ChainAt`). The
env arm's acting alternative carries the pending-call pin: an env frame
not yet started, exited or in a system call is the call's own frame at the call's state. -/
def ChainAt4 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab)
    (genv : rmap dvalue) (o : Orc) (μ : MemMap) (x : VPos) (lk : Link) : MCfg → Prop
  | (.exec (.fn fr) st, s) =>
      FrameF4At p ws m F genv o μ x lk fr s ∧ StackF4 p ws m F genv o μ x lk st
  | (.call c st, s) => CallF4c p ws m F genv o μ x lk c s ∧ StackF4 p ws m F genv o μ x lk st
  | (.exec (.env e) st, s) =>
      (∃ c s0 l d sv sl dt fc, c.code = .decl d ∧ lk = .decl c s0 sv sl dt fc ∧
        CallF4c p ws m F genv o μ x lk c s0 ∧ EnvPending m o c s0 l e s ∧
        (∃ dc, m.decls[d]? = some dc ∧
          (e.started = false → e.exit = none → e.sys = none → l = [] ∧ s = s0 ∧ e = envOf c d dc)) ∧
        StackF4 p ws m F genv o μ x lk st) ∨
        (st = [] ∧ e.exit.isSome = true)
  | (.ret r st, s) =>
      (RetF4 p ws m F genv o μ x lk r s ∧ StackF4 p ws m F genv o μ x lk st) ∨ st = []

/-- **Chain invariant `ChainF4`** at a configuration `y` of the unlinked run at oracle `o`. -/
def ChainF4 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab)
    (genv : rmap dvalue) (o : Orc) (y : MCfg) : Prop :=
  ∃ (μ : MemMap) (x : VPos) (lk : Link), ChainCtx4 p ws m ∧ ChainAt4 p ws m F genv o μ x lk y

/-! ## 4. The cases -/

/-- Case 2, plain: a running frame at a non-call instruction. -/
def ChainCase2Plain (m : Module) (y : MCfg) : Prop :=
  ∃ fr st i, y.1 = .exec (.fn fr) st ∧ headInst m fr = some i ∧ ∀ c, i ≠ .call c

/-- Case 2, intrinsic: a running frame at a call of an intrinsic (memcpy/memmove/memset). -/
def ChainCase2Intr (m : Module) (y : MCfg) : Prop :=
  ∃ fr st c ii, y.1 = .exec (.fn fr) st ∧ headInst m fr = some (.call c) ∧ c.callee = .intrinsic ii

/-- Case 4, defined callee: a running frame at a call of a definition. -/
def ChainCase4Def (m : Module) (y : MCfg) : Prop :=
  ∃ fr st c g, y.1 = .exec (.fn fr) st ∧ headInst m fr = some (.call c) ∧ c.callee = .defined g

/-- Case 4, external callee: a running frame at a call of a declaration. -/
def ChainCase4Ext (m : Module) (y : MCfg) : Prop :=
  ∃ fr st c d, y.1 = .exec (.fn fr) st ∧ headInst m fr = some (.call c) ∧ c.callee = .external d

/-- Case 4, entry: a pending call of a definition. -/
def ChainCase4Enter (y : MCfg) : Prop :=
  ∃ c st g, y.1 = .call c st ∧ c.code = .fn g

/-- **The setting**: `Hyp` and `ArgcFileOk` (RoomU's premises), witnesses `ws`, and Vellvm's table
`F` and globals `genv` of `p`'s main entry (`Reach4`'s entry with `VSteps4` refl). -/
def ChainSetting4 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m lm : Module) (file : String)
    (f : FnId) (args : M (List Val)) (o : Orc) (F : FTab) (genv : rmap dvalue) : Prop :=
  Hyp p m lm file f args o ∧ Equiv.Whole.GlueF3.ArgcFileOk m file ∧
    CorrWith ws (Equiv.Corr.lower p) m ∧
    ∃ fv a s0 x0, TauTo (Equiv.Whole.runV p)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) ∧
      Equiv.Whole.RunHypF3.VMainEntry (Equiv.Corr.lower p) F fv a s0 x0 ∧
      Equiv.Whole.GlueF4.EntryPinF4 (Equiv.Corr.lower p) s0 ∧
      Equiv.Whole.GlueF4.GenvPin (Equiv.Corr.lower p) s0 ∧ Equiv.Whole.RunHypF3.ArgsPin a ∧
      Equiv.Whole.GlueF4.PinF4 (Equiv.Corr.lower p) F s0 a ∧ genv = s0.2.2

/-- **The entry exists**: under RoomU's premises, some setting. -/
def EntryExists4 : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Hyp p m lm file f args o → Equiv.Whole.GlueF3.ArgcFileOk m file →
    ∃ ws F genv, ChainSetting4 p ws m lm file f args o F genv

/-- **Case 1 (start)**: the first configuration is related, at any `LibOk` oracle. -/
def ChainStart4 : Prop :=
  ∀ p ws m lm file f args o F genv, ChainSetting4 p ws m lm file f args o F genv →
    ∀ (oU : Orc), LibOk m file oU →
    ∀ (l : List Event) (c : CallTarget) (s : St),
      (mainSetupG m f args).run oU St.init = .ret l (.ok c, s) →
      ChainF4 p ws m F genv oU (.call c rootStack, s)

/-- **A chain step in the case `K`**: from a related, reached, `accessFree` configuration, a machine
step in `K` that continues reaches a related configuration, at any `LibOk` oracle. -/
def ChainStepIn4 (K : Module → MCfg → Prop) : Prop :=
  ∀ p ws m lm file f args o F genv, ChainSetting4 p ws m lm file f args o F genv →
    ∀ (oU : Orc), LibOk m file oU →
    ∀ (y y' : MCfg) (l' : List Event),
      ReachL m f args oU y → ChainF4 p ws m F genv oU y → y.2.accessFree = true → K m y →
      machineT {} m oU y = .ret l' (.inl y') → ChainF4 p ws m F genv oU y'

/-- Case 2, plain. -/
def ChainStep2Plain4 : Prop := ChainStepIn4 ChainCase2Plain
/-- Case 2, intrinsic. -/
def ChainStep2Intr4 : Prop := ChainStepIn4 ChainCase2Intr
/-- Case 3, terminators. -/
def ChainStep3_4 : Prop := ChainStepIn4 Equiv.Whole.ArgvStrEq.ChainCase3
/-- Case 4, call of a definition. -/
def ChainStep4Def4 : Prop := ChainStepIn4 ChainCase4Def
/-- Case 4, call of a declaration. -/
def ChainStep4Ext4 : Prop := ChainStepIn4 ChainCase4Ext
/-- Case 4, entry of a pending defined call. -/
def ChainStep4Enter4 : Prop := ChainStepIn4 fun _ y => ChainCase4Enter y
/-- Case 4 (the union of its three arms). -/
def ChainStep4_4 : Prop := ChainStepIn4 Equiv.Whole.ArgvStrEq.ChainCase4
/-- Case 5, resume. -/
def ChainStep5_4 : Prop := ChainStepIn4 fun _ y => Equiv.Whole.ArgvStrEq.ChainCase5 y
/-- Case 6, declarations and env frames. -/
def ChainStep6_4 : Prop := ChainStepIn4 fun _ y => Equiv.Whole.ArgvStrEq.ChainCase6 y

/-- **Coverage**: every continuing step from a related, reached configuration is in a case. -/
def ChainCover4 : Prop :=
  ∀ p ws m lm file f args o F genv, ChainSetting4 p ws m lm file f args o F genv →
    ∀ (oU : Orc), LibOk m file oU →
    ∀ (y y' : MCfg) (l' : List Event),
      ReachL m f args oU y → ChainF4 p ws m F genv oU y →
      machineT {} m oU y = .ret l' (.inl y') →
      ChainCase2Plain m y ∨ ChainCase2Intr m y ∨ Equiv.Whole.ArgvStrEq.ChainCase3 m y ∨
        Equiv.Whole.ArgvStrEq.ChainCase4 m y ∨ Equiv.Whole.ArgvStrEq.ChainCase5 y ∨
        Equiv.Whole.ArgvStrEq.ChainCase6 y

/-- **`accessFree` at every unlinked reached configuration** (`PlainActs.AccessFree4_stmt`,
verbatim; proved as `accessFree4`). -/
def AccessFree4 : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Hyp p m lm file f args o →
  ∀ (o' : Orc) x, ReachL m f args o' x → x.2.accessFree = true

/-- **`ChainF4` at every reached configuration** (the assembly's statement). -/
def ChainStmt4 : Prop :=
  ∀ p ws m lm file f args o F genv, ChainSetting4 p ws m lm file f args o F genv →
    ∀ (oU : Orc), LibOk m file oU →
    ∀ y, ReachL m f args oU y → ChainF4 p ws m F genv oU y

/-! ## 5. Assembly -/

/-- **Case 4 from its three arms.** -/
theorem chainStep4_of_arms (hD : ChainStep4Def4) (hE : ChainStep4Ext4) (hN : ChainStep4Enter4) :
    ChainStep4_4 := by
  intro p ws m lm file f args o F genv hS oU hL y y' l' hy hC hA hk hst
  rcases hk with ⟨fr, st, c, hy1, hh, ⟨g, hg⟩ | ⟨d, hd⟩⟩ | hk
  · exact hD p ws m lm file f args o F genv hS oU hL y y' l' hy hC hA ⟨fr, st, c, g, hy1, hh, hg⟩ hst
  · exact hE p ws m lm file f args o F genv hS oU hL y y' l' hy hC hA ⟨fr, st, c, d, hy1, hh, hd⟩ hst
  · exact hN p ws m lm file f args o F genv hS oU hL y y' l' hy hC hA hk hst

/-- **The assembly of `ChainF4`**: start, the step cases, coverage and `AccessFree4`. -/
theorem chainF4_of_cases (h1 : ChainStart4) (h2p : ChainStep2Plain4) (h2i : ChainStep2Intr4)
    (h3 : ChainStep3_4) (h4 : ChainStep4_4) (h5 : ChainStep5_4) (h6 : ChainStep6_4)
    (hC : ChainCover4) (hAF : AccessFree4) : ChainStmt4 := by
  intro p ws m lm file f args o F genv hS oU hL y hy
  induction hy with
  | start h => exact h1 p ws m lm file f args o F genv hS oU hL _ _ _ h
  | step hy hst ih =>
    have hA := hAF p m lm file f args o hS.1 oU _ hy
    rcases hC p ws m lm file f args o F genv hS oU hL _ _ _ hy ih hst with hk | hk | hk | hk | hk | hk
    · exact h2p p ws m lm file f args o F genv hS oU hL _ _ _ hy ih hA hk hst
    · exact h2i p ws m lm file f args o F genv hS oU hL _ _ _ hy ih hA hk hst
    · exact h3 p ws m lm file f args o F genv hS oU hL _ _ _ hy ih hA hk hst
    · exact h4 p ws m lm file f args o F genv hS oU hL _ _ _ hy ih hA hk hst
    · exact h5 p ws m lm file f args o F genv hS oU hL _ _ _ hy ih hA hk hst
    · exact h6 p ws m lm file f args o F genv hS oU hL _ _ _ hy ih hA hk hst

/-! ## 6. The At statements, the corollary and the extraction -/

/-- **Step 1 of `RoomU`'s route, At form**: `reachL_lockPair_stmt`'s conclusion at every oracle
`oU` with `LibOk m file oU` (under (4) the unlinked oracle is `o` itself). -/
def reachL_lockPairAt_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Hyp p m lm file f args o → Equiv.Whole.GlueF3.ArgcFileOk m file →
  ∀ (oU : Orc), LibOk m file oU →
  ∀ (xU : MCfg) (fr : FnFrame) (st : List CallFrame) (fn : Func) (b : Block) (t : Ty) (cw : Nat)
    (count : Opd) (al : Nat) (sd : Bool),
    ReachL m f args oU xU → xU.1 = .exec (.fn fr) st →
    m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b →
    b.insts[fr.pc]? = some (.alloca t cw count al sd) →
    ∃ (F : FTab) (x : VPos) (μ : MemMap) (id : raw_id) (dt : dtyp)
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp),
      Reach4 p F x ∧
      x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c ∧
      AllocaCount F anns x.st 1 ∧
      cw = 32 ∧ count = .const (.int 32 1) ∧
      Equiv.Ops.StoreSizeAgree dt t ∧
      ((declAlign dt anns).toNat ≤ Equiv.Ops.PlaceOk.B → IR.alignOr t al ≤ Equiv.Ops.PlaceOk.B) ∧
      Equiv.Bridge.MemRel μ x.st.1 xU.2.mem ∧ xU.2.mem.Wf ∧
      Equiv.Ops.LiveBound.SizeBound μ xU.2.mem ∧ Equiv.Ops.LiveBound.NoCopy xU.2.mem

/-- **The `orcPrime` form follows from the At form** (`libOk_orcOf`). The oracle `oU`
is `orcPrime` on startlink-mem and `o` itself on memren-addrfree (StartLinkStepMemDefs:37); the
`LibOk` argument is `libOk_orcOf` on the former and `hH.lib` on the latter, so the term builds on
both bases. -/
theorem reachL_lockPair_of_at (h : reachL_lockPairAt_stmt) :
    Equiv.Whole.StartLinkRoomULock.reachL_lockPair_stmt :=
  fun p m lm file f args o hH hA =>
    h p m lm file f args o hH hA _
      (by first | exact hH.lib | exact StartLinkOrc.libOk_orcOf m file o _ hH.lib)

/-- **The At sibling at a reached unlinked `malloc`** (conclusion shape; the binders
of `MallocRoomU`, StartLinkMallocRoomU.lean:30). -/
def reachL_lockPairMallocAt_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Hyp p m lm file f args o → Equiv.Whole.GlueF3.ArgcFileOk m file →
  ∀ (oU : Orc), LibOk m file oU →
  ∀ (xU : MCfg) (e : EnvFrame) (st : List CallFrame) (dc : Decl) (nb : BitVec 64),
    ReachL m f args oU xU → xU.1 = .exec (.env e) st →
    e.started = false → e.exit = none →
    m.decls[e.decl]? = some dc → dc.builtin? = some .malloc → e.args = [.int 64 (.val nb)] →
    ∃ (F : FTab) (x : VPos) (μ : MemMap) (t : dtyp) (ex : exp dtyp) (v : dvalue)
      (vb : dvalue_base),
      Reach4 p F x ∧ Equiv.Whole.GlueF4.headMalloc x = some (t, ex) ∧
      Equiv.Whole.RunHypF3.EvalTo F (some t) ex x.st v ∧
      dvalue_to_dvalue_base v = Vellvm.Semantics.EOU.raise_ret vb ∧
      (Z.to_N (dvalue_base_int_unsigned vb)).toNat = nb.toNat ∧
      Equiv.Bridge.MemRel μ x.st.1 xU.2.mem ∧ xU.2.mem.Wf ∧
      Equiv.Ops.LiveBound.SizeBound μ xU.2.mem ∧ Equiv.Ops.LiveBound.NoCopy xU.2.mem

/-- **Extraction, alloca**: the chain at a reached `alloca` frame gives the lock pair
(through `extractAllocaMid`). -/
def ExtractAlloca4 : Prop := ChainStmt4 → EntryExists4 → reachL_lockPairAt_stmt

/-- **Extraction, malloc**: the chain's env arm at a reached `malloc` frame gives the
lock pair (through `mallocHead_of_mid`). -/
def ExtractMalloc4 : Prop := ChainStmt4 → EntryExists4 → reachL_lockPairMallocAt_stmt

/-- **`RoomU` from the At form** (steps 2-3, `allocaRoom_of_lock`). -/
theorem roomU_of_lockPairAt (h : reachL_lockPairAt_stmt) (p : Equiv.Fragment.Prog) (m lm : Module)
    (file : String) (f : FnId) (args : M (List Val)) (o : Orc) (hH : Hyp p m lm file f args o)
    (hA : Equiv.Whole.GlueF3.ArgcFileOk m file) :
    Equiv.Whole.StartLinkStepMem.RoomU m lm file f args o := by
  intro xU fr st fn b t cw count al sd hR hx hf hb hi
  obtain ⟨F, x, μ, id, dt, anns, md, c, hR4, hc, hn, hcw, hco, hss, hal, hmr, hwf, hsb, hnc⟩ :=
    h p m lm file f args o hH hA _
      (by first | exact hH.lib | exact StartLinkOrc.libOk_orcOf m file o _ hH.lib) xU fr st fn b t
      cw count al sd hR hx hf hb hi
  exact allocaRoom_of_lock p F x μ id dt anns md c _ xU.2 fr.env t cw count al hH.run hR4 hc hn hcw
    hco hss hal hmr hwf hsb hnc

end Equiv.Whole.StartLinkRoomUChain
