import Equiv.Whole.ArgvStrAccInst
import Equiv.Whole.ArgvStrBundles
import Equiv.Whole.GlueF6ArgsW
import Equiv.Sim.CallF4

/-!
# Clauses of chain invariant C, upstream of `ArgvStrChain`

The frame-local pieces that `ArgvStrChain`'s pinned `CallerF6` / `RetF6` read. They live here, below
`ArgvStrChain`, so that its definitions can use them.

* **Section `Resume`**: `callSusp`, the suspended
  caller frame of a direct call of a defined function, `CallSuspPin` (`CallerF6`'s frame pins: `fr`
  is `callSusp {} fr0 c vs tl` at `fr0`'s call instruction, what case 5's `machineT_ret_fn` reads),
  and `CallResumeF6`, `CallF6AtG`'s resume
  closure (`call_sim`) as a standalone predicate, with `CallResumeF6.mono`.
* **Section `RetClause`**: `RetF6At`, `StepF6G`'s return
  alternative at `StepF6`'s instantiation, and `stepF6_of_retF6At`, so that `ArgvStrChain`'s pinned
  `RetF6` can read it.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

/-! ## Resume -/

section ResumeL
variable [Who]

/-- The suspended caller of a direct, non-`tail` call `c` of a defined function with no attributes,
at arguments `ws`: `fnStep`'s frame update with empty return attributes and no late claims. -/
def callSusp (cfg : SemCfg) (fr : FnFrame) (c : Call) (ws : List Val) (tail : Bool) : FnFrame :=
  { fr with k := .inst, tail := tail, site := c, calleeRet := {}, callArgs := ws,
            copyCharge := c.copyCharge cfg, calleeLate := {} }

/-- **The suspended caller's frame pins** (`CallerF6`'s `fn` arm, what case 5's `machineT_ret_fn` /
`machineT_ret_fn_tail` read): `fr` is the frame `callSusp {} fr0 c vs tl` that `fnStep` suspends at
the direct call `c` of a defined function (`CallF4`, at some state `s0`) sitting at `fr0`'s
instruction (`fr0.pc`, the call's index, of block `fr0.blk` of the caller `fr0.fn`); a `tail` call's
caller has no `byval` parameter (`fnResume`'s `hideFrame`) and no `alloca` (`hasAllocaL caller =
false`, F3's D-0021 clause: case 5's `machineT_ret_fn_tail` lands at `s.hideMem`, and `FramesF3`'s
last conjunct turns this into `TopFrameEmpty`; case 4 has it as `hhl`). `callSusp` keeps `fn`, `blk`, `pc` and
`env`, so these may be read on `fr` itself (`callSusp_fn` …, `CallSuspPin.inst`). -/
def CallSuspPin (o : Orc) (m : Module) (fr : FnFrame) (c : Call) : Prop :=
  ∃ (fr0 : FnFrame) (g : FnId) (fng : Func) (vs : List Val) (tl : Bool) (caller : Func) (b : Block)
    (s0 : St), fr = callSusp {} fr0 c vs tl ∧ m.funcs[fr0.fn]? = some caller ∧
    caller.blocks[fr0.blk]? = some b ∧ b.insts[fr0.pc]? = some (.call c) ∧
    Equiv.Sim.CallF4.CallF4 (o := o) m fr0.env c g fng vs s0 ∧
    (tl = true → caller.paramAttrs.all (·.byval.isNone) = true) ∧
    (tl = true → Equiv.Corr.hasAllocaL caller = false)

omit [Who] in
/-- `callSusp` keeps the frame's position and registers. -/
@[simp] theorem callSusp_fn (cfg : SemCfg) (fr : FnFrame) (c : Call) (vs : List Val) (tl : Bool) :
    (callSusp cfg fr c vs tl).fn = fr.fn := rfl
omit [Who] in
@[simp] theorem callSusp_blk (cfg : SemCfg) (fr : FnFrame) (c : Call) (vs : List Val) (tl : Bool) :
    (callSusp cfg fr c vs tl).blk = fr.blk := rfl
omit [Who] in
@[simp] theorem callSusp_pc (cfg : SemCfg) (fr : FnFrame) (c : Call) (vs : List Val) (tl : Bool) :
    (callSusp cfg fr c vs tl).pc = fr.pc := rfl
omit [Who] in
@[simp] theorem callSusp_env (cfg : SemCfg) (fr : FnFrame) (c : Call) (vs : List Val) (tl : Bool) :
    (callSusp cfg fr c vs tl).env = fr.env := rfl

/-- **The call instruction at a pinned suspended frame**, read on `fr` itself. -/
theorem CallSuspPin.inst {o : Orc} {m : Module} {fr : FnFrame} {c : Call} (h : CallSuspPin o m fr c) :
    ∃ (caller : Func) (b : Block), m.funcs[fr.fn]? = some caller ∧ caller.blocks[fr.blk]? = some b ∧
      b.insts[fr.pc]? = some (.call c) := by
  obtain ⟨fr0, -, -, -, -, caller, b, -, rfl, hf, hb, hi, -⟩ := h
  exact ⟨caller, b, hf, hb, hi⟩

end ResumeL

section Resume
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open Equiv.Bridge (PtrMap MemMap)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack entryV entryL thenL)
open Equiv.Whole.GlueF3 (memAfter LogMatch StackKept FixedKept StackLogged AlignInv)
open Equiv.Whole.RunHypF3 (VPos RunsTo)
open Equiv.Whole.F6
open Equiv.Whole.RelF6 (MemF6 CalleeKeep6 CalleeKeep6Os AddrAgreeNoArgv)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The resume closure of the call clause** (`CallF6AtG`'s last conjunct, `call_sim`, as a standalone
predicate): from the callee's entry point (`μ1`, `x1`, Vellvm's state `st1` at the call, the continuations
`kV`/`kL`, L's state `s1` at the call), every related return at any `μ' ≥ μ1` resumes to a pair related by
`Rr`. It is frame-local in the sense case 5 consumes: it reads the caller's segment `cv`/`cl` and the
positions, not a state-wide invariant at `μ1`. `CallResumeF6.mono` transports it along `μ1 ≤ μ1'`. -/
def CallResumeF6 (q : mcfg dtyp) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (o : Orc)
    (Rr : MemMap → VPos → SegV → SegL → Val → St → Prop) (μ1 : MemMap) (x x1 : VPos) (cv : SegV)
    (cl : SegL) (wild : Bool) (Rq : VPos → List Req6) (Ad : PtrMap → Mem → Prop) (dt' : dtyp)
    (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 : FusedS) (s1 : St)
    (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)) :
    Prop :=
  ∀ (μ' : MemMap) (v : dvalue) (w : Val) (st2 : FusedS)
      (fm : Vellvm.Semantics.Implementations.Memory.Frame) (s2 : St) (y : VPos),
    μ1.Le μ' → Equiv.Bridge.ValRel μ'.ι dt' v w → GlueF6Step.RetValOk6V v w wild →
    VSteps6 q F x1 y → y.callers = x1.callers → y.top.code = [] →
    RunsTo F (denote_terminator y.top.term) y.st (.inr v) st2 →
    st2.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
    st2.2.1.2 = st1.2.1.1 :: st1.2.1.2 → st2.2.2 = st1.2.2 → FrameBack s1 s2 → s2.accessFree = true →
    MemF6 μ' (memAfter st1 st2 fm) s2.mem wild Ad →
    StackKept s1.mem s2.mem → FixedKept s1.mem s2.mem → CalleeKeep6Os s1 s2 →
    Equiv.Whole.RunHypF3.LogExt x1.log y.log →
    LogMatch μ' y s2.mem → StackLogged μ' y s2.mem → AlignInv μ' y s2.mem → GlueF6Step.RetK6 q F o μ' y s2 wild (Rq := Rq) →
    ∃ x2 : VPos, VStep6 q F y x2 ∧ x2.callers = x.callers ∧ Equiv.Whole.RunHypF3.LogExt y.log x2.log ∧
      ∃ n < cl.fuel, Rr μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n } w s2

/-- **`CallResumeF6` is monotone in `μ1`** (for case 5): a callee that
extends `μ1` to `μ1'` keeps the caller's resume closure, since every `μ' ≥ μ1'` is `≥ μ1`. -/
theorem CallResumeF6.mono {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {o : Orc}
    {Rr : MemMap → VPos → SegV → SegL → Val → St → Prop} {μ1 μ1' : MemMap} {x x1 : VPos} {cv : SegV}
    {cl : SegL} {wild : Bool} {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop} {dt' : dtyp}
    {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 : FusedS} {s1 : St}
    {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
    (hle : μ1.Le μ1') (h : CallResumeF6 q F o Rr μ1 x x1 cv cl wild Rq Ad dt' kV st1 s1 kL) :
    CallResumeF6 q F o Rr μ1' x x1 cv cl wild Rq Ad dt' kV st1 s1 kL :=
  fun μ' v w st2 fm s2 y a1 => h μ' v w st2 fm s2 y (hle.trans a1)

end Resume

/-! ## The return clause -/

section RetClause
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open Equiv.Bridge (PtrMap MemMap)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.F6 (VSteps6 Req6)
open Equiv.Whole.RelF6 (MemF6 CalleeKeep6 CalleeKeep6Os AddrAgreeNoArgv)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The return clause, F6** (`GlueF6Step.StepF6G`'s alternative 1 at `StepF6`'s instantiation:
`MemI := MemF6 … wild Ad`, `Ss := VSteps6 q F`, `keepG := CalleeKeep6Os`, `logK := RetK6 … wild Rq`,
`wOk := RetValOk6V · · wild`). `stepF6_of_retF6At` checks it is that alternative verbatim. -/
def RetF6At (q : mcfg dtyp) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (o : Orc) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) (wild : Bool) (Rq : VPos → List Req6)
    (Ad : PtrMap → Mem → Prop := AddrAgreeNoArgv) : Prop :=
  ∃ (v : dvalue) (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap),
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) ∧
    Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
    (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) ∧
    FrameBack cl.s0 s' ∧ μ.Le μ' ∧ Equiv.Bridge.ValRel μ'.ι cv.dt v w ∧
    GlueF6Step.RetValOk6V v w wild ∧
    (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
      MemF6 μ' (GlueF3.memAfter cv.s0 st' fm) s'.mem wild Ad) ∧
    GlueF3.StackKept cl.s0.mem s'.mem ∧ GlueF3.FixedKept cl.s0.mem s'.mem ∧
    CalleeKeep6Os cl.s0 s' ∧ s'.accessFree = true ∧
    ∃ y : VPos, VSteps6 q F x y ∧ y.callers = x.callers ∧ y.top.code = [] ∧
      Equiv.Whole.RunHypF3.RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' ∧
      Equiv.Whole.RunHypF3.LogExt x.log y.log ∧ GlueF3.LogMatch μ' y s'.mem ∧
      GlueF3.StackLogged μ' y s'.mem ∧ GlueF3.AlignInv μ' y s'.mem ∧
      GlueF6Step.RetK6 q F o μ' y s' wild (Rq := Rq)

/-- `RetF6At` is `StepF6`'s first alternative (definitionally). -/
theorem stepF6_of_retF6At {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos}
    {cv : SegV} {cl : SegL} {wild : Bool} {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop}
    {Bx : VPos → Prop} (h : RetF6At q F o μ x cv cl wild Rq Ad) :
    GlueF6Step.StepF6 F m o q R μ x cv cl wild (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  .inl (.inl h)

end RetClause

end Equiv.Whole.ArgvStrEq
