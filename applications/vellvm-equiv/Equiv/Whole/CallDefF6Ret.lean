import Equiv.Whole.GlueF6Step
import Equiv.Whole.CallArgsF6

/-!
# The pointer-result resume (CallDef6 part (c)), statements

A call `%id = call ptr @f(...)` to a definition resumes in the caller at alternative 4 of
`GlueF6Step.StepF6G`: Vellvm's `ret` returns `v` and LLVM2Lean's returns `w`, with `ValRel μ'.ι dt' v w`.
At F4/F5 the result is not a pointer (`retTyL5` excludes `ptr`), so `RelF4.rootsF4_resume` only needs
`dvPtrs v = []`. At F6 `v` may be a pointer, and the caller's invariant `InvF6` has to admit the new
local `%id`. Two facts are needed about the returned value, and neither follows from the resume's
premises, so they are separate, named premises:

* `GlueF6Step.RetLive6 q F μ y mem` (`RetK6`'s third conjunct): every value `v` that `y`'s `ret`
  terminator can return satisfies `GlueF6Step.LiveValF6` at `y`. That is, its pointers have one
  allocation id or empty provenance, and each allocation id is a global/const, heap or logged stack
  allocation (`RelF6.LocalsLiveF6`'s (L1) disjuncts). The global/const ones are alive, visible and
  unpadded (`RelF4.ArgvOnly4`), and every id is in `GlueF4.logG` (`RelF4.LocalsInLogG`). The stack
  disjunct does not ask the block to be alive. So a returned pointer into the callee's own `alloca`
  block is admitted, and `dangle_stack.ll`'s `%p = call ptr @f()` is covered.
* `GlueF6Step.RetValOk6 w` (`StepF6G`'s `wOk` at F6): LLVM2Lean's returned value carries no `noprov`
  pointer (`RelF3.valNoprov`). `LocalsLiveF6`'s (L4) asks this of every environment entry.

Both are defined in `GlueF6Step`. This file states `CallDef6Resume` (the resume clause) on top of
them, with one more premise, `StackVisKept6`.
-/

namespace Equiv.Whole.CallDefF6Ret

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel VState)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt FTab RunsTo)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RelF4 (RootsF4 ActsF4 LocalsInLogG)
open Equiv.Whole.RelF6
open Equiv.Whole.F6 (OracleFrom6 VStep6 Rq6)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## 1. The extra premise

`StackVisKept6` is `RelF6.StackVisKept6`, `CalleeKeep6`'s third
conjunct. -/

/-! ## 2. The resume clause -/

/-- **CallDef6 part (c): the resume after a call of a definition, with a result that may be a
pointer** (form (ii)). The caller is at `x`, at the `call` (its `MidBlockF6` pieces: the block
invariant `InvF6`, `FramesF3`'s frame list, `RootsF4` at the scope `sc0 ++ codeSlots pre` with
`EnvRel`'s length fact, and `LocalsInLogG`). The callee ran from LLVM2Lean's state `s` (a `tail`
call too: at F6 it hides only an empty top frame, `TopFrameEmpty`) to `s2` and returned `w`, and
Vellvm's `ret` at the returning position `y` returned `v` in state `st2` (`StepF6G`'s
alternative-4 resume premises, at `μ'`, read through `x1`). The resumed position is `x2`: the
call's rest `rest'`, `x`'s callers, the result written into the caller's locals, and `y`'s log.

Premises beyond `StepF6G`'s and `MidBlockF6`'s:
* `GlueF6Step.RetLive6 q F μ' y s2.mem` and `GlueF6Step.RetValOk6 w`;
* `StackVisKept6 s.mem s2.mem` (above);
* `GlueF6Step.RetMemPtrs6 q F μ' y s2.mem` (`RetK6`'s fifth conjunct):
  Vellvm's memory at the state `y`'s `ret` ends in meets `MemPtrsLive6` (`LiveF6`'s seventh
  conjunct). The resumed position's memory is that memory with the callee's frame freed, a byte
  subset (`free_frame_memory`), and its log is `y.log`, the one `RetMemPtrs6` is read with, so no log
  extension is needed (`CallDefF6RetProof.memPtrs_resume6`);
* the result is not a `malloc` root of `d` (`Corr.mallocRootsD`): a call of a definition does not
  enter `mallocRootsD`, which names `malloc` results and the φ/`select`s over them.

Conclusion: the caller's block invariant `InvF6` at `x2` with `ρ.push w` on `s2.mem`, the roots one
slot further, `LocalsInLogG` at `x2`, and `PlainVS` for `w` at `s2` (`call_sim6`'s `kL` premise). -/
def CallDef6Resume : Prop :=
  ∀ (q : mcfg dtyp) (F : FTab) (o : Orc) (μ μ' : MemMap) (d : VDef) (x y x2 : VPos) (cl : SegL)
    (ρ : Env) (s s2 : St) (sc0 : Equiv.Corr.Scope) (pre rest' : code dtyp) (id : instr_id) (dt' : dtyp)
    (v : dvalue) (w : Val) (st2 : FusedS) (fm : Vellvm.Semantics.Implementations.Memory.Frame),
    -- the caller at the `call`
    InvF6 μ (Equiv.Corr.argvOf d) x cl ρ s.mem →
    (∃ fr, s.mem.frames = fr :: cl.s0.mem.frames) →
    RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals x.st) ρ s →
    (sc0 ++ Equiv.Corr.codeSlots pre).length = ρ.size →
    (∀ x', id = .IId x' → x' ∉ Equiv.Corr.mallocRootsD d) →
    LocalsInLogG q x (Equiv.Corr.argvOf d) →
    0 < s.mem.blocks.size →
    -- the callee's return (`StepF6G` alternative 4)
    μ.Le μ' → ValRel μ'.ι dt' v w →
    RunsTo F (denote_terminator y.top.term) y.st (.inr v) st2 →
    globals st2 = globals x.st →
    FrameBack s s2 → Equiv.Whole.GlueF3.StackKept s.mem s2.mem →
    Equiv.Whole.GlueF3.FixedKept s.mem s2.mem → CalleeKeep6Os s s2 →
    Equiv.Whole.RunHypF3.LogExt x.log y.log →
    RelF3.LogMatch μ' y s2.mem → RelF3.StackLogged μ' y s2.mem → RelF3.AlignInv μ' y s2.mem →
    GlueF4.HeapRetLog4 q F μ' y s2.mem → PadG μ' s2.mem →
    -- (c)'s own premises
    Equiv.Whole.GlueF6Step.RetLive6 q F μ' y s2.mem → Equiv.Whole.GlueF6Step.RetValOk6 w →
    StackVisKept6 s.mem s2.mem →
    Equiv.Whole.GlueF6Step.RetMemPtrs6 q F μ' y s2.mem →
    -- the resumed position
    x2 = ⟨{ x.top with code := rest' }, x.callers,
      Equiv.Sim.Call.callWrite id v (retSt x.st st2 fm), y.log⟩ →
    InvF6 μ' (Equiv.Corr.argvOf d) x2 cl (ρ.push w) s2.mem ∧
    RootsF4 μ' d (sc0 ++ Equiv.Corr.codeSlots pre ++ [Equiv.Corr.slotOf id]) (locals x2.st)
      (ρ.push w) s2 ∧
    LocalsInLogG q x2 (Equiv.Corr.argvOf d) ∧
    (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o) s2 w)

end Equiv.Whole.CallDefF6Ret
