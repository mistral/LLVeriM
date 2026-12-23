import Equiv.Whole.StartLinkRoomUChain

/-!
# The suspended caller's push (`callerAt4_fn_push`)

The caller-frame half of case 4's defined-callee arm (`ChainStep4Def4`, StartLinkRoomUChain.lean
:328). At a running frame `fr` whose head is a direct call `c` of a definition, the
machine pushes the suspended caller `callSusp {} fr c vs tl` above the stack `st` and leaves a pending
call. `callerAt4_fn_push` builds the new stack clause `StackF4` at the callee's entry position `x1`,
linked by `.fn st1 s1 dt'`, from the old stack at the caller's position `x`:
* the pushed caller is `StackF4G.caller` with `CallerF4G` at `μ0 := μ1`, the entry position `x1`
  itself (`MemMap.Le.refl`, `VSteps4.refl`, `rfl`, `LogExt.refl`), and `CallerAt4`'s fn arm at
  `xc := x`, `lkc := lk` (`VSteps4 x x1`, `LogExt`, `LinkSeg lk`, `cl.f`/`isp.length` through
  `callSusp_fn`/`callSusp_pc`, `CallSuspPin`, `CallResumeF4` at `CallerRr4`);
* the frames below stay at `x` and take the `μ ≤ μ1` move (`stackF4G_mono`).

Its premises are `chainStep4F4_call_core`'s outputs (`CallF4AtG`'s `μ1`, `x1`, `μ.Le μ1`,
`VSteps4 x x1`, `LogExt`, the resume closure) and the frame's own clause (`FrameF4At`'s `LinkSeg`,
`cl.f`, `isp.length`) with the old `StackF4`. Stated against the skeleton's names only.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUChain

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Syntax.RawIdMaps
open Equiv.Bridge (MemMap)
open Equiv.Corr (FnWit)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (FTab VPos LogExt)
open Equiv.Whole.GlueF4 (VSteps4)
open Equiv.Whole.ArgvStrEq (Link LinkSeg CallSuspPin callSusp)

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The suspended caller's push**: from the stack `st` at the caller's
position `x` (link `lk`) and case 4's call clause outputs (`μ ≤ μ1`, `VSteps4 x x1`, the log
extension and the resume closure `CallResumeF4` at `CallerRr4`), the stack with the suspended caller
`callSusp {} fr c vs tl` on top holds at the callee's entry `x1`, linked by `.fn st1 s1 dt'`. -/
theorem callerAt4_fn_push {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module} {F : FTab}
    {genv : rmap dvalue} {o : Orc} {μ μ1 : MemMap} {x x1 : VPos} {lk : Link} {fr : FnFrame}
    {st : List CallFrame} {c : LLVM2Lean.IR.Call} {vs : List Val} {tl : Bool} {cv : SegV}
    {cl : SegL} {isp : List Inst} {st1 : FusedS} {s1 : St} {dt' : dtyp}
    {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)}
    {kL : (CallTarget → M Ret) → Ret → St →
      FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
    (hSt : StackF4 p ws m F genv o μ x lk st) (hle : μ.Le μ1)
    (hVS : VSteps4 (Equiv.Corr.lower p) F x x1) (hlog : LogExt x.log x1.log)
    (hLS : LinkSeg lk cv cl) (hfn : cl.f = fr.fn) (hlen : isp.length = fr.pc)
    (hPin : haveI : Who := Who.main; CallSuspPin o m (callSusp {} fr c vs tl) c)
    (hR : CallResumeF4 (Equiv.Corr.lower p) F
      (CallerRr4 p ws m F genv o (callSusp {} fr c vs tl) isp c) μ1 x x1 cv cl dt' kV st1 s1 kL) :
    StackF4 p ws m F genv o μ1 x1 (.fn st1 s1 dt') (.fn (callSusp {} fr c vs tl) :: st) :=
  .caller ⟨μ1, x1, MemMap.Le.refl _, .refl _, rfl, LogExt.refl _,
      hVS, hlog, cv, cl, isp, c, kV, kL, hLS, hfn, hlen, hPin, hR⟩
    (stackF4G_mono hle hSt)

end Equiv.Whole.StartLinkRoomUChain
