import Equiv.Whole.ArgvStrChainClauses
import Equiv.Whole.ArgvStrAccInst
import Equiv.Whole.ArgvStrBundles
import Equiv.Whole.GlueF6ArgsW
import Equiv.Sim.CallF4
import Equiv.Whole.F6EntryF0

/-!
# The argc-drop chain invariant C: definitions only

`ChainF6` relates a `ReachL` configuration of the `"todo"` run to a Vellvm position, by machine state:

* `.exec (.fn fr) st`: the frame's position, `FrameF6At` (`MidF6R`, the lock's `R_F6R … true` at
  pinned witnesses `fr.blk`, `isp`, `fr.env`, `s`, with `isp.length = fr.pc`), above `StackF6 st`;
* `.call c st`: a pending call, `CallF6` (pinned, `callF6_fn_intro`/`callF6_decl_intro`), above
  `StackF6 st`;
* `.exec (.env e) st`: an acting environment frame, `EnvPending` from a caller's call `c` at `s0`
  (case 6, a declaration callee `c.code = .decl d`), with that call's `CallF6 … c s0` kept (the
  Vellvm side of the pending call), or
  the start frame in exit processing (`st = []`, `e.exit.isSome`);
* `.ret r st`: a returned frame, `RetF6` (pinned, `retF6_iff_seg`/`retF6_decl_iff`), above
  `StackF6 st`; or the run's end `.ret r []` after the start frame's exit processing (`mstep` ends there with `.inr`).

`StackF6` is the suspended frames: each caller carries `CallerF6`, down to the start frame.
`CallF6` is pinned as a def (`callF6_fn_iff`, `callF6_decl_iff`). `CallerF6` is pinned
(`CallerAt` by link, intro lemmas and `stackMove` in `ArgvStrChainCaller`).
`RetF6` is pinned as a def by link arm: `RetF6Seg` at `base`/`fn …`,
`RetF6Decl` at `decl …`; intro `retF6_of_retF6At`, `retPin3`; rule 6 in `ArgvStrChainPinRetExamples`).

The six cases (`ChainCase2` … `ChainCase6`, and `ChainStart` for case 1) split the machine steps
by state; `chainCases_cover` shows every `ReachL` step is in one of them.
`AccessFreeStmt` is consumed, not proved here: the case statements take `x.2.accessFree = true`.
Nothing reads `StrLow.below`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6 (MemF6 InvF6 AddrAgreeNoArgv)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 Req6 OracleFrom6 RunHypF6 oracleOf6)
open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## 1. Positions at pinned witnesses -/

/-- **The lock's relation at a pinned block entry** (`GlueF6Step.R_F6R … true` with `R_F6`'s
`AtBlockF6Os` disjunct at the label `lb`, registers `ρ` and state `s`: `ArgvStrAccInst.AtBlockF6At`
and the os pin `s.os.started = false` at the same `s`). -/
def AtF6R (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (Rq : VPos → List Req6) (Ad : PtrMap → Mem → Prop)
    (lb : Label) (ρ : Env) (s : St) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) : Prop :=
  SegAt F cv x ∧ ∃ (d : VDef) (w : FnWit), HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl ∧
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 ∧
    Equiv.Whole.GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem ∧
    LibTable (Equiv.Corr.lower p) F genv ∧
    AtBlockF6At (Equiv.Corr.lower p) μ m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x)
      (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem true) (some x) true lb ρ s Ad ∧
    s.os.started = false ∧ Reach6 p F x

/-- **The lock's relation at a pinned mid-block position** (`R_F6R … true` with `R_F6`'s
`MidBlockF6Os` disjunct at the label `lb`, executed prefix `isp`, registers `ρ` and state `s`, with the
os pin `s.os.started = false` at the same `s`). -/
def MidF6R (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (Rq : VPos → List Req6) (Ad : PtrMap → Mem → Prop)
    (lb : Label) (isp : List Inst) (ρ : Env) (s : St) (μ : MemMap) (x : VPos) (cv : SegV)
    (cl : SegL) : Prop :=
  SegAt F cv x ∧ ∃ (d : VDef) (w : FnWit), HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl ∧
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 ∧
    Equiv.Whole.GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem ∧
    LibTable (Equiv.Corr.lower p) F genv ∧
    MidBlockF6At (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x)
      (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem true) (some x) true lb isp ρ s Ad ∧
    s.os.started = false ∧ Reach6 p F x

/-- **The link of the top frame to its immediate caller**: `base` for the
entry function (above the start frame), `fn st1 s1 dt'` for a defined function entered by a `call`
at Vellvm state `st1`, LLVM2Lean state `s1` and return type `dt'` (`CallF6AtG`'s `st1`, `s1`, `dt'`),
and `decl c s0 sv sl dt fc` for a pending call `c` of a declaration made at state `s0` by the
suspended caller frame `fc` (as it sits on the stack: `fc.pc` is the call's index), whose segment has
`cv.s0 = sv`, `cl.s0 = sl`, `cv.dt = dt` (the Vellvm position stays the caller's; the resumed
caller's segment keeps them, so `RetF6`'s decl arm can state the caller's `LinkSeg`, and `fc` ties
its `MidF6R` to the frame `CallerF6` sees). -/
inductive Link where
  | base
  | fn (st1 : FusedS) (s1 : St) (dt' : dtyp)
  | decl (c : CallTarget) (s0 : St) (sv : FusedS) (sl : St) (dt : dtyp) (fc : FnFrame)

/-- **The top segment agrees with the link**: a callee's segment starts at the call's states and
returns at the call's type (`entryV`/`entryL` set `s0`/`dt`, and every step of the function keeps
them). A declaration link has no function segment. -/
def LinkSeg : Link → SegV → SegL → Prop
  | .base, _, _ => True
  | .fn st1 s1 dt', cv, cl => cv.s0 = st1 ∧ cl.s0 = s1 ∧ cv.dt = dt'
  | .decl .., _, _ => False

/-- **A running function frame's position**: `MidF6R` at the frame's block `fr.blk`, executed
prefix `isp` (`isp.length = fr.pc`), registers `fr.env` and state `s`, for the function `fr.fn`, with
its segment agreeing with the link `lk` (`LinkSeg`). A block entry is `isp = []`
(`atBlockF6At_mid`). -/
def FrameF6At (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (x : VPos) (lk : Link) (fr : FnFrame) (s : St) : Prop :=
  ∃ (cv : SegV) (cl : SegL) (isp : List Inst), LinkSeg lk cv cl ∧ cl.f = fr.fn ∧
    isp.length = fr.pc ∧ MidF6R p ws m F genv o Rq6 AddrAgreeNoArgv fr.blk isp fr.env s μ x cv cl

/-! ## 2. The call and return clauses (pinned: `CallF6` here, `CallerF6` and `RetF6` below) -/

/-- **A pending call** `c` at state `s`, related at `μ`, `x` and link `lk`. Pinned:
for `c.code = .fn g`, `lk` is `base` or `fn …` and `x` is the callee's entry
position, with `AtF6R` at block 0, `vs.toArray`, `enterSt {} g (fng.attrs.meet {}) s` at a segment
meeting `LinkSeg lk` (`CallF6AtG` `Re`); for `c.code = .decl d`,
`lk = .decl c s sv sl dt fc` and `x` is the caller's position, with the caller's
`MidF6R … fc.blk isp fc.env s μ x cv cl` (`isp.length = fc.pc`, `cl.f = fc.fn`) at its head call
`.call c'` (`c'.callee = .external d`), whose `beginCall` at `fc.env` and `s` returns `c` and keeps
the state (what `fnStep` computed when it suspended `fc`: F6's declaration calls have plain
attributes, and a tail call hides an empty frame), and `cv.s0 = sv`, `cl.s0 = sl`,
`cv.dt = dt` (declaration entry, run at the chain's `μ`).

"The state kept" at a `tail` declaration call: `fnStep` runs `hideFrame` before the `.call`
configuration, and F6 allows `tail` only in alloca-free callers, so the frame owns no block and has
no `byval` parameter. Case 4's route is `St.hideMem_of_empty` with `Equiv.Sim.L.run_hideFrame`
(LCfg.lean:443), then `LibCallL4.beginCall_decl` (LibCallL4.lean:104) for the exact `beginCall`
equation at `.decl` (`vaNoteCall` is a no-op there). -/
def CallF6 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (x : VPos) (lk : Link) (c : CallTarget) (s : St) : Prop :=
  match c.code with
  | .fn g =>
      c.site = {} ∧ ∃ (fng : Func), m.funcs[g]? = some fng ∧ entryOKr {} fng c.args {} = true ∧
        rootsNeeded {} fng {} c.args = false ∧
        GlueF6ArgsW.ArgsOKrP6 s.mem (argPairs fng.paramAttrs c.args) true ∧ NorecOK m g s ∧
        ∃ (cv : SegV) (cl : SegL), LinkSeg lk cv cl ∧ cl.f = g ∧
          AtF6R p ws m F genv o Rq6 AddrAgreeNoArgv 0 c.args.toArray
            (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s) μ x cv cl
  | .decl d =>
      ∃ (sv : FusedS) (sl : St) (dt : dtyp) (fc : FnFrame), lk = .decl c s sv sl dt fc ∧
        ∃ (cv : SegV) (cl : SegL) (isp : List Inst) (c' : LLVM2Lean.IR.Call),
          cv.s0 = sv ∧ cl.s0 = sl ∧ cv.dt = dt ∧ cl.f = fc.fn ∧ isp.length = fc.pc ∧
          headInst m fc = some (.call c') ∧ c'.callee = .external d ∧
          (haveI : Who := Who.main; (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run o s) =
            .ret [] (.ok (.inl c), s) ∧
          MidF6R p ws m F genv o Rq6 AddrAgreeNoArgv fc.blk isp fc.env s μ x cv cl
  | .block .. => False

/-- **`CallF6` at a defined callee**, unfolded: the entry data (`c.site = {}`, the callee `fng`,
`entryOKr`, no roots, `ArgsOKrP6` at `wild := true`, `NorecOK`) and the callee's entry related by
`AtF6R` at block `0`, registers `c.args.toArray` and `enterSt {} g (fng.attrs.meet {}) s`
(`machineT_init_fn`'s target), at a segment meeting `LinkSeg lk`. -/
theorem callF6_fn_iff {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {lk : Link} {c : CallTarget} {s : St} {g : FnId}
    (hc : c.code = .fn g) :
    CallF6 p ws m F genv o μ x lk c s ↔
      c.site = {} ∧ ∃ (fng : Func), m.funcs[g]? = some fng ∧ entryOKr {} fng c.args {} = true ∧
        rootsNeeded {} fng {} c.args = false ∧
        GlueF6ArgsW.ArgsOKrP6 s.mem (argPairs fng.paramAttrs c.args) true ∧ NorecOK m g s ∧
        ∃ (cv : SegV) (cl : SegL), LinkSeg lk cv cl ∧ cl.f = g ∧
          AtF6R p ws m F genv o Rq6 AddrAgreeNoArgv 0 c.args.toArray
            (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s) μ x cv cl := by
  unfold CallF6; rw [hc]

/-- **`CallF6` at a declaration**, unfolded: the link is `decl c s sv sl dt fc` and `x` is the
caller's position, with the caller's `MidF6R` at `fc.blk`/`fc.env`, `isp.length = fc.pc`,
`cl.f = fc.fn`, at its head call `.call c'` of the external `d` whose `beginCall` returns `c` at `s`
with the state kept, on a segment with
`cv.s0 = sv`, `cl.s0 = sl` and `cv.dt = dt`. -/
theorem callF6_decl_iff {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {lk : Link} {c : CallTarget} {s : St} {d : DeclId}
    (hc : c.code = .decl d) :
    CallF6 p ws m F genv o μ x lk c s ↔
      ∃ (sv : FusedS) (sl : St) (dt : dtyp) (fc : FnFrame), lk = .decl c s sv sl dt fc ∧
        ∃ (cv : SegV) (cl : SegL) (isp : List Inst) (c' : LLVM2Lean.IR.Call),
          cv.s0 = sv ∧ cl.s0 = sl ∧ cv.dt = dt ∧ cl.f = fc.fn ∧ isp.length = fc.pc ∧
          headInst m fc = some (.call c') ∧ c'.callee = .external d ∧
          (haveI : Who := Who.main; (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run o s) =
            .ret [] (.ok (.inl c), s) ∧
          MidF6R p ws m F genv o Rq6 AddrAgreeNoArgv fc.blk isp fc.env s μ x cv cl := by
  unfold CallF6; rw [hc]

/-- **`CallF6`'s intro at a defined callee** (case 4 at a `.fn` call, case 1 at the start call with
`lk := .base`): the entry data and `AtF6R` at the callee's entry on a segment meeting `LinkSeg lk`
give `CallF6`. From `CallF6AtG` with `Re := AtF6R … 0 vs.toArray (enterSt …)`, take
`cv := entryV dfg b0 dt' args st1`, `cl := entryL m o g fng vs s1 n` (with `declFix`'s `run`),
`lk := .fn st1 s1 dt'`: `LinkSeg` holds by `rfl` (`entryV`/`entryL` set `s0`/`dt`) and
`cl.f = g` by `rfl`. -/
theorem callF6_fn_intro {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {lk : Link} {c : CallTarget} {s : St} {g : FnId} {fng : Func}
    {cv : SegV} {cl : SegL}
    (hc : c.code = .fn g) (hsite : c.site = {}) (hf : m.funcs[g]? = some fng)
    (hok : entryOKr {} fng c.args {} = true) (hroots : rootsNeeded {} fng {} c.args = false)
    (hargs : GlueF6ArgsW.ArgsOKrP6 s.mem (argPairs fng.paramAttrs c.args) true)
    (hnr : NorecOK m g s) (hL : LinkSeg lk cv cl) (hclf : cl.f = g)
    (hAt : AtF6R p ws m F genv o Rq6 AddrAgreeNoArgv 0 c.args.toArray
      (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s) μ x cv cl) :
    CallF6 p ws m F genv o μ x lk c s :=
  (callF6_fn_iff hc).2 ⟨hsite, fng, hf, hok, hroots, hargs, hnr, cv, cl, hL, hclf, hAt⟩

/-- **`CallF6`'s intro at a declaration** (case 4 at a `.decl` call: the caller's `MidF6R` at its head
call suspends unchanged, its `beginCall` returning `c` with the state kept): the caller frame `fc`'s
position, on a segment with `cv.s0 = sv`,
`cl.s0 = sl` and `cv.dt = dt`, gives `CallF6` at `lk := .decl c s sv sl dt fc`. -/
theorem callF6_decl_intro {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {c : CallTarget} {s : St} {d : DeclId} {fc : FnFrame}
    {cv : SegV} {cl : SegL} {isp : List Inst} {c' : LLVM2Lean.IR.Call}
    (hc : c.code = .decl d) (hclf : cl.f = fc.fn) (hisp : isp.length = fc.pc)
    (hhead : headInst m fc = some (.call c')) (hcal : c'.callee = .external d)
    (hbc : (haveI : Who := Who.main; (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run o s) =
      .ret [] (.ok (.inl c), s))
    (hM : MidF6R p ws m F genv o Rq6 AddrAgreeNoArgv fc.blk isp fc.env s μ x cv cl) :
    CallF6 p ws m F genv o μ x (.decl c s cv.s0 cl.s0 cv.dt fc) c s :=
  (callF6_decl_iff hc).2 ⟨_, _, _, fc, rfl, cv, cl, isp, c', rfl, rfl, rfl, hclf, hisp, hhead, hcal, hbc, hM⟩

/-- **The link of a pending declaration call** (case-6 premise, `ArgvStrChainEnv`): at a `.decl`
callee, `CallF6`'s link is `decl c s sv sl dt fc`. -/
def CallF6DeclLink (p : Equiv.Fragment.Prog) (m : Module) (o : Orc) : Prop :=
  ∀ (ws : List FnWit) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (μ : MemMap) (x : VPos) (lk : Link) (c : CallTarget) (s : St) (d : DeclId),
    CallF6 p ws m F genv o μ x lk c s → c.code = .decl d →
      ∃ (sv : FusedS) (sl : St) (dt : dtyp) (fc : FnFrame), lk = .decl c s sv sl dt fc

/-- `CallF6DeclLink` holds: it is the first conjunct of `CallF6`'s decl arm. -/
theorem callF6DeclLink (p : Equiv.Fragment.Prog) (m : Module) (o : Orc) : CallF6DeclLink p m o := by
  intro ws F genv μ x lk c s d h hc
  obtain ⟨sv, sl, dt, fc, hlk, -⟩ := (callF6_decl_iff hc).1 h
  exact ⟨sv, sl, dt, fc, hlk⟩

/-- `CallF6` never holds at a block target (`Code.block` is not a call). -/
theorem not_callF6_block {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {lk : Link} {c : CallTarget} {s : St}
    (h : CallF6 p ws m F genv o μ x lk c s) :
    (∃ g, c.code = .fn g) ∨ ∃ d, c.code = .decl d := by
  unfold CallF6 at h
  split at h
  · next g hc => exact .inl ⟨g, hc⟩
  · next d hc => exact .inr ⟨d, hc⟩
  · exact h.elim

/-- **The suspended caller's resume relation** (`CallerF6`'s `fn` arm): the caller `fr` resumed
after its call `c` with the result `w` bound, at the executed prefix `isp ++ [.call c]` of its block
`fr.blk` (`MidF6R`, the relation `call_sim` resumes to; `CallF6AtG` `Rr`). -/
def CallerRr (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (fr : FnFrame) (isp : List Inst) (c : Call) :
    MemMap → VPos → SegV → SegL → Val → St → Prop :=
  fun μ' x2 cv2 cl2 w2 s2 =>
    MidF6R p ws m F genv o Rq6 AddrAgreeNoArgv fr.blk (isp ++ [.call c]) (fr.env.push w2) s2 μ' x2 cv2 cl2

/-- **The suspended caller's own clause** at the link `lk` of the frame above it (`CallerF6` after
its common prefix; `x1` is that frame's entry position, `xc` the caller's call position).
* `fn st1 s1 dt'` (a defined callee): `VSteps6 xc x1` with `LogExt xc.log x1.log` (case 5's
  `RetResumeF6` concludes `LogExt xc.log x'.log`, and `VSteps6` alone does not give it: an alloca
  step's `logAfter` overwrites the log; case 4's push keeps the log, `vstep_log_call`), and the caller's segment `cv`/`cl` (meeting
  its own link `lkc`, `cl.f = fr.fn`, `isp.length = fr.pc`) at the call `c` that suspended `fr`
  (`CallSuspPin`: `fr = callSusp {} fr0 c vs tl` at `fr0`'s instruction, what `machineT_ret_fn`
  reads) with `call_sim`'s resume closure `CallResumeF6 … μ0 xc x1 cv cl true Rq6 AddrAgreeNoArgv
  dt' kV st1 s1 kL` at `CallerRr … fr isp c` (`callF6AtG_split`).
* `decl c s0 sv sl dt fc` (a library callee): frame identity only, `x1 = xc`, `fr = fc`, and every
  segment at `sv`/`sl`/`dt` meets `lkc` (`LinkSeg` reads only `s0`/`dt`, `linkSeg_congr`).
* `base`: no caller. -/
def CallerAt (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ0 : MemMap) (x1 xc : VPos) (lkc : Link) (fr : FnFrame) : Link → Prop
  | .fn st1 s1 dt' => VSteps6 (Equiv.Corr.lower p) F xc x1 ∧ Equiv.Whole.RunHypF3.LogExt xc.log x1.log ∧
      ∃ (cv : SegV) (cl : SegL) (isp : List Inst) (c : Call)
        (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue))
        (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
        LinkSeg lkc cv cl ∧ cl.f = fr.fn ∧ isp.length = fr.pc ∧
        (haveI : Who := Who.main; CallSuspPin o m fr c) ∧
        CallResumeF6 (Equiv.Corr.lower p) F o (CallerRr p ws m F genv o fr isp c) μ0 xc x1 cv cl true
          Rq6 AddrAgreeNoArgv dt' kV st1 s1 kL
  | .decl _ _ sv sl dt fc => x1 = xc ∧ fr = fc ∧
      ∀ (cv : SegV) (cl : SegL), cv.s0 = sv → cl.s0 = sl → cv.dt = dt → LinkSeg lkc cv cl
  | .base => False

/-- **A suspended caller** `fr`, below a top frame at position `x` linked by `lk`; `xc` is the
caller's own position at its call and `lkc` the caller's link to its own caller: `∃ μ0 x1,
μ0.Le μ ∧ VSteps6 x1 x ∧ x.callers = x1.callers ∧ LogExt x1.log x.log ∧
CallerAt … μ0 x1 xc lkc fr lk`. It reads `μ` and `x` only through `μ0.Le μ`
and the `x1 → x` move, so `StackMove` is transitivity (`stackMove`, ArgvStrChainCaller).

**The `VSteps6 x1 x` slack, also in the `decl` arm**: at a library call
`x1 = xc`, and `x = x1` holds only at the call itself (`callerF6_decl_intro` with `VSteps6` refl,
matching `CallF6`'s `decl` arm). Once the top position moves, `x` is `VSteps6`-after `xc`, and a
literal `x = xc` would make `StackMove` false. What the `decl` arm pins is the frame (`fr = fc`) and the
`lkc` tie. The resumed caller's position after the return is carried by `RetF6`'s `decl` arm, which
holds its `MidF6R` at `fc`, so case 5 needs no `x = xc` there. -/
def CallerF6 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (x xc : VPos) (lk lkc : Link) (fr : FnFrame) : Prop :=
  ∃ (μ0 : MemMap) (x1 : VPos), μ0.Le μ ∧ VSteps6 (Equiv.Corr.lower p) F x1 x ∧
    x.callers = x1.callers ∧ Equiv.Whole.RunHypF3.LogExt x1.log x.log ∧
    CallerAt p ws m F genv o μ0 x1 xc lkc fr lk

/-- **The return clause at a function link** (`base` or `fn …`): `RetF6`'s base/fn arm. -/
def RetF6Seg (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (x : VPos) (lk : Link) (r : Ret) (s : St) : Prop :=
  ∃ (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL), LinkSeg lk cv cl ∧
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl ∧ SegAt F cv x ∧ Reach6 p F x ∧
    RetF6At (Equiv.Corr.lower p) F o μ x cv cl true Rq6 ∧
    ∀ X, cl.run X = .ret [] (.ok (.inr r), s)

/-- **The return clause at a declaration link**: the suspended caller `fc` resumed with the returned
value `w` (`RetF6`'s `decl` arm). `w` is plain at `s` (`PlainVS` at `Who.main`: the attribute check of a
`{}`-attributed result passes and keeps the state), which case 5's L step (`callResult`) needs and the
resumed `MidF6R` does not give (`deadF4` masks the result local; a `void` call has no slot). -/
def RetF6Decl (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (x : VPos) (sv : FusedS) (sl : St) (dt : dtyp) (fc : FnFrame) (r : Ret) (s : St) :
    Prop :=
  ∃ w, r = .ret w ∧ (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o) s w) ∧
    ∃ (cv' : SegV) (cl' : SegL) (isp : List Inst) (c' : Call),
    cl'.f = fc.fn ∧ isp.length = fc.pc ∧
    MidF6R p ws m F genv o Rq6 AddrAgreeNoArgv fc.blk (isp ++ [.call c']) (fc.env.push w) s μ x
      cv' cl' ∧
    cv'.s0 = sv ∧ cl'.s0 = sl ∧ cv'.dt = dt

/-- **A returned frame** `r` at state `s`, related at `μ`, `x` and link `lk` (pinned).
* `lk` `base` or `fn …` (a function frame returned to its caller): `∃ w d cv cl, LinkSeg lk cv cl ∧
  HeadF1 … ∧ SegAt F cv x ∧ Reach6 p F x ∧ RetF6At (lower p) F o μ x cv cl true Rq6 ∧
  ∀ X, cl.run X = .ret [] (.ok (.inr r), s)`: the return clause `RetF6At` at the returning
  frame's segment, with LLVM2Lean's run returning `r` at `s` (`RetF6At`'s own `(w, s')` are then
  `r = .ret w` and `s' = s`, `retF6At_run_eq`).
* `lk = decl c s0 sv sl dt fc` (a pending library call returned into the suspended caller `fc`): the
  resumed caller at `μ`, `x`: `r = .ret w`, `PlainVS s w` (at `Who.main`), and `∃ cv' cl' isp c'`, `cl'.f = fc.fn ∧
  isp.length = fc.pc ∧ MidF6R … fc.blk (isp ++ [.call c']) (fc.env.push w) s μ x cv' cl'` with
  `cv'.s0 = sv`, `cl'.s0 = sl`, `cv'.dt = dt` (made by `retF6_of_callF6_decl`). A
  declaration's `.unwind` is excluded here (`StrShape.noUnwind`: F6's library calls do not unwind;
  `not_retF6_decl_unwind`). -/
def RetF6 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (x : VPos) : Link → Ret → St → Prop
  | .base, r, s => RetF6Seg p ws m F genv o μ x .base r s
  | .fn st1 s1 dt', r, s => RetF6Seg p ws m F genv o μ x (.fn st1 s1 dt') r s
  | .decl _ _ sv sl dt fc, r, s => RetF6Decl p ws m F genv o μ x sv sl dt fc r s

/-- `RetF6` at a function link (`base` or `fn …`) is its `RetF6Seg` arm. -/
theorem retF6_iff_seg {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {lk : Link} {r : Ret} {s : St} (hlk : ∀ c s0 sv sl dt fc, lk ≠ .decl c s0 sv sl dt fc) :
    RetF6 p ws m F genv o μ x lk r s ↔ RetF6Seg p ws m F genv o μ x lk r s := by
  cases lk with
  | base => exact Iff.rfl
  | fn st1 s1 dt' => exact Iff.rfl
  | decl c s0 sv sl dt fc => exact absurd rfl (hlk c s0 sv sl dt fc)

/-- `RetF6` at a declaration link is its `RetF6Decl` arm. -/
theorem retF6_decl_iff {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {c : CallTarget} {s0 : St} {sv : FusedS} {sl : St} {dt : dtyp}
    {fc : FnFrame} {r : Ret} {s : St} :
    RetF6 p ws m F genv o μ x (.decl c s0 sv sl dt fc) r s ↔ RetF6Decl p ws m F genv o μ x sv sl dt fc r s :=
  Iff.rfl

/-- **The intro at a function link** (RetPin3's body): at a related
terminator position (`HeadF1`, `SegAt`, `Reach6`) whose segment agrees with the link (`LinkSeg`), the
return clause `RetF6At` whose LLVM2Lean run returns `r` at `s` is `RetF6 … lk r s`. A declaration link
has no function segment (`LinkSeg (.decl ..) = False`), so `lk` is `base` or `fn …`. -/
theorem retF6_of_retF6At {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {lk : Link} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL} {r : Ret}
    {s : St} (hLk : LinkSeg lk cv cl) (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl)
    (hS : SegAt F cv x) (hR : Reach6 p F x)
    (hRA : RetF6At (Equiv.Corr.lower p) F o μ x cv cl true Rq6)
    (hrun : ∀ X, cl.run X = .ret [] (.ok (.inr r), s)) : RetF6 p ws m F genv o μ x lk r s := by
  cases lk with
  | base => exact ⟨w, d, cv, cl, hLk, hH, hS, hR, hRA, hrun⟩
  | fn st1 s1 dt' => exact ⟨w, d, cv, cl, hLk, hH, hS, hR, hRA, hrun⟩
  | decl => exact hLk.elim

/-- **The return clause's pin, case 3** (a named premise of `chainStep3_of`, in
ArgvStrChainTerm; discharged by `retPin3`): at a
related terminator position (`HeadF1`, `SegAt`, `Reach6`) whose segment agrees with the link `lk`
(`LinkSeg`), the return clause `RetF6At` (`wild := true`, `Rq6`) whose LLVM2Lean run returns `r` at
state `s` (with no events, as `RetF6At` has it) is `RetF6 … lk r s` at the same `μ`, `x` and `lk`. -/
def RetPin3 (p : Equiv.Fragment.Prog) (m : Module) (o : Orc) : Prop :=
  ∀ (ws : List FnWit) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (μ : MemMap) (x : VPos) (lk : Link) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) (r : Ret)
    (s : St), LinkSeg lk cv cl →
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x → F6.Reach6 p F x →
    RetF6At (Equiv.Corr.lower p) F o μ x cv cl true Rq6 →
    (∀ X, cl.run X = .ret [] (.ok (.inr r), s)) → RetF6 p ws m F genv o μ x lk r s

/-- **`RetPin3` holds** at every program, module and oracle (`retF6_of_retF6At`; the decl link is
excluded by `LinkSeg`). -/
theorem retPin3 (p : Equiv.Fragment.Prog) (m : Module) (o : Orc) : RetPin3 p m o :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hLk hH hS hR hRA hrun => retF6_of_retF6At hLk hH hS hR hRA hrun

/-- **`RetF6At`'s run is the clause's run**: when LLVM2Lean's run returns `r` at `s`, `RetF6At`'s own
returned value and state are `r = .ret w` and `s`, so its `ValRel μ'.ι cv.dt v w`, `μ.Le μ'` and the
rest are about `r` and `s` (what case 5's `RetResumeF6` reads at a function link). -/
theorem retF6At_run_eq {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {o : Orc} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {wild : Bool}
    {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop} {r : Ret} {s : St}
    (hRA : RetF6At q F o μ x cv cl wild Rq Ad) (hrun : ∀ X, cl.run X = .ret [] (.ok (.inr r), s)) :
    ∃ (v : dvalue) (w : Val) (st' : FusedS) (μ' : MemMap), r = .ret w ∧ μ.Le μ' ∧
      Equiv.Bridge.ValRel μ'.ι cv.dt v w ∧ GlueF6Step.RetValOk6V v w wild ∧ Glue.RetFrame cv.s0 st' ∧
      FrameBack cl.s0 s ∧ Equiv.Whole.RelF6.CalleeKeep6 cl.s0 s ∧ s.accessFree = true := by
  obtain ⟨v, w, st', s', μ', -, hRF, -, hrun', hFB, hLe, hV, hOk, -, -, -, hCK, hAF, -⟩ := hRA
  have h := (hrun (fun _ => default)).symm.trans (hrun' (fun _ => default))
  simp only [T.ret.injEq, Except.ok.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  exact ⟨v, w, st', μ', rfl, hLe, hV, hOk, hRF, hFB, hCK.1, hAF⟩

/-- **A returned frame at a function link returns a value**: `RetF6`'s base/fn arm gives `r = .ret w`
with `w` related to Vellvm's returned `v` at an extension `μ'` of `μ` (`retF6At_run_eq`). -/
theorem retF6_seg_ret {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {lk : Link} {r : Ret} {s : St}
    (h : RetF6Seg p ws m F genv o μ x lk r s) :
    ∃ (cv : SegV) (cl : SegL) (v : dvalue) (w : Val) (μ' : MemMap), LinkSeg lk cv cl ∧ r = .ret w ∧
      μ.Le μ' ∧ Equiv.Bridge.ValRel μ'.ι cv.dt v w := by
  obtain ⟨-, -, cv, cl, hLk, -, -, -, hRA, hrun⟩ := h
  obtain ⟨v, w, -, μ', hr, hLe, hV, -⟩ := retF6At_run_eq hRA hrun
  exact ⟨cv, cl, v, w, μ', hLk, hr, hLe, hV⟩

/-- **No unwinding return at a declaration link** (`StrShape.noUnwind`: F6's library calls do not
unwind; the decl arm states `r = .ret w`). -/
theorem not_retF6_decl_unwind {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {c : CallTarget} {s0 : St} {sv : FusedS} {sl : St} {dt : dtyp}
    {fc : FnFrame} {e : Val} {s : St} :
    ¬ RetF6 p ws m F genv o μ x (.decl c s0 sv sl dt fc) (.unwind e) s := by
  rintro ⟨w, h, -⟩
  cases h

/-! ## 3. Environment frames -/

section Env
local instance : Who := Who.main

/-- The loop of the machine from frame `fr` (`Module.call`'s body after `init`). -/
abbrev actLoop (m : Module) (fr : CallFrame) : M Ret :=
  iter (bigStep (sem {} m) (callBig (sem {} m))) fr

/-- **The pending library call**: the call `c` the suspended caller made at state `s0` is, so far,
the trace `l` followed by the rest of the environment frame `e`'s activation from state `s`. -/
def EnvPending (m : Module) (o : Orc) (c : CallTarget) (s0 : St) (l : List Event) (e : EnvFrame)
    (s : St) : Prop :=
  (Module.call {} m c : M Ret).run o s0 = T.prepend l ((actLoop m (.env e)).run o s)

end Env

/-! ## 4. The stack and the invariant -/

/-- **The suspended frames** below a top frame at position `x` with link `lk`: each function frame
is a `CallerF6` relative to the frame above it, and the frames below it are indexed by its own
call position `xc` and link `lkc`, down to an environment frame at the bottom (the start frame, or
it in exit processing), which any link accepts.

`bottom` is deliberately unconstrained: it accepts any `[.env e]` with `e.exit.isSome`, at any `x`
and `lk` and any exit kind, so it is not pinned to `EnvFrame.start` (`exit = some .main`). No case
reads more: cases 5 and 6 return into the start frame and read only `exit.isSome`. -/
inductive StackF6 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) : VPos → Link → List CallFrame → Prop
  | bottom {x : VPos} {lk : Link} {e : EnvFrame} :
      e.exit.isSome = true → StackF6 p ws m F genv o μ x lk [.env e]
  | caller {x xc : VPos} {lk lkc : Link} {fr : FnFrame} {st : List CallFrame} :
      CallerF6 p ws m F genv o μ x xc lk lkc fr → StackF6 p ws m F genv o μ xc lkc st →
      StackF6 p ws m F genv o μ x lk (.fn fr :: st)

/-- **Moving the stack** to a later position of the top frame (a `μ` extension, Vellvm steps
`x → x'` with the same callers, a log extension): what cases 2, 3 and 5 need to carry `StackF6`
across a step of the top frame. Proved for every `o` by `stackMove` (ArgvStrChainCaller), from `CallerF6`'s pinning (`MemMap.Le.trans`, `VSteps6` transitivity and
`LogExt.trans`). -/
def StackMove (p : Equiv.Fragment.Prog) (m : Module) (o : Orc) : Prop :=
  ∀ (ws : List FnWit) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (μ μ' : MemMap) (x x' : VPos) (lk : Link) (st : List CallFrame),
    StackF6 p ws m F genv o μ x lk st → μ.Le μ' → VSteps6 (Equiv.Corr.lower p) F x x' →
    x'.callers = x.callers → Equiv.Whole.RunHypF3.LogExt x.log x'.log →
    StackF6 p ws m F genv o μ' x' lk st

/-- **The context**: the F6 program, its correspondence and run hypothesis, and the `argv` blocks
at `μ` (`μ.ι` injective, `argv`'s string block `sb` and the pointer array `sb + 1`;
`strAcc_inst_of_mid`'s `hI`/`h2`/`h1`). Monotone in `μ` (`MemMap.Le` keeps `blockOf`). -/
def ChainCtx (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (μ : MemMap)
    (sb : BlockId) : Prop :=
  CorrWith ws (Equiv.Corr.lower p) m ∧ Equiv.Fragment.InF6 p ∧ RunHypF6 p ∧ μ.ι.Injective ∧
    (∃ b2, μ.ι.blockOf (N.ofNat 2) = some (sb, b2)) ∧
    (∃ b1, μ.ι.blockOf (N.ofNat 1) = some (sb + 1, b1))

/-- **The configuration's clause at `μ`, `x`, link `lk`**, by machine state. -/
def ChainAt (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (x : VPos) (lk : Link) : MCfg → Prop
  | (.exec (.fn fr) st, s) =>
      FrameF6At p ws m F genv o μ x lk fr s ∧ StackF6 p ws m F genv o μ x lk st
  | (.call c st, s) => CallF6 p ws m F genv o μ x lk c s ∧ StackF6 p ws m F genv o μ x lk st
  | (.exec (.env e) st, s) =>
      (∃ c s0 l d sv sl dt fc, c.code = .decl d ∧ lk = .decl c s0 sv sl dt fc ∧ CallF6 p ws m F genv o μ x lk c s0 ∧
        EnvPending m o c s0 l e s ∧ StackF6 p ws m F genv o μ x lk st) ∨
        (st = [] ∧ e.exit.isSome = true)
  | (.ret r st, s) =>
      (RetF6 p ws m F genv o μ x lk r s ∧ StackF6 p ws m F genv o μ x lk st) ∨ st = []

/-- **Chain invariant C** at a configuration `y` of the run of `m` at `o`, string block `sb`. -/
def ChainF6 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (sb : BlockId) (y : MCfg) : Prop :=
  ∃ (μ : MemMap) (x : VPos) (lk : Link), ChainCtx p ws m μ sb ∧ ChainAt p ws m F genv o μ x lk y

/-! ## 5. The six cases -/

/-- Case 2: a running function frame at a non-call instruction or an intrinsic call. -/
def ChainCase2 (m : Module) (y : MCfg) : Prop :=
  ∃ fr st i, y.1 = .exec (.fn fr) st ∧ headInst m fr = some i ∧
    ∀ c, i = .call c → ∃ ii, c.callee = .intrinsic ii

/-- Case 3: a running function frame at its terminator (`br`, `switch`, `ret`; `unreachable` and
the poison branches end in `.inr` and need no successor). -/
def ChainCase3 (m : Module) (y : MCfg) : Prop :=
  ∃ fr st, y.1 = .exec (.fn fr) st ∧ headInst m fr = none

/-- Case 4: a running function frame at a call of a `.defined` or `.external` callee (the
suspend), or a pending call of a function (`init`). -/
def ChainCase4 (m : Module) (y : MCfg) : Prop :=
  (∃ fr st c, y.1 = .exec (.fn fr) st ∧ headInst m fr = some (.call c) ∧
    ((∃ g, c.callee = .defined g) ∨ ∃ d, c.callee = .external d)) ∨
  ∃ c st g, y.1 = .call c st ∧ c.code = .fn g

/-- Case 5: a return into a function frame (`fnResume`), whichever frame produced it. -/
def ChainCase5 (y : MCfg) : Prop :=
  ∃ r fr st, y.1 = .ret r (.fn fr :: st)

/-- Case 6: a pending call of a declaration, every environment frame step (acting or in exit
processing), and every return into an environment frame. -/
def ChainCase6 (y : MCfg) : Prop :=
  (∃ c st d, y.1 = .call c st ∧ c.code = .decl d) ∨ (∃ e st, y.1 = .exec (.env e) st) ∨
    ∃ r e st, y.1 = .ret r (.env e :: st)

/-- **The setting of a chain step**: `StrCtx`, at the Vellvm program's function table `F` and
globals `genv` and witnesses `ws`. `F` and `genv` are those of an entry of `p`'s run (`Entry6`) at
the chosen table `F6EntryF0.F0 p`. -/
def ChainSetting (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (f : FnId)
    (fn : Func) (l : List Event) (s1 : St) : Prop :=
  StrCtx p m f fn l s1 ∧ CorrWith ws (Equiv.Corr.lower p) m ∧
    Equiv.Whole.GlueF1.FunTable (Equiv.Corr.lower p) F genv ∧
    ∃ e : Equiv.Whole.RunHypF3.FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos,
      Equiv.Whole.F6.Entry6 p e ∧ e.1 = Equiv.Whole.F6EntryF0.F0 p ∧ F = e.1 ∧ genv = e.2.2.2.1.2.2

/-- **Case 1 (start)**: the first configuration is related. -/
def ChainStart : Prop :=
  ∀ p ws m F genv f fn l s1, ChainSetting p ws m F genv f fn l s1 →
    ∀ (l' : List Event) (c : CallTarget) (s : St),
      (mainSetupG m f (argcArgsL "todo")).run (oracleOf6 p m "todo") St.init = .ret l' (.ok c, s) →
      ChainF6 p ws m F genv (oracleOf6 p m "todo") s1.mem.blocks.size (.call c rootStack, s)

/-- **A chain step in the case `K`**: from a related, reached configuration with `accessFree`
(`AccessFreeStmt`), a machine step in `K` that continues reaches a related configuration. -/
def ChainStepIn (K : Module → MCfg → Prop) : Prop :=
  ∀ p ws m F genv f fn l s1, ChainSetting p ws m F genv f fn l s1 →
    ∀ (y y' : MCfg) (l' : List Event),
      ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") y →
      ChainF6 p ws m F genv (oracleOf6 p m "todo") s1.mem.blocks.size y →
      y.2.accessFree = true → K m y →
      machineT {} m (oracleOf6 p m "todo") y = .ret l' (.inl y') →
      ChainF6 p ws m F genv (oracleOf6 p m "todo") s1.mem.blocks.size y'

/-- Case 2. -/
def ChainStep2 : Prop := ChainStepIn ChainCase2
/-- Case 3. -/
def ChainStep3 : Prop := ChainStepIn ChainCase3
/-- Case 4. -/
def ChainStep4 : Prop := ChainStepIn ChainCase4
/-- Case 5. -/
def ChainStep5 : Prop := ChainStepIn fun _ y => ChainCase5 y
/-- Case 6. -/
def ChainStep6 : Prop := ChainStepIn fun _ y => ChainCase6 y

/-- **C at every reached configuration** (the assembly's statement, consumed by `strLinkV_of_chain`). -/
def ChainStmt : Prop :=
  ∀ p ws m F genv f fn l s1, ChainSetting p ws m F genv f fn l s1 →
    ∀ y, ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") y →
      ChainF6 p ws m F genv (oracleOf6 p m "todo") s1.mem.blocks.size y

/-- **Coverage** (`chainCases_cover`): every step that continues from a related,
reached configuration is in one of the cases 2 to 6. Other states (an `.indirect` callee, a return
with no frame below) are refuted from `ChainF6` or have no `.inl` step. -/
def ChainCover : Prop :=
  ∀ p ws m F genv f fn l s1, ChainSetting p ws m F genv f fn l s1 →
    ∀ (y y' : MCfg) (l' : List Event),
      ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") y →
      ChainF6 p ws m F genv (oracleOf6 p m "todo") s1.mem.blocks.size y →
      machineT {} m (oracleOf6 p m "todo") y = .ret l' (.inl y') →
      ChainCase2 m y ∨ ChainCase3 m y ∨ ChainCase4 m y ∨ ChainCase5 y ∨ ChainCase6 y

/-- **The assembly of C**: the start, the five step cases and coverage give `ChainF6` at every
`ReachL` configuration; `accessFree` comes from `AccessFreeStmt`. -/
theorem chainStmt_of_cases (h1 : ChainStart) (h2 : ChainStep2) (h3 : ChainStep3)
    (h4 : ChainStep4) (h5 : ChainStep5) (h6 : ChainStep6) (hC : ChainCover)
    (hAF : AccessFreeStmt) : ChainStmt := by
  intro p ws m F genv f fn l s1 hS y hy
  induction hy with
  | start h => exact h1 p ws m F genv f fn l s1 hS _ _ _ h
  | step hy hst ih =>
    have hA := hAF p m f fn l s1 hS.1 _ hy
    rcases hC p ws m F genv f fn l s1 hS _ _ _ hy ih hst with hk | hk | hk | hk | hk
    · exact h2 p ws m F genv f fn l s1 hS _ _ _ hy ih hA hk hst
    · exact h3 p ws m F genv f fn l s1 hS _ _ _ hy ih hA hk hst
    · exact h4 p ws m F genv f fn l s1 hS _ _ _ hy ih hA hk hst
    · exact h5 p ws m F genv f fn l s1 hS _ _ _ hy ih hA hk hst
    · exact h6 p ws m F genv f fn l s1 hS _ _ _ hy ih hA hk hst

end Equiv.Whole.ArgvStrEq
