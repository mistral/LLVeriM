import Equiv.Whole.UBFreePrefixLockCallRet
import Equiv.Whole.PrefixLockInstrF4
import Equiv.Whole.PrefixLockJumpF4
import Equiv.Whole.PrefixLockLibF4
import Equiv.Whole.PrefixLockInvXFrame
import Equiv.Whole.PrefixLockCodeSuffix

/-!
# Layer 4: the lock state `Lk`, the legs, the top

Layer 3 (`path_lock` and the six cases) is generic in the
lock state `Lk`. This file fixes `Lk` and states each **leg** (one `Prop`, `leg_<kind>_stmt`) that
the case needs:

* `Lk z` (facts 1, 2, 4): the segment relation `R_F4X` at some `μ`; LLVM2Lean's run of `main` is
  some events, then the rest of `cl`'s function, then a continuation `K` that passes errors
  through; and the **resume stack** `ResumeOK μ z z.callers cv.s0 cv.dt cl.s0 K`.
* `ResumeOK` (by recursion on the lock's callers): for each caller, the data of `StepF4`'s call
  alternative (`StepF3G` alternative 4) at the call: the caller's lock position `xc`, the callee's
  entry `x1` (`VSteps4` from `xc`), `μ1`, the caller's segments `cvc`/`clc`, its `kV`, `kL`,
  the callee segments' start (`cv.s0 = st1`, `cv.dt = dt'`, `cl.s0 = s1`: what `StepF3G`'s return
  alternative and `call_sim` share), and `call_sim` at `R := R_F4X` (`CallSimX`); `K` resumes `kL` into `clc`'s function and then the
  caller's own `K'` (`resumeK`), and `ResumeOK` holds for the caller at `xc` with `K'`. The current
  position `z` is reached from `x1` in the callee's frame (`VSteps4 x1 z`, same callers, log
  extended), which is what `call_sim` asks of the returning position. Monotone in `μ` and along
  same-frame steps (`ResumeOK.mono`, proved).
* Fact 3 (call heads walk one call node) is not a conjunct: it follows from `R_F4X` at `z`
  (the code is the fragment's), `callHeadNWalk_stmt`, proved: `callHeadNWalk`.

The legs:

| leg | statement |
|---|---|
| E entry | `leg_entry_stmt` |
| I instr | `leg_instr_stmt` |
| J jump | `leg_jump_stmt` |
| C call | `leg_call_stmt` |
| R ret | `leg_ret_stmt` |
| L lib | `leg_lib_stmt` |
| T top | `prefixLock_of_legs` (proved here) |

Every leg has the hypotheses of `prefixLock_stmt` (`Setting`, `Kept`, `LibOk`), `CorrWith ws`
and `startL`, and is in the `_of_follow` form with `Reach4` at the real position (needed by
`kept_bad4`). The steps at `R_F4X` (`call_step4X`, `atTerm_step4X`, `call_step4_libX`,
`walkStep4X1`) are InvX threading and are **cited** by the legs, not premises here.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockL4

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
open Equiv.Whole.RunHypF3 (FTab VPos VCaller VStep RunsTo LogExt isCall VMainEntry ArgsPin)
open Equiv.Whole.GlueF4 (Reach4 VStep4 VSteps4 LibCallStep CalleeKeep4 CalleeKeep4Os HeapRetLog4 EntryPinF4 GenvPin
  PinF4)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack contL restL)
open Equiv.Whole.GlueF3 (memAfter StackKept FixedKept LogMatch StackLogged AlignInv)
open Equiv.Whole.UBFreeF4 (Kept Setting)
open Equiv.Whole.UBFreePrefixLockF4 (BadUB4 prefixLock_stmt)
open Equiv.Whole.UBFreeF4Converse4 (converse4_stmt)
open Equiv.Whole.UBFreePrefixLockProofF4
open Equiv.Whole.UBFreePrefixLockCallRet (callLockNext retLockNext)
open Equiv.Whole.VNormRunner (NWalkOneCall)
open LLVM2Lean.IR (Module Mem St Event Outcome Ret CallTarget M FnId Who Label Env)
open FVM (Orc)

set_option autoImplicit false

/-- LLVM2Lean's run after the lock state's segment (`restL m o cl >>= K`): `K`'s type. -/
abbrev KL : Type :=
  Except Outcome Ret × St → FVM.T Event (Except Outcome Ret × St)

/-- The resume continuation of a call: the callee's result goes into the caller's `kL` (the rest of
its block after the `call`), then the rest of the caller's function (`contL`), then the caller's
own continuation `K'`. An error stops. -/
def resumeK (m : Module) (o : Orc) (clc : SegL)
    (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St))
    (K' : KL) : KL
  | (.ok r, s) => (haveI : Who := Who.main; kL (LLVM2Lean.IR.Module.call {} m) r s) >>=
      contL m o clc.f clc.fn >>= K'
  | (.error e, s) => .ret [] (.error e, s)

/-- **`call_sim` at `R_F4X`**: `StepF4`'s call alternative's last conjunct (`GlueF3.StepF3G`
alternative 4, with `Ss := VSteps4`, `S1 := VStep4`, `keepG := CalleeKeep4Os` (the callee keeps
the OS state unstarted), `logK := logKX` (`HeapRetLog4 ∧ Exact3`; `call_step4X` gives it),
`R := R_F4X`), verbatim, for the call from `xc` (segments `cvc`/`clc`) to the
callee entry `x1`. -/
def CallSimX (q : mcfg dtyp) (ws : List FnWit) (m : Module) (F : FTab) (genv : rmap dvalue) (o : Orc)
    (μ1 : MemMap) (xc x1 : VPos) (cvc : SegV) (clc : SegL) (dt' : dtyp)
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
    Equiv.Whole.PrefixLockInvXFrame.logKX q F μ' y s2.mem →
    ∃ x2 : VPos, VStep4 q F y x2 ∧ x2.callers = xc.callers ∧ LogExt y.log x2.log ∧
      ∃ n < clc.fuel, R_F4X q ws m F genv o μ' x2 { cvc with seg := kV (.inr v), st := retSt st1 st2 fm }
        { clc with run := fun X => kL X (.ret w) s2, fuel := n }

/-- **The resume stack** (fact 4), by recursion on the lock's callers: `ResumeOK … μ z cs K`, with
`cs = z.callers` at the top. For a caller, the call's data (`CallSimX` at the caller's lock
position `xc`, whose callers are the rest `cs`), the callee entry `x1` one call step after `xc`
and `z` reached from `x1` in the callee's frame; `K` resumes into the caller (`resumeK`) and the
caller's `K'` has its own resume stack at `xc`. -/
def ResumeOK (q : mcfg dtyp) (ws : List FnWit) (m : Module) (F : FTab) (genv : rmap dvalue) (o : Orc) :
    MemMap → VPos → List VCaller → FusedS → dtyp → St → KL → Prop
  | _, _, [], _, _, _, _ => True
  | μ, z, _ :: cs, sv0, dt0, sl0, K =>
    ∃ (μc μ1 : MemMap) (xc x1 : VPos) (cvc : SegV) (clc : SegL) (dt' : dtyp)
      (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 : FusedS) (s1 : St)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St))
      (K' : KL),
      -- the callee's frame, from its entry to `z`
      μ1.Le μ ∧ VSteps4 q F x1 z ∧ x1.callers = z.callers ∧ LogExt x1.log z.log ∧
      -- the callee's segments start at the call (`entryV … st1`, `entryL … s1`, return type `dt'`)
      sv0 = st1 ∧ dt0 = dt' ∧ sl0 = s1 ∧
      -- the call, from the caller's position `xc`
      μc.Le μ1 ∧ VSteps4 q F xc x1 ∧ LogExt xc.log x1.log ∧ xc.callers = cs ∧
      CallSimX q ws m F genv o μ1 xc x1 cvc clc dt' kV st1 s1 kL ∧
      -- the continuation resumes into the caller, whose own stack is OK at `xc`
      K = resumeK m o clc kL K' ∧ (∀ e s, K' (.error e, s) = .ret [] (.error e, s)) ∧
      ResumeOK q ws m F genv o μc xc cs cvc.s0 cvc.dt clc.s0 K'

/-- **`ResumeOK` is monotone** in `μ` and along steps of the callee's frame (same callers, log
extended): the case of a step that neither calls nor returns (instr, jump, lib), and of `μ`
growing at a step. -/
theorem ResumeOK.mono {q : mcfg dtyp} {ws : List FnWit} {m : Module} {F : FTab} {genv : rmap dvalue}
    {o : Orc} {μ μ' : MemMap} {z z' : VPos} {cs : List VCaller} {sv0 : FusedS} {dt0 : dtyp} {sl0 : St}
    {K : KL}
    (h : ResumeOK q ws m F genv o μ z cs sv0 dt0 sl0 K) (hμ : μ.Le μ') (hs : VSteps4 q F z z')
    (hc : z'.callers = z.callers) (hl : LogExt z.log z'.log) :
    ResumeOK q ws m F genv o μ' z' cs sv0 dt0 sl0 K := by
  match cs, h with
  | [], _ => trivial
  | _ :: _, ⟨μc, μ1, xc, x1, cvc, clc, dt', kV, st1, s1, kL, K', h1, hx1, hcx, hlx, rest⟩ =>
    exact ⟨μc, μ1, xc, x1, cvc, clc, dt', kV, st1, s1, kL, K', h1.trans hμ, hx1.trans hs,
      hcx.trans hc.symm, hlx.trans hl, rest⟩

/-- **The lock state** (layer 4). `f`/`args` is LLVM2Lean's
entry (`startL`), `genv` Vellvm's global environment (fixed along `VStep4`). -/
def Lk (q : mcfg dtyp) (ws : List FnWit) (m : Module) (F : FTab) (genv : rmap dvalue) (o : Orc)
    (f : FnId) (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val)) (z : VPos) : Prop :=
  ∃ (μ : MemMap) (cv : SegV) (cl : SegL) (evs : List Event) (K : KL),
    R_F4X q ws m F genv o μ z cv cl ∧
    (∀ e s, K (.error e, s) = .ret [] (.error e, s)) ∧
    Equiv.Whole.runL m f args o = FVM.T.prepend evs (restL m o cl >>= K) ∧
    ResumeOK q ws m F genv o μ z z.callers cv.s0 cv.dt cl.s0 K

/-- `Lk` gives the stop case's `LockAt` (facts 1 and 2). -/
theorem Lk.lockAt {q : mcfg dtyp} {ws : List FnWit} {m : Module} {F : FTab} {genv : rmap dvalue}
    {o : Orc} {f : FnId} {args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val)} {z : VPos}
    (h : Lk q ws m F genv o f args z) : LockAt q ws m F genv o f args z := by
  obtain ⟨μ, cv, cl, evs, K, hR, hK, hrun, -⟩ := h
  exact ⟨μ, cv, cl, hR, evs, K, hK, hrun⟩

/-! ## The legs (statements) -/

/-- The context every leg has: `prefixLock_stmt`'s hypotheses at `p m file`, an oracle `o`, the
correspondence witnesses `ws`, LLVM2Lean's entry `f`/`args`. -/
def LegCtx (p : Equiv.Fragment.Prog) (m : Module) (file : String) (ws : List FnWit) (o : Orc)
    (f : FnId) (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val)) : Prop :=
  Setting p m file ∧ Kept p ∧ CorrWith ws (Equiv.Corr.lower p) m ∧
    Equiv.Whole.startL m file = some (f, args) ∧ Equiv.Whole.LibOk m file o

/-- **E: entry**. LLVM2Lean's entry exists, and at every `Reach4` entry witness `x0`
(the data of `Reach4` at `VSteps4.refl`) either LLVM2Lean's run is UB or the lock holds at `x0`
itself, with `genv := x0.st.2.2`. -/
def leg_entry_stmt : Prop :=
  ∀ p m file, Setting p m file → Kept p →
    ∃ f args, Equiv.Whole.startL m file = some (f, args) ∧
      ∀ ws o, LegCtx p m file ws o f args →
      ∀ (F : FTab) fv a s0 (x0 : VPos),
        TauTo (Equiv.Whole.runV p)
          (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) →
        VMainEntry (Equiv.Corr.lower p) F fv a s0 x0 →
        EntryPinF4 (Equiv.Corr.lower p) s0 → GenvPin (Equiv.Corr.lower p) s0 → ArgsPin a →
        PinF4 (Equiv.Corr.lower p) F s0 a →
        DoneL m f args o ∨ Lk (Equiv.Corr.lower p) ws m F x0.st.2.2 o f args x0

/-- **I: instruction**: `instr_case_of_follow`'s premise at `Lk`. -/
def leg_instr_stmt : Prop :=
  ∀ p m file ws o f args, LegCtx p m file ws o f args → ∀ (F : FTab) (genv : rmap dvalue),
  ∀ x x' z, Reach4 p F x → Lk (Equiv.Corr.lower p) ws m F genv o f args z → SimPos F x z →
    InstrStep (Equiv.Corr.lower p) F x x' →
    DoneL m f args o ∨ ∃ z', InstrStep (Equiv.Corr.lower p) F z z' ∧ Lk (Equiv.Corr.lower p) ws m F genv o f args z'

/-- **J: jump**: `jump_case_of_follow`'s premise at `Lk`. -/
def leg_jump_stmt : Prop :=
  ∀ p m file ws o f args, LegCtx p m file ws o f args → ∀ (F : FTab) (genv : rmap dvalue),
  ∀ x x' z, Reach4 p F x → Lk (Equiv.Corr.lower p) ws m F genv o f args z → SimPos F x z →
    JumpStep (Equiv.Corr.lower p) F x x' →
    DoneL m f args o ∨ ∃ z', JumpStep (Equiv.Corr.lower p) F z z' ∧ Lk (Equiv.Corr.lower p) ws m F genv o f args z'

/-- **C: call**: `call_case_stmt` at `Lk`. The successor `z'` is the lock's own callee
entry (`call_step4X`'s `x1`, whose head caller carries the lock's continuation `post`), not
`callLockNext z x'` (the real one): `ResumeOK`'s `CallSimX` speaks of `x1`, and `SimPos F x' z'`
relates the two head callers by `CallerSim` (`vstep_call_real`, `callHeadNWalk`). -/
def leg_call_stmt : Prop :=
  ∀ p m file ws o f args, LegCtx p m file ws o f args → ∀ (F : FTab) (genv : rmap dvalue),
  ∀ x x' z, Reach4 p F x → Lk (Equiv.Corr.lower p) ws m F genv o f args z → SimPos F x z →
    CallStep (Equiv.Corr.lower p) F x x' → x'.st.2.2 = x.st.2.2 →
    DoneL m f args o ∨ ∃ z', Lk (Equiv.Corr.lower p) ws m F genv o f args z' ∧ SimPos F x' z'

/-- **R: return**: `ret_case`'s `hLk` at `Lk` (successor `retLockNext z x'`). -/
def leg_ret_stmt : Prop :=
  ∀ p m file ws o f args, LegCtx p m file ws o f args → ∀ (F : FTab) (genv : rmap dvalue),
  ∀ x x' z, Reach4 p F x → Lk (Equiv.Corr.lower p) ws m F genv o f args z → SimPos F x z →
    RetStep (Equiv.Corr.lower p) F x x' → x'.st.2.2 = x.st.2.2 →
    DoneL m f args o ∨ Lk (Equiv.Corr.lower p) ws m F genv o f args (retLockNext z x')

/-- **L: library call**: `lib_case_of_follow`'s premise at `Lk`. -/
def leg_lib_stmt : Prop :=
  ∀ p m file ws o f args, LegCtx p m file ws o f args → ∀ (F : FTab) (genv : rmap dvalue),
  ∀ x x' z, Reach4 p F x → Lk (Equiv.Corr.lower p) ws m F genv o f args z → SimPos F x z →
    LibCallStep F x x' → Equiv.Whole.GlueF4.LibHeadOK (Equiv.Corr.lower p) x →
    DoneL m f args o ∨ ∃ z', LibCallStep F z z' ∧ Lk (Equiv.Corr.lower p) ws m F genv o f args z'

/-- **Fact 3 from fact 1**: at an `R_F4X` position, a call head walks one call
node (the code is the fragment's: `nwalkOneCall_of_okD4`). -/
def callHeadNWalk_stmt : Prop :=
  ∀ p m file ws o f args, LegCtx p m file ws o f args → ∀ (F : FTab) (genv : rmap dvalue),
  ∀ μ z cv cl, R_F4X (Equiv.Corr.lower p) ws m F genv o μ z cv cl →
  ∀ i c, z.top.code = i :: c → isCall i = true → NWalkOneCall F (denote_instr i z.top.va) z.st

/-! ## T: the top (proved from the legs) -/

/-- The call case with fact 3 read at the lock position (`SimPos` has the same top frame and
state). -/
theorem call_case_lk {q : mcfg dtyp} {F : FTab} {Ok Lk' : VPos → Prop} {Done : Prop}
    (hNW : ∀ z, Lk' z → ∀ i c, z.top.code = i :: c → isCall i = true →
      NWalkOneCall F (denote_instr i z.top.va) z.st)
    (hSite : ∀ x, Ok x → ∀ i c, x.top.code = i :: c → isCall i = true →
      ∃ (b : block dtyp) (pre : code dtyp), RM.find x.top.cur x.top.bmap = some b ∧ b.blk_code = pre ++ i :: c)
    (hS1 : ∀ z, Lk' z → ∀ i c, z.top.code = i :: c → isCall i = true →
      ∀ dt cc fv args K s1, Equiv.Whole.VNormRunner.CallPrem F (denote_instr i z.top.va) z.st dt cc fv args K s1 →
        s1 = z.st)
    (hLk : ∀ x x' z, Ok x → Lk' z → SimPos F x z → CallStep q F x x' → x'.st.2.2 = x.st.2.2 →
      Done ∨ Lk' (callLockNext z x')) :
    call_case_stmt q F Ok Lk' Done := by
  intro x x' z hx hz hs hstep hg
  have h := Equiv.Whole.UBFreePrefixLockCallRet.call_case
    (q := q) (F := F) (Ok := fun x => Ok x ∧ ∃ z, Lk' z ∧ SimPos F x z) (Lk := Lk') (Done := Done)
    (fun x ⟨_, z, hz, hs⟩ i c hc hi => by
      obtain ⟨ht, hst, -, -⟩ := hs
      have := hNW z hz i c (ht ▸ hc) hi
      rw [ht, hst]; exact this)
    (fun x ⟨hx, _⟩ i c hc hi => hSite x hx i c hc hi)
    (fun x ⟨_, z, hz, hs⟩ i c hc hi dt cc fv args K s1 hp => by
      obtain ⟨ht, hst, -, -⟩ := hs
      rw [hst]
      exact hS1 z hz i c (ht ▸ hc) hi dt cc fv args K s1 (by rw [← ht, ← hst]; exact hp))
    (fun x x' z ⟨hx, _⟩ hz hs hstep hg => hLk x x' z hx hz hs hstep hg)
  exact h x x' z ⟨hx, z, hz, hs⟩ hz hs hstep hg

/-- An entry position is related to itself (no callers). -/
theorem simPos_entry {q : mcfg dtyp} {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS}
    {x0 : VPos} (h : VMainEntry q F fv a s0 x0) : SimPos F x0 x0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, trivial⟩

/-- **Fact 3, proved**: the call head at an `R_F4X` position is an instruction of
a block of the current definition (`PosAt` and `vblockOf_mem`), so it is `callOkD4`
(`callOkD4_of_f4frD`) and walks one call node (`nwalkOneCall_of_okD4`). -/
theorem callHeadNWalk : callHeadNWalk_stmt := by
  intro p m file ws o f args hC F genv μ z cv cl hR i c hcode hi
  have hD : InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hC.1.1
  obtain ⟨-, d, w, hH, -, -, -, hB⟩ := hR
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hH.2.1
  have hmem : ∃ vb, vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code := by
    rcases hB.imp Equiv.Whole.RelF4.AtBlockF4Os.toAt Equiv.Whole.RelF4.MidBlockF4Os.toMid with hB | hB
    · obtain ⟨lb, b, vb, sc0, vs, ρ, s, -, hvb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpos, -⟩ := hB
      refine ⟨vb, (Equiv.Whole.Scope.vblockOf_mem hvb).1, ?_⟩
      rw [← (hpos z rfl).2.1, hcode]; exact List.mem_cons_self
    · obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, -, hvb, -, -, hc0, -, -, -, -, -, -, -,
        -, -, -, -, -, -, hpos, -⟩ := hB
      refine ⟨vb, (Equiv.Whole.Scope.vblockOf_mem hvb).1, ?_⟩
      rw [hc0, ← (hpos z rfl).2.1, hcode]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨vb, hvb, hiv⟩ := hmem
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins with
  | INSTR_Call fn as anns obs =>
    have hok := Equiv.Corr.callOkD4_of_f4frD hD hdm hvb hiv ⟨fn, as, anns, obs, rfl⟩
    exact Equiv.Whole.UBFreePrefixLockCallRet.nwalkOneCall_of_okD4 F
      (fr := false) (names := _) (libs := _) (gl := _) (ha := Equiv.Corr.hasAllocaD d) hi hok _ _
  | _ => simp [isCall] at hi
/-- **The call site at a `Reach4` position**,
from `PrefixLockCodeSuffix.Reach4.codeSuffix`: the top frame's code is the rest of
the block at `x.top.cur`, so a head instruction `i` follows a prefix `pre` of that block's code.
This is `call_case`'s `hSite`, and `CallerSim`'s pin for the caller pushed by a call at `x`. -/
theorem callSite_of_reach4 {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (hx : Reach4 p F x)
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} (hcode : x.top.code = i :: c) :
    ∃ (b : block dtyp) (pre : code dtyp), RM.find x.top.cur x.top.bmap = some b ∧
      b.blk_code = pre ++ i :: c := by
  obtain ⟨b, pre, hb, hbc⟩ := (Equiv.Whole.PrefixLockCodeSuffix.Reach4.codeSuffix hx).1
  exact ⟨b, pre, hb, hcode ▸ hbc⟩

/-- **`prefixLock_stmt` from the legs** (layer 4's top): the entry gives `Lk` at `Reach4`'s entry
witness `x0` (or `Done`), `path_lock` follows the real `VSteps4` path from `x0` to the `BadUB4`
position with the six cases, each from its leg. -/
theorem prefixLock_of_legs (hCv : converse4_stmt) (hE : leg_entry_stmt) (hI : leg_instr_stmt)
    (hJ : leg_jump_stmt) (hC : leg_call_stmt) (hR : leg_ret_stmt) (hL : leg_lib_stmt) :
    prefixLock_stmt := by
  intro p m file hS hK
  obtain ⟨f, args, hst, hE'⟩ := hE p m file hS hK
  refine ⟨f, args, hst, ?_⟩
  intro o hO F x hx hb
  obtain ⟨ws, hcw⟩ := hS.2.2.1.1
  have hctx : LegCtx p m file ws o f args := ⟨hS, hK, hcw, hst, hO⟩
  have hx' := hx
  obtain ⟨fv, a, s0, x0, ht, hm, hs, he, hg, ha, hp⟩ := hx'
  have hx0 : Reach4 p F x0 := ⟨fv, a, s0, x0, ht, hm, .refl _, he, hg, ha, hp⟩
  have hD : InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hS.1
  have hLm : InF4L m := Equiv.Corr.inF4L_of_corrP hD hS.1 hS.2.1 hS.2.2.1
  rcases hE' ws o hctx F fv a s0 x0 ht hm he hg ha hp with hd | hz0
  · obtain ⟨evs, why, s, h⟩ := hd
    exact ⟨evs, why, s, h⟩
  obtain ⟨evs, why, s, h⟩ := path_lock (q := Equiv.Corr.lower p) (F := F) (Ok := Reach4 p F)
    (Lk := Lk (Equiv.Corr.lower p) ws m F x0.st.2.2 o f args) (Done := DoneL m f args o)
    (fun _ _ hx h => reach4_step hx h)
    (Equiv.Whole.PrefixLockInstrF4.instr_case_of_follow (hI p m file ws o f args hctx F _))
    (Equiv.Whole.PrefixLockJumpF4.jump_case_of_follow (hJ p m file ws o f args hctx F _))
    (hC p m file ws o f args hctx F _)
    (Equiv.Whole.UBFreePrefixLockCallRet.ret_case (hR p m file ws o f args hctx F _))
    (Equiv.Whole.PrefixLockLibF4.lib_case_of_follow (hL p m file ws o f args hctx F _))
    (stop_case hCv hK ws m F _ o f args hcw hD hLm (fun _ h => h.lockAt))
    hs hx0 hz0 (simPos_entry hm) hb
  exact ⟨evs, why, s, h⟩

/-- **`prefixLock_stmt` from the legs**, with fact 3 discharged (`callHeadNWalk`). -/
theorem prefixLock_of_legs' (hCv : converse4_stmt) (hE : leg_entry_stmt) (hI : leg_instr_stmt)
    (hJ : leg_jump_stmt) (hC : leg_call_stmt) (hR : leg_ret_stmt) (hL : leg_lib_stmt) :
    prefixLock_stmt :=
  prefixLock_of_legs hCv hE hI hJ hC hR hL

end Equiv.Whole.PrefixLockL4
