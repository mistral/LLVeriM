import Equiv.Whole.UBFreeF4Converse4
import Equiv.Whole.UBFreeF4ConverseBlkWalk
import Equiv.Whole.VNormRunner

/-!
# Towards a proof of `prefixLock_stmt`

`prefixLock_stmt`
(`UBFreePrefixLockF4`) is proved here from explicit premises, each a `def …_stmt :
Prop` (never an axiom or `sorry`):

* `converse4_stmt` (`UBFreeF4Converse4`): at a lock-related head with the extra
  invariants, a `BadUB4` head outside `BadRange`/`BadIntrRange` is LLVM2Lean UB with no events.
* `walkStep4X_stmt` (this file): `RelF4.walk_step4` with the block invariant
  widened by the four extra invariants of `converse4_stmt` (`InvX` and `IntrUnbound`) and its
  excused alternative read at the head (`Bad4 q F x`). The excuse part holds by
  `walk_step4`'s own proof: every `ExcusedV4` that `walk_step4_instr'`/`walk_step4_lib'` build is
  at `VSteps4.refl` (`RelF4Walk` 2376, 2448, 2628; `WalkLibF4` 202, 271, 2802). Entry and
  preservation of `LogExact`/`ConstExact`/`HeapAlivePos`/`IntrUnbound` are cited; this file only
  carries `InvX`.

## Layers

1. **`Kept` decides the kind** (`kept_bad4`, proved): on a `Reach4` position, `Kept` turns a `Bad4`
   head into a `BadUB4` head outside `BadRange` and `BadIntrRange`, i.e. `converse4_stmt`'s premises.
2. **The walk** (`blk_walk4X`, proved from `walkStep4X_stmt` and `converse4_stmt`): along a stretch
   of code without user calls, either the walk reaches the end of the stretch with the widened
   relation, or LLVM2Lean's segment ends in UB with no events (`LUb`). A `Bad4` head on the way is
   `BadUB4` (layer 1) and `converse4_stmt` gives `LUb`; a `walk_step4` UB is `LUb` directly.
3. **The path**: induction on the `VSteps4` path from the lock's entry to the `BadUB4`
   position, following the lock's steps (walk, call, jump, ret, library call); calls are the real
   ones by `VNormRunner.vstep_call_real`, taken as a premise.
4. **Top**: `entry_main0_F4`/`entry_main_argc_F4`, `vpre_det`, `runAt_of_call_err`,
   `startL_main0`.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreePrefixLockProofF4

open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos SegAt)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable withLogG Reach4 Bad4 VSteps4 LibHeadOK)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (MidBlockF4 InvF4)
open Equiv.Whole.UBFreeF4 (Kept BadIntrRange BadAlignL)
open Equiv.Whole.UBFreePrefixLockF4 (BadUB4)
open Equiv.Whole.UBFreeF4Converse4 (LogExact ConstExact HeapAlivePos IntrUnbound converse4_stmt)
open LLVM2Lean.IR (Module Mem St)
open FVM (Orc)

set_option autoImplicit false

/-! ## Layer 1: `Kept` decides the kind of a reachable `Bad4` head -/

/-- **A reachable `Bad4` head under `Kept` is `converse4_stmt`'s**: `BadUB4`, outside `BadRange`
(`AccessInRange64`) and `BadIntrRange` (`IntrRange64`). `Kept` excludes the other kinds:
`BadInbounds` (`InboundsInObject4`), `BadBound` (`MemBound4`), `BadBoundMalloc` (`MallocBound`),
`BadAlignL` (`AlignedRunL`). -/
theorem kept_bad4 {p : Equiv.Fragment.Prog} (hK : Kept p) {F : FTab} {x : VPos} (hx : Reach4 p F x)
    (hb : Bad4 (Equiv.Corr.lower p) F x) :
    BadUB4 (Equiv.Corr.lower p) F x ∧
      ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG (Equiv.Corr.lower p) x) ∧
      ¬ BadIntrRange F x := by
  obtain ⟨hIn, hMB, hMa, hAR, hIR, -, hAL⟩ := hK
  have hnr := hAR F x hx
  have hnir := hIR F x hx
  refine ⟨?_, hnr, hnir⟩
  rcases hb with ((hr | he) | hi | ha | hbd) | hc | hm | hp | hia | hf
  · exact absurd hr hnr
  · exact .inl he
  · exact absurd hi (hIn F x hx)
  · exact .inr (.inl ⟨ha, hAL F x hx⟩)
  · exact absurd hbd (hMB F x hx)
  · exact .inr (.inr (.inl hc))
  · exact absurd hm (hMa F x hx)
  · exact .inr (.inr (.inr (.inr (.inr hp))))
  · exact .inr (.inr (.inr (.inl ⟨hia, hnir⟩)))
  · exact .inr (.inr (.inr (.inr (.inl hf))))

/-! ## Layer 2: the walk, to the end of a call-free stretch or to LLVM2Lean's UB -/

/-- **The widened block invariant**: `InvF4` with `converse4_stmt`'s four extra invariants
(`IntrUnbound` reads only `genv`, which `MidBlockF4` fixes). -/
def InvX (q : mcfg dtyp) (genv : rmap dvalue) (μ : MemMap) (d : VDef) (x : VPos) (cl : SegL) :
    LLVM2Lean.IR.Env → Mem → Prop :=
  fun ρ mem => InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem ∧ LogExact q μ x mem ∧
    ConstExact q μ x mem ∧ HeapAlivePos mem ∧ IntrUnbound q genv

/-- LLVM2Lean's segment ends in UB, with no events. -/
def LUb (cl : SegL) : Prop := ∃ (msg : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg), s')

/-- **One code step with the widened invariant** (premise; statement). `RelF4.walk_step4` with
`InvX` in place of `InvF4`, the UB alternative read on LLVM2Lean only (`LUb`; `walk_step4`'s UB is
on both sides), and the excused alternative read at the head (`Bad4 q F x`: every `ExcusedV4` that
`walk_step4` builds is at `VSteps4.refl`). The program premise `AllocSzOk q` (every `alloca`
allocates Vellvm's store size in LLVM2Lean; `UBFreeF4Converse4.AllocSzOk`) is needed: without it
the statement is false on `allocend_v3i8.ll`'s
`alloca <3 x i8>` (`LogExact` would need 4 = 3).
The legs discharge it from `Kept`'s `AllocEndVec` (`allocSzOk_lower`). -/
def walkStep4X_stmt : Prop :=
  ∀ (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc),
    CorrWith ws q m → InF4D q → InF4L m →
    ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 q ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ q genv cl.s0 → Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem →
    LibTable q F genv → Equiv.Whole.UBFreeF4Converse4.AllocSzOk q →
    MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x) →
    ∀ (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp), x.top.code = i :: c →
    Equiv.Whole.RelF4.isUCall i = false → (∀ n, o.int n ≠ 1) →
    (∃ μ' x', μ.Le μ' ∧ VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ' d x' cl) (some x')) ∨
    LUb cl ∨ Bad4 q F x

/-- `InvX` drops to `InvF4` (`MidBlockF4` is monotone in its invariant). -/
theorem mid_of_midX {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {x : VPos}
    (h : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x)) :
    MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (fun ρ mem => InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem ∧ LogExact q μ x mem ∧
        ConstExact q μ x mem ∧ HeapAlivePos mem ∧ IntrUnbound q genv) (some x) := h

/-- **The walk to UB** (`RelF4Lock.blk_walk4` with `InvX`, proved from `walkStep4X_stmt` and
`converse4_stmt`): along `pre` (no user call), either the walk reaches `rest` with the widened
relation, or LLVM2Lean's segment ends in UB. `hK` is layer 1 along the walk (from `kept_bad4` on a
`Reach4` path). -/
theorem blk_walk4X (hW : walkStep4X_stmt) (hCv : converse4_stmt)
    (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv) (hAS : Equiv.Whole.UBFreeF4Converse4.AllocSzOk q)
    (hK : ∀ y, VSteps4 q F x y → Bad4 q F y →
      BadUB4 q F y ∧ ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG q y) ∧ ¬ BadIntrRange F y)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x))
    (pre rest : code dtyp) (hcode : x.top.code = pre ++ rest) (hnc : Equiv.Whole.RelF4.nUCalls pre = 0)
    (hLO : ∀ n, o.int n ≠ 1) :
    (∃ μ' x', μ.Le μ' ∧ VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = rest ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ' d x' cl) (some x')) ∨
    LUb cl := by
  induction pre generalizing μ x with
  | nil =>
    exact .inl ⟨μ, x, Equiv.Bridge.MemMap.Le.refl μ, .refl x, rfl, .refl _, by simpa using hcode, hS, hM⟩
  | cons i pre ih =>
    have hi : Equiv.Whole.RelF4.isUCall i = false := by
      cases h : Equiv.Whole.RelF4.isUCall i with
      | false => rfl
      | true => simp [Equiv.Whole.RelF4.nUCalls, h] at hnc
    have hpre : Equiv.Whole.RelF4.nUCalls pre = 0 := by
      simpa [Equiv.Whole.RelF4.nUCalls, List.filter_cons, hi] using hnc
    rcases hW q ws m F genv o hC hD hL hH hS hG hGLog hLib hAS hM i (pre ++ rest) (by simpa using hcode)
        hi hLO with
      ⟨μ1, x1, hμ1, hx1, hc1, hl1, hcode1, hS1, hM1⟩ | hub | hb
    · rcases ih hS1 (Equiv.Whole.RelF4.globalsInv_mono hμ1 hG)
          (Equiv.Whole.GlueF4.globalsLogInv_mono hμ1 hGLog) (fun y hy => hK y (hx1.trans hy)) hM1
          hcode1 hpre with
        ⟨μ', x', hμ', hx', hc', hl', hcode', hS', hM'⟩ | hub
      · exact .inl ⟨μ', x', hμ1.trans hμ', hx1.trans hx', hc'.trans hc1, hl1.trans hl', hcode', hS', hM'⟩
      · exact .inr hub
    · exact .inr hub
    · obtain ⟨hu, hnr, hnir⟩ := hK x (.refl x) hb
      exact .inr (hCv q ws m F genv o hC hD hL hH hS hG hGLog hLib (mid_of_midX hM) hu hnr hnir)

/-! ## Layer 3: the path (skeleton and per-case statements)

The real path is a `VSteps4` path from `@main`'s entry to the `BadUB4` position. The lock follows it
through positions `z` related to the real ones by `SimPos`: equal frame, state and log; each caller
has equal frame and call-time state, and its continuation `kV` comes, like the real caller's, from a
`VStep.call` premise (`CallPrem`) on the same tree and state, with the walk visiting one call node
(`NWalkOneCall`); so the two continuations agree at the real return
(`VNormRunner.vstep_call_kV_runsTo`).

The lock's state is a predicate `Lk` on lock positions and LLVM2Lean's goal a proposition `Done`
(`∃ evs why s, runL m f args o = .ret evs (.error (.ub why), s)`). The skeleton `path_lock` is
generic in them; each step kind of `VStep4` (`VStep4.kind`) is a separate premise:

| statement | step |
|---|---|
| `instr_case_stmt` | `VStep.instr` (no library head; walk: `blk_walk4X`) |
| `jump_case_stmt` | `VStep.jump` |
| `call_case_stmt` | `VStep.call` |
| `ret_case_stmt` | `VStep.ret` |
| `lib_case_stmt` | `LibCallStep` |
| `stop_case_stmt` | the `BadUB4` stop (`kept_bad4`, `converse4_stmt`) |

`InvX` entry/preservation is threaded inside each case through the lock state. -/

open Equiv.Whole.RunHypF3 (VCaller VStep RunsTo)
open Equiv.Whole.GlueF4 (VStep4 LibCallStep NoLibHead)
open Equiv.Whole.VNormRunner (CallPrem NWalkOneCall)

/-- Two callers agree for the prefix lock: same frame and call-time state, and both continuations
come from a call premise of **the caller's own call site**. The site is pinned through the block:
the caller frame's current block `b` (`c.frm.cur` in `c.frm.bmap`)
has code `pre ++ i :: c.frm.code`, so `i` is the call instruction the caller is suspended at, and the
premises are read on `denote_instr i c.frm.va` from the caller's call-time state `c.st`, whose walk
meets one call node. -/
def CallerSim (F : FTab) (c c' : VCaller) : Prop :=
  c.frm = c'.frm ∧ c.st = c'.st ∧
    ∃ (b : block dtyp) (pre : code dtyp) (i : Equiv.Whole.RunHypF3.VInstrT) (dt : dtyp) (cc : cconv)
      (fv : dvalue) (args : List (dtyp × dvalue)),
      Vellvm.Syntax.RawIdMaps.RM.find c.frm.cur c.frm.bmap = some b ∧ b.blk_code = pre ++ i :: c.frm.code ∧
      CallPrem F (denote_instr i c.frm.va) c.st dt cc fv args c.kV c.st ∧
      CallPrem F (denote_instr i c.frm.va) c.st dt cc fv args c'.kV c'.st ∧
      NWalkOneCall F (denote_instr i c.frm.va) c.st

/-- Two caller stacks agree pairwise (`CallerSim`). -/
def CallersSim (F : FTab) : List VCaller → List VCaller → Prop
  | [], [] => True
  | c :: cs, c' :: cs' => CallerSim F c c' ∧ CallersSim F cs cs'
  | _, _ => False

/-- **The lock's position simulates the real one**: equal frame, state and log, callers pairwise
`CallerSim` (continuations equal only at the real return, N1). -/
def SimPos (F : FTab) (x z : VPos) : Prop :=
  x.top = z.top ∧ x.st = z.st ∧ x.log = z.log ∧ CallersSim F x.callers z.callers

/-- A non-call instruction step, no library head. -/
def InstrStep (q : mcfg dtyp) (F : FTab) (x x' : VPos) : Prop :=
  VStep q F x x' ∧ NoLibHead q x ∧
    ∃ i c, x.top.code = i :: c ∧ Equiv.Whole.RunHypF3.isCall i = false

/-- A call step of a defined function, no library head. -/
def CallStep (q : mcfg dtyp) (F : FTab) (x x' : VPos) : Prop :=
  VStep q F x x' ∧ NoLibHead q x ∧
    ∃ i c, x.top.code = i :: c ∧ Equiv.Whole.RunHypF3.isCall i = true

/-- A jump step (at the terminator, callers kept). -/
def JumpStep (q : mcfg dtyp) (F : FTab) (x x' : VPos) : Prop :=
  VStep q F x x' ∧ x.top.code = [] ∧ x'.callers = x.callers

/-- A return step (at the terminator, one caller popped). -/
def RetStep (q : mcfg dtyp) (F : FTab) (x x' : VPos) : Prop :=
  VStep q F x x' ∧ x.top.code = [] ∧ ∃ c, x.callers = c :: x'.callers

/-- **Every `VStep4` is of one of the five kinds.** -/
theorem VStep4.kind {q : mcfg dtyp} {F : FTab} {x x' : VPos} (h : VStep4 q F x x') :
    InstrStep q F x x' ∨ CallStep q F x x' ∨ JumpStep q F x x' ∨ RetStep q F x x' ∨
      (LibCallStep F x x' ∧ LibHeadOK q x) := by
  rcases h.1 with ⟨hv, hn⟩ | hl
  · cases hv with
    | instr fr i c cs s s' log log' hc hic hr hla =>
      exact .inl ⟨.instr fr i c cs s s' log log' hc hic hr hla, hn, i, c, hc, hic⟩
    | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hic hp hl hd hn' hb =>
      exact .inr (.inl ⟨.call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hic hp hl hd hn' hb, hn,
        i, c, hc, hic⟩)
    | jump fr cs s s' s'' log tgt b hc ht hf hp =>
      exact .inr (.inr (.inl ⟨.jump fr cs s s' s'' log tgt b hc ht hf hp, hc, rfl⟩))
    | ret fr c cs s s2 s3 log v fm hc ht hfm hk =>
      exact .inr (.inr (.inr (.inl ⟨.ret fr c cs s s2 s3 log v fm hc ht hfm hk, hc, c, rfl⟩)))
  · exact .inr (.inr (.inr (.inr hl)))

/-- **One case of the path** for the step kind `P`: from a real position `x` (with `Ok x`) and a
lock position `z` related by `SimPos`, a real step of kind `P` (keeping the global environment, as
`VStep4`) either reaches LLVM2Lean's UB (`Done`) or is followed by the lock to a related `z'`. -/
def CaseStmt (F : FTab) (Ok Lk : VPos → Prop) (Done : Prop) (P : VPos → VPos → Prop) : Prop :=
  ∀ x x' z, Ok x → Lk z → SimPos F x z → P x x' → x'.st.2.2 = x.st.2.2 →
    Done ∨ ∃ z', Lk z' ∧ SimPos F x' z'

/-- Instruction case (from `blk_walk4X`). -/
def instr_case_stmt (q : mcfg dtyp) (F : FTab) (Ok Lk : VPos → Prop) (Done : Prop) : Prop :=
  CaseStmt F Ok Lk Done (InstrStep q F)

/-- Jump case. -/
def jump_case_stmt (q : mcfg dtyp) (F : FTab) (Ok Lk : VPos → Prop) (Done : Prop) : Prop :=
  CaseStmt F Ok Lk Done (JumpStep q F)

/-- Call case (`vstep_call_real`, `call_target_unique`). -/
def call_case_stmt (q : mcfg dtyp) (F : FTab) (Ok Lk : VPos → Prop) (Done : Prop) : Prop :=
  CaseStmt F Ok Lk Done (CallStep q F)

/-- Return case (`vstep_call_kV_runsTo`, N1). -/
def ret_case_stmt (q : mcfg dtyp) (F : FTab) (Ok Lk : VPos → Prop) (Done : Prop) : Prop :=
  CaseStmt F Ok Lk Done (RetStep q F)

/-- Library-call case (`LibCallStep` determinism). The step carries `VStep4`'s (b2)
guard `LibHeadOK q x`. -/
def lib_case_stmt (q : mcfg dtyp) (F : FTab) (Ok Lk : VPos → Prop) (Done : Prop) : Prop :=
  CaseStmt F Ok Lk Done (fun x x' => LibCallStep F x x' ∧ LibHeadOK q x)

/-- The stop: at a related pair whose real head is `BadUB4`, LLVM2Lean's run is UB
(`kept_bad4` and `converse4_stmt`). -/
def stop_case_stmt (q : mcfg dtyp) (F : FTab) (Ok Lk : VPos → Prop) (Done : Prop) : Prop :=
  ∀ x z, Ok x → Lk z → SimPos F x z → BadUB4 q F x → Done

/-- **The path skeleton** (proved): along a real `VSteps4` path from a related pair to a `BadUB4`
position, `Done`, given the six cases and an `Ok` closed under `VStep4` (`Reach4 p F` is). -/
theorem path_lock {q : mcfg dtyp} {F : FTab} {Ok Lk : VPos → Prop} {Done : Prop}
    (hOk : ∀ x x', Ok x → VStep4 q F x x' → Ok x')
    (hI : instr_case_stmt q F Ok Lk Done) (hJ : jump_case_stmt q F Ok Lk Done)
    (hC : call_case_stmt q F Ok Lk Done) (hR : ret_case_stmt q F Ok Lk Done)
    (hL : lib_case_stmt q F Ok Lk Done) (hS : stop_case_stmt q F Ok Lk Done)
    {x y z : VPos} (hxy : VSteps4 q F x y) (hx : Ok x) (hz : Lk z) (hs : SimPos F x z)
    (hb : BadUB4 q F y) : Done := by
  induction hxy generalizing z with
  | refl x => exact hS x z hx hz hs hb
  | @step x x' y h _ ih =>
    have hg := h.2
    have hx' := hOk x x' hx h
    have key : Done ∨ ∃ z', Lk z' ∧ SimPos F x' z' := by
      rcases VStep4.kind h with h' | h' | h' | h' | h'
      · exact hI x x' z hx hz hs h' hg
      · exact hC x x' z hx hz hs h' hg
      · exact hJ x x' z hx hz hs h' hg
      · exact hR x x' z hx hz hs h' hg
      · exact hL x x' z hx hz hs h' hg
    rcases key with hd | ⟨z', hz', hs'⟩
    · exact hd
    · exact ih hx' hz' hs' hb

/-- `Reach4 p F` is closed under `VStep4` (the skeleton's `Ok`). -/
theorem reach4_step {p : Equiv.Fragment.Prog} {F : FTab} {x x' : VPos} (hx : Reach4 p F x)
    (h : VStep4 (Equiv.Corr.lower p) F x x') : Reach4 p F x' := by
  obtain ⟨fv, a, s0, x0, ht, hm, hs, he, hg, ha, hp⟩ := hx
  exact ⟨fv, a, s0, x0, ht, hm, hs.trans (.step h (.refl _)), he, hg, ha, hp⟩

/-! ## The stop case -/

/-- `R_F4` with the widened invariant `InvX` (fact 1 of the lock state). As in
`R_F4`, the block relation is the one pinned with LLVM2Lean's OS state unstarted at its block state
(`AtBlockF4Os`, `MidBlockF4Os`): a
library output call reads `s.os` (llvm2lean `IR/Sem/Libc/Base.lean:232-234`), and stream `fd` is the
target exactly when `s.os.started = false`. The fact holds at the entries from `St.init` and is kept by
every step of a module without system calls (`m.noOsCalls = true` from the setting; conditions C1/C2).
`InvX` does not change. -/
def R_F4X (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) : Prop :=
  SegAt F cv x ∧
  ∃ (d : VDef) (w : FnWit), HeadF1 q ws m F genv w d cv cl ∧
    GlobalsInv μ q genv cl.s0 ∧ Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem ∧ LibTable q F genv ∧
    (Equiv.Whole.RelF4.AtBlockF4Os q μ m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x) ∨
      Equiv.Whole.RelF4.MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x))

/-- LLVM2Lean's goal: the run of `main` ends in UB. -/
def DoneL (m : Module) (f : LLVM2Lean.IR.FnId) (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val)) (o : Orc) :
    Prop :=
  ∃ evs why s, Equiv.Whole.runL m f args o = .ret evs (.error (.ub why), s)

/-- **The lock state's facts 1 and 2**: the segment relation `R_F4X` at `z`,
and LLVM2Lean's run of `main` is some events, then the rest of `cl`'s function, then a continuation
`K` that passes errors through. -/
def LockAt (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (f : LLVM2Lean.IR.FnId) (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val)) (z : VPos) : Prop :=
  ∃ μ cv cl, R_F4X q ws m F genv o μ z cv cl ∧
    ∃ (evs : List LLVM2Lean.IR.Event)
      (K : Except LLVM2Lean.IR.Outcome LLVM2Lean.IR.Ret × St →
        FVM.T LLVM2Lean.IR.Event (Except LLVM2Lean.IR.Outcome LLVM2Lean.IR.Ret × St)),
      (∀ e s, K (.error e, s) = .ret [] (.error e, s)) ∧
      Equiv.Whole.runL m f args o = FVM.T.prepend evs (Equiv.Whole.GlueF1.restL m o cl >>= K)

/-- `BadUB4` reads only the frame, state and log, not the callers. -/
theorem badUB4_callers {q : mcfg dtyp} {F : FTab} {x z : VPos} (ht : x.top = z.top) (hs : x.st = z.st)
    (hl : x.log = z.log) (h : BadUB4 q F x) : BadUB4 q F z := by
  obtain ⟨xt, xc, xs, xl⟩ := x
  obtain ⟨zt, zc, zs, zl⟩ := z
  simp only at ht hs hl
  subst ht hs hl
  exact h

theorem badRange_callers {q : mcfg dtyp} {F : FTab} {x z : VPos} (ht : x.top = z.top) (hs : x.st = z.st)
    (hl : x.log = z.log) (h : ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG q x)) :
    ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG q z) := by
  obtain ⟨xt, xc, xs, xl⟩ := x
  obtain ⟨zt, zc, zs, zl⟩ := z
  simp only at ht hs hl
  subst ht hs hl
  exact h

theorem badIntrRange_callers {F : FTab} {x z : VPos} (ht : x.top = z.top) (hs : x.st = z.st)
    (hl : x.log = z.log) (h : ¬ BadIntrRange F x) : ¬ BadIntrRange F z := by
  obtain ⟨xt, xc, xs, xl⟩ := x
  obtain ⟨zt, zc, zs, zl⟩ := z
  simp only at ht hs hl
  subst ht hs hl
  exact h

/-- **The stop case** (proved from `converse4_stmt` and layer 1): at a reachable `BadUB4` position
related to a lock position with facts 1 and 2, LLVM2Lean's run of `main` ends in UB. -/
theorem stop_case (hCv : converse4_stmt) {p : Equiv.Fragment.Prog} (hK : Kept p) (ws : List FnWit)
    (m : Module) (F : FTab) (genv : rmap dvalue) (o : Orc) (f : LLVM2Lean.IR.FnId)
    (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val))
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hD : InF4D (Equiv.Corr.lower p)) (hL : InF4L m)
    {Lk : VPos → Prop} (hLk : ∀ z, Lk z → LockAt (Equiv.Corr.lower p) ws m F genv o f args z) :
    stop_case_stmt (Equiv.Corr.lower p) F (Reach4 p F) Lk (DoneL m f args o) := by
  intro x z hx hz hs hb
  obtain ⟨ht, hst, hl, -⟩ := hs
  obtain ⟨-, hnr, hnir⟩ := kept_bad4 hK hx (by
    unfold Bad4
    rcases hb with h | ⟨h, -⟩ | h | ⟨h, -⟩ | h | h
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inr (.inr (.inr (.inl h))))
  obtain ⟨μ, cv, cl, ⟨hS, d, w, hH, hG, hGLog, hLib, hA⟩, evs, K, hK0, hrun⟩ := hLk z hz
  have hM : MidBlockF4 (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
      cv cl (InvX (Equiv.Corr.lower p) genv μ d z cl) (some z) := by
    rcases hA with hA | hM
    · exact Equiv.Whole.RelF4.atBlock_mid4' _ ws m F genv o hH hA.toAt
    · exact hM.toMid
  obtain ⟨msg', s', hub⟩ := hCv _ ws m F genv o hC hD hL hH hS hG hGLog hLib (mid_of_midX hM)
    (badUB4_callers ht hst hl hb) (badRange_callers ht hst hl hnr) (badIntrRange_callers ht hst hl hnir)
  refine ⟨evs, msg', s', ?_⟩
  rw [hrun]
  unfold Equiv.Whole.GlueF1.restL
  rw [hub]
  simp [Equiv.Whole.GlueF1.contL, hK0]

end Equiv.Whole.UBFreePrefixLockProofF4
