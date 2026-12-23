import Equiv.Whole.PrefixLockInstrF4
import Equiv.Whole.GlueExamples
import Equiv.Whole.PrefixLockL4

/-!
# Layer 4, instruction leg

Layer 3's instruction case (`PrefixLockInstrF4.instr_case`) asks the
lock state to follow the lock's own instruction step unless LLVM2Lean's run is already UB. This file
proves that for the lock's facts 1 and 2 (`R_F4X`, `LockAt`), segment by segment, from one premise:

* **`walkStep4X1_stmt`** (premise; refines `walkStep4X_stmt`): `walkStep4X_stmt` with its
  `VSteps4 q F x x'` replaced by **one** `VStep4 q F x x'`. `walkStep4X_of_1` gives the old form
  (`VSteps4.single`), so `blk_walk4X` is unaffected. Both underlying walks already take exactly one
  step (`RelF4Walk.walk_ok4`'s `hVS4` and `WalkLibF4`'s ok step are `VSteps4.single`). One step is
  needed here: a `VSteps4` path to a position with code `c` does not determine *which* position,
  since a jump can re-enter a block with the same code, while the leg must give `R_F4X` at the
  `InstrStep` successor itself.
* **`walkStep4X1Os_stmt`** (premise): the same step on
  `MidBlockF4Os` (the block state's OS unstarted), the form `R_F4X`'s last conjunct carries. The legs
  below take this form.

**The step is unique** (`instrStep_vstep4_eq`): at an `InstrStep` head, every `VStep4` is that
step. A `VStep` is then a `VStep.instr`, so `InstrStep.det` applies. A `LibCallStep.intr` contradicts
`NoLibHead`. A `LibCallStep.io` would reach an `IO_stdout` visit, but the instruction `RunsTo` a
`Ret` from the same tree (`TauTo_ret_vis`).

**The leg** (`instr_leg_R`): `R_F4X` at `z` and `InstrStep q F z z'` give either `LUb cl` or
`R_F4X` at `z'` (same segments `cv`/`cl`, a larger `μ'`), given layer 1 at `z`'s head (a `Bad4` head
is `BadUB4` outside `BadRange`/`BadIntrRange`) and `converse4_stmt`. `lockAt_instr` lifts this to
`LockAt` (same `evs`/`K`; `LUb cl` gives `DoneL`, as in `stop_case`), and `instr_case_lockAt` is
`instr_case_stmt` for `Lk := LockAt …` on `Reach4` positions under `Kept` (layer 1 by `kept_bad4`,
transported along `SimPos`). The callers do not change (`InstrStep.inv`), which the resume stack
(fact 4, `ResumeOK`) needs. **The concrete `Lk`** (`PrefixLockL4.Lk`): `lk_instr` keeps
`evs`/`K` and carries the resume stack by `ResumeOK.mono` along the one `VStep4` (callers kept, log
extended), and `leg_instr` proves `PrefixLockL4.leg_instr_stmt`.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockInstrLeg

open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 (FTab VPos VInstrT SegAt RunsTo)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable withLogG Reach4 Bad4 VStep4 VSteps4 LibCallStep NoLibHead)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (MidBlockF4)
open Equiv.Whole.UBFreeF4 (Kept BadIntrRange)
open Equiv.Whole.UBFreePrefixLockF4 (BadUB4)
open Equiv.Whole.UBFreeF4Converse4 (converse4_stmt AllocSzOk allocSzOk_lower)
open Equiv.Whole.UBFreePrefixLockProofF4
open Equiv.Whole.PrefixLockInstrF4 (InstrStep.inv InstrStep.det InstrStep.transport instr_case_of_follow)
open Equiv.Whole.GlueExamples (TauTo_ret_vis)
open LLVM2Lean.IR (Module Mem St)
open FVM (Orc)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The premise: one walk step is one `VStep4` -/

/-- **One code step with the widened invariant, as a single machine step** (premise; statement).
`walkStep4X_stmt` with its first alternative's `VSteps4 q F x x'` replaced by `VStep4 q F x x'`;
nothing else changes (including the program premise `AllocSzOk q`). -/
def walkStep4X1_stmt : Prop :=
  ∀ (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc),
    CorrWith ws q m → InF4D q → InF4L m →
    ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 q ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ q genv cl.s0 → Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem →
    LibTable q F genv → AllocSzOk q →
    MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x) →
    ∀ (i : VInstrT) (c : code dtyp), x.top.code = i :: c →
    Equiv.Whole.RelF4.isUCall i = false → (∀ n, o.int n ≠ 1) →
    (∃ μ' x', μ.Le μ' ∧ VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ' d x' cl) (some x')) ∨
    LUb cl ∨ Bad4 q F x

/-- **`walkStep4X1_stmt` on `MidBlockF4Os`** (premise): the same single-step walk, with the block
relation's OS state unstarted (`s.os.started = false`, condition C1) at the start and in the ok
alternative. `R_F4X`'s last conjunct carries this form. -/
def walkStep4X1Os_stmt : Prop :=
  ∀ (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc),
    CorrWith ws q m → InF4D q → InF4L m →
    ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 q ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ q genv cl.s0 → Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem →
    LibTable q F genv → AllocSzOk q →
    Equiv.Whole.RelF4.MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x) →
    ∀ (i : VInstrT) (c : code dtyp), x.top.code = i :: c →
    Equiv.Whole.RelF4.isUCall i = false → (∀ n, o.int n ≠ 1) →
    (∃ μ' x', μ.Le μ' ∧ VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      Equiv.Whole.RelF4.MidBlockF4Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ' d x' cl) (some x')) ∨
    LUb cl ∨ Bad4 q F x

/-- The single-step form gives `walkStep4X_stmt` (so `blk_walk4X` and its consumers are unaffected). -/
theorem walkStep4X_of_1 (h : walkStep4X1_stmt) : walkStep4X_stmt := by
  intro q ws m F genv o hC hD hL μ x w d cv cl hH hS hG hGLog hLib hAS hM i c hcode hnc hLO
  rcases h q ws m F genv o hC hD hL hH hS hG hGLog hLib hAS hM i c hcode hnc hLO with
    ⟨μ', x', hle, hst, hcs, hlog, hc, hS', hM'⟩ | hub | hb
  · exact .inl ⟨μ', x', hle, VSteps4.single hst, hcs, hlog, hc, hS', hM'⟩
  · exact .inr (.inl hub)
  · exact .inr (.inr hb)

/-! ## The instruction step is the only `VStep4` from its position -/

/-- A non-call instruction is not a user call. -/
theorem isUCall_of_isCall {i : VInstrT} (h : Equiv.Whole.RunHypF3.isCall i = false) :
    Equiv.Whole.RelF4.isUCall i = false := by
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins <;> simp_all [Equiv.Whole.RunHypF3.isCall, Equiv.Whole.RelF4.isUCall]

/-- The output step of `LibCallStep.io` at the real runner reaches `IO_stdout` (as
`PrefixLockLibF4`'s private `io_reach`, first half). -/
theorem io_reach_vis {F : FTab} {i : VInstrT} {va} {s s1 : FusedS} {dt : dtyp} {cc : cconv}
    {fv : dvalue} {args : List (dtyp × dvalue)} {kV : exc ⊕ dvalue → CFGtop Unit}
    {bs : List Vellvm.Semantics.VellvmIntegers.int8} {s' : FusedS}
    (h : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → LibCallLaw r →
        ∀ k : Unit → CFGtop T,
        TauTo (r.run (ITree.bind (denote_instr i va) k) s)
          (r.run (Vis (.inl1 (Call dt cc fv args)) (fun y => ITree.bind (kV y) k)) s1) ∧
        ∃ k' : Unit → MCFGbot O,
          TauTo (r.run (Vis (.inl1 (Call dt cc fv args)) (fun y => ITree.bind (kV y) k)) s1)
            (Vis (.inl1 (IO_stdout bs)) k') ∧
          TauTo (k' ()) (r.run (k ()) s')) :
    ∃ k' : Unit → MCFGbot (FusedS × Unit),
      TauTo (VRun (mcfg_ctx F) (ITree.bind (denote_instr i va) Ret) s) (Vis (.inl1 (IO_stdout bs)) k') := by
  obtain ⟨h1, k', h2, -⟩ := h (VRunner (mcfg_ctx F) Unit) rfl
    (libCallLaw_VRunner _ _) Ret
  exact ⟨k', h1.trans h2⟩

/-- **At an instruction-step head, every `VStep4` is that step.** -/
theorem instrStep_vstep4_eq {q : mcfg dtyp} {F : FTab} {z z' y : VPos} (h : InstrStep q F z z')
    (hy : VStep4 q F z y) : y = z' := by
  obtain ⟨-, hNL, i, c, hc, hic⟩ := id h
  rcases hy.1 with ⟨hv, -⟩ | ⟨hl, -⟩
  · exact InstrStep.det ⟨hv, hNL, i, c, hc, hic⟩ h
  · obtain ⟨i0, c0, hc0, -, hr, -, -, -⟩ := InstrStep.inv h
    cases hl with
    | intr fr i2 c2 cs s s' log log' n hc2 hi2 _ _ =>
      exact absurd ((hNL i2 c2 hc2).1.symm.trans hi2) (by simp)
    | io fr i2 c2 cs s s1 s' log dt cc fv args kV ld bs hc2 hrun _ _ _ =>
      simp only at hc0
      rw [hc2] at hc0; cases hc0
      obtain ⟨k', hk'⟩ := io_reach_vis hrun
      have hR := hr (VRunner (mcfg_ctx F) Unit) rfl Ret
      dsimp only [VRunner] at hR
      rw [VRun_ret] at hR
      exact (TauTo_ret_vis hR hk').elim

/-! ## The leg -/

/-- **The instruction leg, segment level**: at an `R_F4X` lock position whose instruction step goes
to `z'`, either LLVM2Lean's segment is UB (`LUb cl`) or `R_F4X` holds at `z'`, with the same
segments and a larger `μ'`. `hK` is layer 1 at `z`'s head. -/
theorem instr_leg_R (hW : walkStep4X1Os_stmt) (hCv : converse4_stmt)
    (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m) (hAS : AllocSzOk q) (hLO : ∀ n, o.int n ≠ 1)
    {μ : MemMap} {z z' : VPos} {cv : SegV} {cl : SegL}
    (hR : R_F4X q ws m F genv o μ z cv cl) (h : InstrStep q F z z')
    (hK : Bad4 q F z →
      BadUB4 q F z ∧ ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG q z) ∧ ¬ BadIntrRange F z) :
    LUb cl ∨ ∃ μ', μ.Le μ' ∧ R_F4X q ws m F genv o μ' z' cv cl ∧ VStep4 q F z z' ∧
      Equiv.Whole.RunHypF3.LogExt z.log z'.log := by
  obtain ⟨hS, d, w, hH, hG, hGLog, hLib, hA⟩ := hR
  have hM : Equiv.Whole.RelF4.MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvX q genv μ d z cl) (some z) := by
    rcases hA with hA | hM
    · exact Equiv.Whole.RelF4.atBlock_mid4 _ ws m F genv o hH hA
    · exact hM
  obtain ⟨-, -, i, c, hc, hic⟩ := id h
  rcases hW q ws m F genv o hC hD hL hH hS hG hGLog hLib hAS hM i c hc (isUCall_of_isCall hic) hLO with
    ⟨μ', x', hle, hst, -, hlog, -, hS', hM'⟩ | hub | hb
  · cases instrStep_vstep4_eq h hst
    exact .inr ⟨μ', hle, ⟨hS', d, w, hH, Equiv.Whole.RelF4.globalsInv_mono hle hG,
      Equiv.Whole.GlueF4.globalsLogInv_mono hle hGLog, hLib, .inr hM'⟩, hst, hlog⟩
  · exact .inl hub
  · obtain ⟨hu, hnr, hnir⟩ := hK hb
    exact .inl (hCv q ws m F genv o hC hD hL hH hS hG hGLog hLib (mid_of_midX hM.toMid) hu hnr hnir)

/-- `LUb` of the lock's segment ends LLVM2Lean's run of `main` in UB (`stop_case`'s last step). -/
theorem doneL_of_lub {m : Module} {f : LLVM2Lean.IR.FnId} {args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val)}
    {o : Orc} {cl : SegL} {evs : List LLVM2Lean.IR.Event}
    {K : Except LLVM2Lean.IR.Outcome LLVM2Lean.IR.Ret × St →
      FVM.T LLVM2Lean.IR.Event (Except LLVM2Lean.IR.Outcome LLVM2Lean.IR.Ret × St)}
    (hK0 : ∀ e s, K (.error e, s) = .ret [] (.error e, s))
    (hrun : Equiv.Whole.runL m f args o = FVM.T.prepend evs (Equiv.Whole.GlueF1.restL m o cl >>= K))
    (hub : LUb cl) : DoneL m f args o := by
  obtain ⟨msg', s', hub⟩ := hub
  refine ⟨evs, msg', s', ?_⟩
  rw [hrun]
  unfold Equiv.Whole.GlueF1.restL
  rw [hub]
  simp [Equiv.Whole.GlueF1.contL, hK0]

/-- **The instruction leg for `LockAt`** (facts 1 and 2): the lock state follows the lock's
instruction step unless LLVM2Lean's run of `main` is UB. `evs` and `K` are kept. -/
theorem lockAt_instr (hW : walkStep4X1Os_stmt) (hCv : converse4_stmt)
    (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (f : LLVM2Lean.IR.FnId) (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val))
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m) (hAS : AllocSzOk q) (hLO : ∀ n, o.int n ≠ 1)
    {z z' : VPos} (hz : LockAt q ws m F genv o f args z) (h : InstrStep q F z z')
    (hK : Bad4 q F z →
      BadUB4 q F z ∧ ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG q z) ∧ ¬ BadIntrRange F z) :
    DoneL m f args o ∨ LockAt q ws m F genv o f args z' := by
  obtain ⟨μ, cv, cl, hR, evs, K, hK0, hrun⟩ := hz
  rcases instr_leg_R hW hCv q ws m F genv o hC hD hL hAS hLO hR h hK with hub | ⟨μ', -, hR', -, -⟩
  · exact .inl (doneL_of_lub hK0 hrun hub)
  · exact .inr ⟨μ', cv, cl, hR', evs, K, hK0, hrun⟩

/-- `Bad4` reads only the frame, state and log, not the callers. -/
theorem bad4_callers {q : mcfg dtyp} {F : FTab} {x z : VPos} (ht : x.top = z.top) (hs : x.st = z.st)
    (hl : x.log = z.log) (h : Bad4 q F z) : Bad4 q F x := by
  obtain ⟨xt, xc, xs, xl⟩ := x
  obtain ⟨zt, zc, zs, zl⟩ := z
  simp only at ht hs hl
  subst ht hs hl
  exact h

/-- **Layer 1 at a lock position** related to a `Reach4` one: a `Bad4` head is `BadUB4` outside
`BadRange`/`BadIntrRange` (`kept_bad4` on the real position, transported along `SimPos`). -/
theorem kept_bad4_sim {p : Equiv.Fragment.Prog} (hKp : Kept p) {F : FTab} {x z : VPos}
    (hx : Reach4 p F x) (hs : SimPos F x z) (hb : Bad4 (Equiv.Corr.lower p) F z) :
    BadUB4 (Equiv.Corr.lower p) F z ∧
      ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG (Equiv.Corr.lower p) z) ∧ ¬ BadIntrRange F z := by
  obtain ⟨ht, hst, hl, -⟩ := hs
  obtain ⟨hu, hnr, hnir⟩ := kept_bad4 hKp hx (bad4_callers ht hst hl hb)
  exact ⟨badUB4_callers ht hst hl hu, badRange_callers ht hst hl hnr, badIntrRange_callers ht hst hl hnir⟩

/-- **The instruction case for `Lk := LockAt …`** (`instr_case_stmt` on `Reach4` positions under
`Kept`), from `walkStep4X1Os_stmt` and `converse4_stmt`. -/
theorem instr_case_lockAt (hW : walkStep4X1Os_stmt) (hCv : converse4_stmt) {p : Equiv.Fragment.Prog}
    (hKp : Kept p) (ws : List FnWit) (m : Module) (F : FTab) (genv : rmap dvalue) (o : Orc)
    (f : LLVM2Lean.IR.FnId) (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val))
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hD : InF4D (Equiv.Corr.lower p)) (hL : InF4L m)
    (hAS : AllocSzOk (Equiv.Corr.lower p)) (hLO : ∀ n, o.int n ≠ 1) :
    instr_case_stmt (Equiv.Corr.lower p) F (Reach4 p F)
      (LockAt (Equiv.Corr.lower p) ws m F genv o f args) (DoneL m f args o) := by
  refine instr_case_of_follow (fun x x' z hx hz hs h => ?_)
  have ht := InstrStep.transport h hs.1 hs.2.1 hs.2.2.1
  rcases lockAt_instr hW hCv _ ws m F genv o f args hC hD hL hAS hLO hz ht
      (kept_bad4_sim hKp hx hs) with hd | hz'
  · exact .inl hd
  · exact .inr ⟨_, ht, hz'⟩

/-- **The callers are kept** by the lock's instruction step, so any fact about the lock's callers
stack (fact 4, `ResumeOK`) carries over unchanged. -/
theorem instrStep_callers {q : mcfg dtyp} {F : FTab} {z z' : VPos} (h : InstrStep q F z z') :
    z'.callers = z.callers := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := InstrStep.inv h
  exact h

/-! ## The concrete `Lk` (`PrefixLockL4.Lk`) -/

open Equiv.Whole.PrefixLockL4 (Lk ResumeOK ResumeOK.mono LegCtx leg_instr_stmt)

/-- **The instruction leg for the concrete `Lk`**: facts 1 and 2 by `instr_leg_R` (same `evs`/`K`),
the resume stack by `ResumeOK.mono` along the one `VStep4` (callers kept, log extended). -/
theorem lk_instr (hW : walkStep4X1Os_stmt) (hCv : converse4_stmt)
    (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (f : LLVM2Lean.IR.FnId) (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val))
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m) (hAS : AllocSzOk q) (hLO : ∀ n, o.int n ≠ 1)
    {z z' : VPos} (hz : Lk q ws m F genv o f args z) (h : InstrStep q F z z')
    (hK : Bad4 q F z →
      BadUB4 q F z ∧ ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG q z) ∧ ¬ BadIntrRange F z) :
    DoneL m f args o ∨ Lk q ws m F genv o f args z' := by
  obtain ⟨μ, cv, cl, evs, K, hR, hK0, hrun, hRes⟩ := hz
  rcases instr_leg_R hW hCv q ws m F genv o hC hD hL hAS hLO hR h hK with hub | ⟨μ', hle, hR', hst, hlog⟩
  · exact .inl (doneL_of_lub hK0 hrun hub)
  · have hc := instrStep_callers h
    have hRes' := ResumeOK.mono hRes hle (VSteps4.single hst) hc hlog
    rw [← hc] at hRes'
    exact .inr ⟨μ', cv, cl, evs, K, hR', hK0, hrun, hRes'⟩

/-- **Leg I** (`PrefixLockL4.leg_instr_stmt`), from `walkStep4X1Os_stmt` and `converse4_stmt`. -/
theorem leg_instr (hW : walkStep4X1Os_stmt) (hCv : converse4_stmt) : leg_instr_stmt := by
  intro p m file ws o f args hctx F genv x x' z hx hz hs h
  obtain ⟨hS, hKp, hcw, -, hO⟩ := hctx
  have hD : InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hS.1
  have hLm : InF4L m := Equiv.Corr.inF4L_of_corrP hD hS.1 hS.2.1 hS.2.2.1
  have ht := InstrStep.transport h hs.1 hs.2.1 hs.2.2.1
  rcases lk_instr hW hCv _ ws m F genv o f args hcw hD hLm (allocSzOk_lower hS.1 hKp.2.2.2.2.2.1) hO.1 hz ht (kept_bad4_sim hKp hx hs) with
    hd | hz'
  · exact .inl hd
  · exact .inr ⟨_, ht, hz'⟩

end Equiv.Whole.PrefixLockInstrLeg
