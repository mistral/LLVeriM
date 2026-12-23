import Equiv.Whole.PrefixLockInstrLeg

/-!
# Layer 4, library leg

Leg **L** (`PrefixLockL4.leg_lib_stmt`) is split by the kind of library call at the
head:

* **intr** (`LibCallStep.intr`: `malloc`, `free`, `llvm.mem*`; `libIntr? i = some n`), proved
  here (`lk_lib_intr`). The call is not a user call (`isUCall_of_libIntr`), so the single-step walk
  `walkStep4X1Os_stmt` (the instruction leg's premise, `PrefixLockInstrLeg`) applies at the lock
  position: it gives one `VStep4`, which at an intrinsic head is a `LibCallStep`
  (`VStep4.lib_of_intr`); or `LUb`; or a `Bad4` head, which layer 1 (`kept_bad4_sim`) and
  `converse4_stmt` turn into `LUb`. `LUb` is `DoneL` (`doneL_of_lub`). In the ok case the lock keeps
  its segments, `evs` and `K` (as in `lk_instr`), and the resume stack by `ResumeOK.mono` along the
  one step (a library step keeps the callers, `libCallStep_callers`; the walk extends the log).
* **io** (`LibCallStep.io`: `puts`, `putchar`; no intrinsic at the head), the premise
  `leg_lib_io_stmt` (from `RelF4.call_step4_libX`). It is `leg_lib_stmt` with
  `NoIntrHead x` added.

`leg_lib` assembles the two: **`leg_lib_stmt` from `walkStep4X1Os_stmt`, `converse4_stmt` and
`leg_lib_io_stmt`.** No statement and no `Lk` fact is changed.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockLibLeg

open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 (FTab VPos VInstrT SegAt)
open Equiv.Whole.GlueF4 (Reach4 Bad4 VStep4 VSteps4 LibCallStep NoIntrHead libIntr? withLogG)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF4 (MidBlockF4)
open Equiv.Whole.UBFreeF4 (BadIntrRange)
open Equiv.Whole.UBFreePrefixLockF4 (BadUB4)
open Equiv.Whole.UBFreeF4Converse4 (converse4_stmt AllocSzOk allocSzOk_lower)
open Equiv.Whole.UBFreePrefixLockProofF4 (R_F4X LUb DoneL SimPos mid_of_midX)
open Equiv.Whole.PrefixLockInstrLeg (walkStep4X1Os_stmt doneL_of_lub kept_bad4_sim)
open Equiv.Whole.PrefixLockL4 (Lk ResumeOK.mono LegCtx leg_lib_stmt)
open LLVM2Lean.IR (Module)
open FVM (Orc)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The io half (premise) -/

/-- **The io half of leg L** (premise): `leg_lib_stmt` at a head that is not an
intrinsic call (`NoIntrHead x`), i.e. the `LibCallStep.io` case (`puts`/`putchar`). -/
def leg_lib_io_stmt : Prop :=
  ∀ p m file ws o f args, LegCtx p m file ws o f args → ∀ (F : FTab) (genv : rmap dvalue),
  ∀ x x' z, Reach4 p F x → Lk (Equiv.Corr.lower p) ws m F genv o f args z → SimPos F x z →
    NoIntrHead x → LibCallStep F x x' → Equiv.Whole.GlueF4.LibHeadOK (Equiv.Corr.lower p) x →
    DoneL m f args o ∨ ∃ z', LibCallStep F z z' ∧ Lk (Equiv.Corr.lower p) ws m F genv o f args z'

/-! ## The intr half -/

/-- A library step keeps the callers. -/
theorem libCallStep_callers {F : FTab} {x y : VPos} (h : LibCallStep F x y) :
    y.callers = x.callers := by
  cases h <;> rfl

/-- An intrinsic call is not a user call. -/
theorem isUCall_of_libIntr {i : VInstrT} {n : string} (h : libIntr? i = some n) :
    Equiv.Whole.RelF4.isUCall i = false := by
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins with
  | INSTR_Call fn _ _ _ =>
    obtain ⟨t, e⟩ := fn
    simp only [libIntr?] at h
    simp [Equiv.Whole.RelF4.isUCall, h]
  | _ => simp [libIntr?] at h

/-- **The intr half, segment level**: at an `R_F4X` lock position whose head is an intrinsic call,
either LLVM2Lean's segment is UB (`LUb cl`) or the lock takes one library step to `z'` with
`R_F4X` there (same segments, a larger `μ'`), keeping the callers and extending the log. -/
theorem lib_intr_R (hW : walkStep4X1Os_stmt) (hCv : converse4_stmt)
    (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m) (hAS : AllocSzOk q) (hLO : ∀ n, o.int n ≠ 1)
    {μ : MemMap} {z : VPos} {cv : SegV} {cl : SegL}
    (hR : R_F4X q ws m F genv o μ z cv cl) {i : VInstrT} {c : code dtyp} {n : string}
    (hc : z.top.code = i :: c) (hn : libIntr? i = some n)
    (hK : Bad4 q F z →
      BadUB4 q F z ∧ ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG q z) ∧ ¬ BadIntrRange F z) :
    LUb cl ∨ ∃ μ' z', μ.Le μ' ∧ LibCallStep F z z' ∧ VStep4 q F z z' ∧
      Equiv.Whole.RunHypF3.LogExt z.log z'.log ∧ R_F4X q ws m F genv o μ' z' cv cl := by
  obtain ⟨hS, d, w, hH, hG, hGLog, hLib, hA⟩ := hR
  have hM : Equiv.Whole.RelF4.MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (Equiv.Whole.UBFreePrefixLockProofF4.InvX q genv μ d z cl) (some z) := by
    rcases hA with hA | hM
    · exact Equiv.Whole.RelF4.atBlock_mid4 _ ws m F genv o hH hA
    · exact hM
  rcases hW q ws m F genv o hC hD hL hH hS hG hGLog hLib hAS hM i c hc (isUCall_of_libIntr hn) hLO with
    ⟨μ', z', hle, hst, -, hlog, -, hS', hM'⟩ | hub | hb
  · exact .inr ⟨μ', z', hle, VStep4.lib_of_intr hc hn hst, hst, hlog, hS', d, w, hH,
      Equiv.Whole.RelF4.globalsInv_mono hle hG, Equiv.Whole.GlueF4.globalsLogInv_mono hle hGLog,
      hLib, .inr hM'⟩
  · exact .inl hub
  · obtain ⟨hu, hnr, hnir⟩ := hK hb
    exact .inl (hCv q ws m F genv o hC hD hL hH hS hG hGLog hLib (mid_of_midX hM.toMid) hu hnr hnir)

/-- **The intr half for the concrete `Lk`**: facts 1 and 2 by `lib_intr_R` (same `evs`/`K`), the
resume stack by `ResumeOK.mono` along the one `VStep4` (callers kept, log extended). -/
theorem lk_lib_intr (hW : walkStep4X1Os_stmt) (hCv : converse4_stmt)
    (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (f : LLVM2Lean.IR.FnId) (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val))
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m) (hAS : AllocSzOk q) (hLO : ∀ n, o.int n ≠ 1)
    {z : VPos} (hz : Lk q ws m F genv o f args z) {i : VInstrT} {c : code dtyp} {n : string}
    (hc : z.top.code = i :: c) (hn : libIntr? i = some n)
    (hK : Bad4 q F z →
      BadUB4 q F z ∧ ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG q z) ∧ ¬ BadIntrRange F z) :
    DoneL m f args o ∨ ∃ z', LibCallStep F z z' ∧ Lk q ws m F genv o f args z' := by
  obtain ⟨μ, cv, cl, evs, K, hR, hK0, hrun, hRes⟩ := hz
  rcases lib_intr_R hW hCv q ws m F genv o hC hD hL hAS hLO hR hc hn hK with
    hub | ⟨μ', z', hle, hlib, hst, hlog, hR'⟩
  · exact .inl (doneL_of_lub hK0 hrun hub)
  · have hcs := libCallStep_callers hlib
    have hRes' := ResumeOK.mono hRes hle (VSteps4.single hst) hcs hlog
    rw [← hcs] at hRes'
    exact .inr ⟨z', hlib, μ', cv, cl, evs, K, hR', hK0, hrun, hRes'⟩

/-! ## The leg -/

/-- **Leg L** (`PrefixLockL4.leg_lib_stmt`), from `walkStep4X1Os_stmt`, `converse4_stmt` and the io
half `leg_lib_io_stmt`. The real step's kind is read at `x`; `SimPos` gives the lock position the
same head. -/
theorem leg_lib (hW : walkStep4X1Os_stmt) (hCv : converse4_stmt) (hIO : leg_lib_io_stmt) :
    leg_lib_stmt := by
  intro p m file ws o f args hctx F genv x x' z hx hz hs h hH
  by_cases hni : NoIntrHead x
  · exact hIO p m file ws o f args hctx F genv x x' z hx hz hs hni h hH
  obtain ⟨hS, hKp, hcw, -, hO⟩ := hctx
  have hD : InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hS.1
  have hLm : InF4L m := Equiv.Corr.inF4L_of_corrP hD hS.1 hS.2.1 hS.2.2.1
  have hex : ∃ i c, x.top.code = i :: c ∧ ∃ n, libIntr? i = some n := by
    refine Classical.byContradiction fun hne => hni fun i c hc => ?_
    cases hl : libIntr? i with
    | none => rfl
    | some n => exact (hne ⟨i, c, hc, n, hl⟩).elim
  obtain ⟨i, c, hc, n, hn⟩ := hex
  rw [hs.1] at hc
  exact lk_lib_intr hW hCv _ ws m F genv o f args hcw hD hLm (allocSzOk_lower hS.1 hKp.2.2.2.2.2.1) hO.1 hz hc hn
    (kept_bad4_sim hKp hx hs)

end Equiv.Whole.PrefixLockLibLeg
