import Equiv.Whole.PrefixLockLibLeg
import Equiv.Whole.CallStep4LibX

/-!
# Layer 4, library leg: the io half

Leg **L** has an intr half and the assembly `PrefixLockLibLeg.leg_lib`; this file discharges its
premise `leg_lib_io_stmt`, the `LibCallStep.io` case: `puts`/`putchar`.

* **`lk_lib_io`** (the lock side): at an `Lk` position `z` whose head is a call of a `puts`/`putchar`
  that the module declares (`libIO? q i = true`), `RelF4.call_step4_libX` gives `StepLib1`:
  - `LibStep1`: one `VStep4` to `z'`, which at a `libIO?` head is a `LibCallStep`
    (`VStep4.lib_of_io`). `Lk` holds at `z'`: `R_F4X` from `LibStep1`, `evs` extended by the output
    event (`restL_thenL`), the same `K`, and the resume stack by `ResumeOK.mono` (a library step
    keeps the callers; `cv.s0`/`cv.dt`/`cl.s0` are unchanged by the segment update);
  - the excused head `SegAt ∧ Bad4 q F z`: layer 1 (`hK`) and `converse4_stmt` give `LUb`;
  - `CallUb4`: LLVM2Lean's segment is UB (`LUb`); `ExcusedL4`: refuted by `LibOk`.
  `LUb` is `DoneL` (`doneL_of_lub`).
* **`leg_lib_io`**: the real step `LibCallStep F x x'` at a `NoIntrHead` position is read at `x`.
  Its head is a `libIO?` call by `VStep4`'s (b2) guard `LibHeadOK q x`: `ioHead_of_guard`.
  The guard is threaded to the leg: `VStep4.kind`'s library kind and `lib_case_stmt`'s step carry
  `LibHeadOK q x`, and `leg_lib_stmt` / `leg_lib_io_stmt` take it as a hypothesis. Without it, the
  open premise `ioHeadDecl_stmt` would be needed (`LibCallStep.io`'s ghost callee `fv` is constrained
  only by a `TauTo` premise over `LibCallLaw` runners, so a bare `LibCallStep` does not pin its head).

At layer 4's leg interface (top-level texts unchanged), `VStep4.kind`, `lib_case_stmt` (with `q`),
`lib_case_of_follow`/`lib_case`, `leg_lib_stmt` and `leg_lib_io_stmt` carry `LibHeadOK`.
`walkStep4X1_stmt` is not used. `RelF4.StepLib1`'s excused alternative is read at the head
(`SegAt F cv x ∧ Bad4 q F x`, as `walkStep4X_stmt`'s), which is how `call_step4_putsX` builds it
(`VSteps4.refl`).

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockLibIoLeg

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
open Equiv.Whole.GlueF4 (Reach4 Bad4 VStep4 VSteps4 LibCallStep NoIntrHead libIntr? libIO? withLogG LibHeadOK)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF4 (MidBlockF4 StepLib1)
open Equiv.Whole.UBFreeF4 (BadIntrRange Setting)
open Equiv.Whole.UBFreePrefixLockF4 (BadUB4)
open Equiv.Whole.UBFreeF4Converse4 (converse4_stmt)
open Equiv.Whole.UBFreePrefixLockProofF4 (R_F4X LUb DoneL SimPos mid_of_midX)
open Equiv.Whole.PrefixLockInstrLeg (doneL_of_lub kept_bad4_sim)
open Equiv.Whole.PrefixLockL4 (Lk ResumeOK.mono LegCtx)
open Equiv.Whole.PrefixLockLibLeg (leg_lib_io_stmt libCallStep_callers)
open LLVM2Lean.IR (Module)
open FVM (Orc)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The head -/

/-- A `libIO?` head is a direct call of a name that the module declares. -/
theorem libIO_shape {q : mcfg dtyp} {i : VInstrT} (h : libIO? q i = true) :
    ∃ id dt f args anns obs md, i = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) ∧
      f ∈ Equiv.Corr.declNamesD q := by
  obtain ⟨⟨id, ins⟩, md⟩ := i
  unfold libIO? at h
  split at h
  · rename_i dt n args anns obs heq
    simp only at heq
    subst heq
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, d, hd, hn⟩ := h
    exact ⟨id, dt, _, args, anns, obs, md, rfl, List.mem_map.2 ⟨d, hd, hn⟩⟩
  · cases h

/-- A library step leaves from a nonempty code. -/
theorem libCallStep_head {F : FTab} {x x' : VPos} (h : LibCallStep F x x') :
    ∃ i c, x.top.code = i :: c := by
  cases h with
  | intr fr i c cs s s' log log' n hc => exact ⟨i, c, hc⟩
  | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc => exact ⟨i, c, hc⟩

/-- **The head of the io half** (`ioHeadDecl_stmt`): a library step out of `x` whose head is not an
intrinsic call, under `VStep4`'s (b2) guard `LibHeadOK q x`, is at a `libIO?` head. -/
theorem ioHead_of_guard {q : mcfg dtyp} {F : FTab} {x x' : VPos} (hni : NoIntrHead x)
    (h : LibCallStep F x x') (hH : LibHeadOK q x) :
    ∃ i c, x.top.code = i :: c ∧ libIO? q i = true := by
  obtain ⟨i, c, hc⟩ := libCallStep_head h
  exact ⟨i, c, hc, hH i c hc (hni i c hc)⟩

/-! ## The lock side -/

/-- **The io half for the concrete `Lk`**, at a `libIO?` head of the lock position. -/
theorem lk_lib_io (hCv : converse4_stmt)
    (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (f : LLVM2Lean.IR.FnId) (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val))
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m) (hLO : ∀ n, o.int n ≠ 1)
    (hLE : ∀ n, o.env n = 0)
    {z : VPos} (hz : Lk q ws m F genv o f args z) {i : VInstrT} {c : code dtyp}
    (hc : z.top.code = i :: c) (hio : libIO? q i = true) (hni : libIntr? i = none)
    (hK : Bad4 q F z →
      BadUB4 q F z ∧ ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG q z) ∧ ¬ BadIntrRange F z) :
    DoneL m f args o ∨ ∃ z', LibCallStep F z z' ∧ Lk q ws m F genv o f args z' := by
  obtain ⟨μ, cv, cl, evs, K, hR, hK0, hrun, hRes⟩ := hz
  have hR0 := hR
  obtain ⟨hS, d, w, hH, hG, hGLog, hLib, hA⟩ := hR0
  have hM : Equiv.Whole.RelF4.MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (Equiv.Whole.UBFreePrefixLockProofF4.InvX q genv μ d z cl) (some z) := by
    rcases hA with hA | hM
    · exact Equiv.Whole.RelF4.atBlock_mid4 _ ws m F genv o hH hA
    · exact hM
  obtain ⟨id, dt, fn, cargs, anns, obs, md, rfl, hf⟩ := libIO_shape hio
  have hie : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global fn) : exp dtyp) = none := by
    simpa only [libIntr?] using hni
  rcases Equiv.Whole.RelF4.call_step4_libX q ws m F genv o hC hD hL hH hS hG hGLog hLib hM id dt fn
      cargs anns obs md c hc hie hf with ⟨-, hb⟩ | hst | hx | hcu
  · -- excused head: layer 1, then `converse4_stmt`
    obtain ⟨hu, hnr, hnir⟩ := hK hb
    exact .inl (doneL_of_lub hK0 hrun
      (hCv q ws m F genv o hC hD hL hH hS hG hGLog hLib (mid_of_midX hM.toMid) hu hnr hnir))
  · obtain ⟨dt', cc, fv, args', kV, st1, st2, ld, bs, v, dI, dc, vs, tys, site, w', s1, s2, kL,
      -, -, -, -, -, hrunL, hcall, μ', z', hle, hstep, hcs, hlog, n, -, hR'⟩ := hst
    have hlib : LibCallStep F z z' := VStep4.lib_of_io hc hio hstep
    have hRes' := ResumeOK.mono hRes hle (VSteps4.single hstep) hcs hlog
    rw [← hcs] at hRes'
    refine .inr ⟨z', hlib, μ', { cv with seg := kV (.inr v), st := st2 },
      { cl with run := fun X => kL X (.ret w') s2, fuel := n },
      evs ++ [LLVM2Lean.IR.Event.out 1 (Equiv.V.bytes bs)], K, hR', hK0, ?_, hRes'⟩
    rw [hrun, Equiv.Whole.GlueF4.restL_thenL m o hrunL hcall n, FVM.T.prepend_bind,
      FVM.T.prepend_prepend]
  · exact absurd hx (Equiv.Whole.GlueF4.libOk_not_excusedL4 (m := m) (file := "")
      ⟨hLO, hLE⟩ cl)
  · obtain ⟨-, msg', s', -, hl⟩ := hcu
    exact .inl (doneL_of_lub hK0 hrun ⟨msg', s', hl⟩)

/-! ## The leg's io half -/

/-- **The io half of leg L** (`PrefixLockLibLeg.leg_lib_io_stmt`), from `converse4_stmt`; the head
by `ioHead_of_guard`. The head is read at `x` and moved to the lock position by `SimPos`. -/
theorem leg_lib_io (hCv : converse4_stmt) : leg_lib_io_stmt := by
  intro p m file ws o f args hctx F genv x x' z hx hz hs hni h hH
  obtain ⟨i, c, hc, hio⟩ := ioHead_of_guard hni h hH
  obtain ⟨hS, hKp, hcw, -, hO⟩ := hctx
  have hD : InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hS.1
  have hLm : InF4L m := Equiv.Corr.inF4L_of_corrP hD hS.1 hS.2.1 hS.2.2.1
  have hn := hni i c hc
  rw [hs.1] at hc
  exact lk_lib_io hCv _ ws m F genv o f args hcw hD hLm hO.1 hO.2 hz hc hio hn
    (kept_bad4_sim hKp hx hs)

end Equiv.Whole.PrefixLockLibIoLeg
