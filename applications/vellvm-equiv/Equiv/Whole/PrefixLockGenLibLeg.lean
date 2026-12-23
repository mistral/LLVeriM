import Equiv.Whole.PrefixLockGenLibX
import Equiv.Whole.PrefixLockGenInstrLeg
import Equiv.Whole.PrefixLockLibIoLeg

/-!
# The library leg at `LkJ J`

`PrefixLockLibLeg.leg_lib` and `PrefixLockLibIoLeg.leg_lib_io` over an abstract position invariant
`J`: `leg_lib_gen` proves `PrefixLockGen.leg_lib_gen_stmt Kp J` from an `ExactThread` for `J`, the
lock's context (`CtxLock Kp Ctx`), layer 1 under `Kp` (`KeptBad4 Kp`), and the walk and converse at
`J` (`WalkJOs_stmt Kp J Ctx`, the walk at `MidBlockF4Os`,
`ConvJ_stmt Kp J`).

* **The io half** (`lk_lib_io_gen`, as `lk_lib_io`): the library X-core at `J`
  (`PrefixLockGenLibX.call_step4_libXJ`) gives `StepLib1` at `R_F4XJ J`. Its carry premise (`J` from
  the head to the successor of a `VStep4` that keeps the callers and the log) is discharged by
  `ExactThread.step` at the lock's position `z` (`Ctx z` from `hCL`): the head is a call, and no
  frame is pushed. The excused head goes through `KeptBad4 Kp` and `ConvJ_stmt` (whose `MidBlockF4`
  is at `InvXJ J` already), the other cases as in `lk_lib_io`.
* **The intr half** (`lk_lib_intr_gen`, as `lk_lib_intr`): one walk step at `J` (`WalkJOs_stmt`, at the
  `Ctx` position `z`), which is a `LibCallStep` (`VStep4.lib_of_intr`). `J` is carried by the walk.
* **The leg** reads the real step's head at `x` (`NoIntrHead x` or an intrinsic call), as `leg_lib`
  and `leg_lib_io` do; `SimPos` gives the lock position the same head.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockGenLibLeg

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
open Equiv.Whole.RelF4 (MidBlockF4 MidBlockF4Os StepLib1)
open Equiv.Whole.UBFreeF4 (BadIntrRange Setting)
open Equiv.Whole.UBFreePrefixLockF4 (BadUB4)
open Equiv.Whole.UBFreePrefixLockProofF4 (LUb DoneL SimPos)
open Equiv.Whole.PrefixLockInstrLeg (doneL_of_lub)
open Equiv.Whole.PrefixLockLibLeg (libCallStep_callers isUCall_of_libIntr)
open Equiv.Whole.PrefixLockLibIoLeg (libIO_shape ioHead_of_guard)
open Equiv.Whole.PrefixLockExactThread (ExactThread)
open Equiv.Whole.PrefixLockGen (PosInv InvXJ R_F4XJ LkJ KeptBad4 CtxLock WalkJOs_stmt ConvJ_stmt
  leg_lib_gen_stmt)
open Equiv.Whole.PrefixLockGenJumpLeg (ResumeOKJ.mono)
open Equiv.Whole.PrefixLockGenInstrLeg (keptBad4_sim)
open LLVM2Lean.IR (Module)
open FVM (Orc)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The io half -/

/-- **The io half at `LkJ J`** (`lk_lib_io` at `J`), at a `libIO?` head of the lock position `z`. -/
theorem lk_lib_io_gen {Kp : Equiv.Fragment.Prog → Prop} {J : PosInv}
    {Ctx : mcfg dtyp → FTab → VPos → Prop}
    (hT : ∀ p F, ExactThread p F (Ctx (Equiv.Corr.lower p) F) (J (Equiv.Corr.lower p)))
    (hCv : ConvJ_stmt Kp J)
    (p : Equiv.Fragment.Prog) (m : Module) (file : String) (ws : List FnWit)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (f : LLVM2Lean.IR.FnId) (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val))
    (hSt : Setting p m file) (hKp : Kp p)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hLO : ∀ n, o.int n ≠ 1) (hLE : ∀ n, o.env n = 0)
    {z : VPos} (hCz : Ctx (Equiv.Corr.lower p) F z)
    (hz : LkJ J (Equiv.Corr.lower p) ws m F genv o f args z) {i : VInstrT} {c : code dtyp}
    (hc : z.top.code = i :: c) (hio : libIO? (Equiv.Corr.lower p) i = true)
    (hni : libIntr? i = none)
    (hK : Bad4 (Equiv.Corr.lower p) F z →
      BadUB4 (Equiv.Corr.lower p) F z ∧
        ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG (Equiv.Corr.lower p) z) ∧ ¬ BadIntrRange F z) :
    DoneL m f args o ∨ ∃ z', LibCallStep F z z' ∧ LkJ J (Equiv.Corr.lower p) ws m F genv o f args z' := by
  have hD : InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hSt.1
  have hL : InF4L m := Equiv.Corr.inF4L_of_corrP hD hSt.1 hSt.2.1 hSt.2.2.1
  obtain ⟨μ, cv, cl, evs, K, hR, hK0, hrun, hRes⟩ := hz
  have hR0 := hR
  obtain ⟨hS, d, w, hH, hG, hGLog, hLib, hA⟩ := hR0
  have hM : MidBlockF4Os (Equiv.Corr.lower p) μ F m o genv w d
      (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (InvXJ J (Equiv.Corr.lower p) genv μ d z cl) (some z) := by
    rcases hA with hA | hM
    · exact Equiv.Whole.RelF4.atBlock_mid4 _ ws m F genv o hH hA
    · exact hM
  obtain ⟨id, dt, fn, cargs, anns, obs, md, rfl, hf⟩ := libIO_shape hio
  have hie : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global fn) : exp dtyp) = none := by
    simpa only [libIntr?] using hni
  have hcarry : ∀ x', VStep4 (Equiv.Corr.lower p) F z x' → x'.callers = z.callers → x'.log = z.log →
      ∀ (ρ : LLVM2Lean.IR.Env) (mem : LLVM2Lean.IR.Mem), Equiv.Whole.RelF4.LocalsLiveF4 μ z ρ mem →
        Equiv.Ops.ProvBound μ z.st.1 →
        J (Equiv.Corr.lower p) μ z mem → J (Equiv.Corr.lower p) μ x' mem :=
    fun x' hst hcs hl _ _ hLL hPB h => (hT p F).step hCz hst
      (fun i' c' hc' => by rw [hc] at hc'; cases hc'; rfl)
      (fun hlen => by rw [hcs] at hlen; omega) hl hLL hPB h
  rcases Equiv.Whole.PrefixLockGenLibX.call_step4_libXJ _ ws m F genv o J hC hD hL hH hS hG hGLog
      hLib hM hcarry id dt fn cargs anns obs md c hc hie hf with ⟨-, hb⟩ | hst | hx | hcu
  · -- excused head: layer 1, then the converse at `J`
    obtain ⟨hu, hnr, hnir⟩ := hK hb
    exact .inl (doneL_of_lub hK0 hrun
      (hCv p m file ws F genv o hSt hKp hC hH hS hG hGLog hLib hM.toMid hu hnr hnir))
  · obtain ⟨dt', cc, fv, args', kV, st1, st2, ld, bs, v, dI, dc, vs, tys, site, w', s1, s2, kL,
      -, -, -, -, -, hrunL, hcall, μ', z', hle, hstep, hcs, hlog, n, -, hR'⟩ := hst
    have hlib : LibCallStep F z z' := VStep4.lib_of_io hc hio hstep
    have hRes' := ResumeOKJ.mono hRes hle (VSteps4.single hstep) hcs hlog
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

/-! ## The intr half -/

/-- **The intr half at `LkJ J`** (`lk_lib_intr` with `WalkJOs_stmt`/`ConvJ_stmt`), at an intrinsic
head of the lock position `z`. -/
theorem lk_lib_intr_gen {Kp : Equiv.Fragment.Prog → Prop} {J : PosInv}
    {Ctx : mcfg dtyp → FTab → VPos → Prop}
    (hW : WalkJOs_stmt Kp J Ctx) (hCv : ConvJ_stmt Kp J)
    (p : Equiv.Fragment.Prog) (m : Module) (file : String) (ws : List FnWit)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (f : LLVM2Lean.IR.FnId) (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val))
    (hSt : Setting p m file) (hKp : Kp p)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hLO : ∀ n, o.int n ≠ 1)
    {z : VPos} (hCz : Ctx (Equiv.Corr.lower p) F z)
    (hz : LkJ J (Equiv.Corr.lower p) ws m F genv o f args z) {i : VInstrT} {c : code dtyp}
    {n : string} (hc : z.top.code = i :: c) (hn : libIntr? i = some n)
    (hK : Bad4 (Equiv.Corr.lower p) F z →
      BadUB4 (Equiv.Corr.lower p) F z ∧
        ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG (Equiv.Corr.lower p) z) ∧ ¬ BadIntrRange F z) :
    DoneL m f args o ∨ ∃ z', LibCallStep F z z' ∧ LkJ J (Equiv.Corr.lower p) ws m F genv o f args z' := by
  obtain ⟨μ, cv, cl, evs, K, hR, hK0, hrun, hRes⟩ := hz
  obtain ⟨hS, d, w, hH, hG, hGLog, hLib, hA⟩ := hR
  have hM : MidBlockF4Os (Equiv.Corr.lower p) μ F m o genv w d
      (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (InvXJ J (Equiv.Corr.lower p) genv μ d z cl) (some z) := by
    rcases hA with hA | hM
    · exact Equiv.Whole.RelF4.atBlock_mid4 _ ws m F genv o hH hA
    · exact hM
  rcases hW p m file ws F genv o hSt hKp hC hCz hH hS hG hGLog hLib hM i c hc
      (isUCall_of_libIntr hn) hLO with
    ⟨μ', z', hle, hst, -, hlog, -, hS', hM'⟩ | hub | hb
  · have hlib : LibCallStep F z z' := VStep4.lib_of_intr hc hn hst
    have hcs := libCallStep_callers hlib
    have hRes' := ResumeOKJ.mono hRes hle (VSteps4.single hst) hcs hlog
    rw [← hcs] at hRes'
    exact .inr ⟨z', hlib, μ', cv, cl, evs, K, ⟨hS', d, w, hH,
      Equiv.Whole.RelF4.globalsInv_mono hle hG, Equiv.Whole.GlueF4.globalsLogInv_mono hle hGLog,
      hLib, .inr hM'⟩, hK0, hrun, hRes'⟩
  · exact .inl (doneL_of_lub hK0 hrun hub)
  · obtain ⟨hu, hnr, hnir⟩ := hK hb
    exact .inl (doneL_of_lub hK0 hrun
      (hCv p m file ws F genv o hSt hKp hC hH hS hG hGLog hLib hM.toMid hu hnr hnir))

/-! ## The leg -/

/-- **Leg L at `LkJ J`** (`leg_lib_gen_stmt`), from an `ExactThread` for `J`, the lock's context,
layer 1 under `Kp`, and the walk and converse at `J`. The real step's head is read at `x`: an
intrinsic call (the intr half) or, under `VStep4`'s guard `LibHeadOK`, a `libIO?` call (the io
half, `ioHead_of_guard`). -/
theorem leg_lib_gen {Kp : Equiv.Fragment.Prog → Prop} {J : PosInv}
    {Ctx : mcfg dtyp → FTab → VPos → Prop}
    (hT : ∀ p F, ExactThread p F (Ctx (Equiv.Corr.lower p) F) (J (Equiv.Corr.lower p)))
    (hKB : KeptBad4 Kp) (hCL : CtxLock Kp Ctx) (hW : WalkJOs_stmt Kp J Ctx) (hCv : ConvJ_stmt Kp J) :
    leg_lib_gen_stmt Kp J := by
  intro p m file ws o f args hctx F genv x x' z hx hz hs h hH
  obtain ⟨hS, hKp, hcw, -, hO⟩ := hctx
  have hCz : Ctx (Equiv.Corr.lower p) F z := hCL p m file F x z hS hKp hx hs
  have hK := keptBad4_sim hKB hKp hx hs
  by_cases hni : NoIntrHead x
  · obtain ⟨i, c, hc, hio⟩ := ioHead_of_guard hni h hH
    have hn := hni i c hc
    rw [hs.1] at hc
    exact lk_lib_io_gen hT hCv p m file ws F genv o f args hS hKp hcw hO.1 hO.2 hCz hz hc hio hn hK
  · have hex : ∃ i c, x.top.code = i :: c ∧ ∃ n, libIntr? i = some n := by
      refine Classical.byContradiction fun hne => hni fun i c hc => ?_
      cases hl : libIntr? i with
      | none => rfl
      | some n => exact (hne ⟨i, c, hc, n, hl⟩).elim
    obtain ⟨i, c, hc, n, hn⟩ := hex
    rw [hs.1] at hc
    exact lk_lib_intr_gen hW hCv p m file ws F genv o f args hS hKp hcw hO.1 hCz hz hc hn hK

end Equiv.Whole.PrefixLockGenLibLeg
