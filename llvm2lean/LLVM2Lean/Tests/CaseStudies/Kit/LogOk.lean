import LLVM2Lean.Tests.CaseStudies.Control.NegOffsetKit
import LLVM2Lean.Tests.CaseStudies.Control.NegOffsetPlain
import LLVM2Lean.Tests.CaseStudies.F1.AbsInt
import LLVM2Lean.Tests.CaseStudies.F1.MidpointIR
import LLVM2Lean.Tests.CaseStudies.F1.MidpointNaive
import LLVM2Lean.Tests.CaseStudies.F1.SdivMin
import LLVM2Lean.Tests.CaseStudies.F2.Matmul2dIR
import LLVM2Lean.Tests.CaseStudies.F2.MemmoveOverlap
import LLVM2Lean.Tests.CaseStudies.F2.ReverseInplaceIR
import LLVM2Lean.Tests.CaseStudies.F3.RingBufferIR
import LLVM2Lean.Tests.CaseStudies.F4.AckermannIR
import LLVM2Lean.Tests.CaseStudies.F4.FactRecIR
import LLVM2Lean.Tests.CaseStudies.F5.SpinAtomicWait
import LLVM2Lean.Tests.CaseStudies.F5.SpinC
import LLVM2Lean.Tests.CaseStudies.F5.SpinCppNt
import LLVM2Lean.Tests.CaseStudies.F6.FastmathNnan
import LLVM2Lean.Tests.CaseStudies.F6.FloatToIntIR
import LLVM2Lean.Tests.CaseStudies.F6.NanCompareIR
import LLVM2Lean.Tests.CaseStudies.F6.NewtonSqrtIR
import LLVM2Lean.Tests.CaseStudies.F7.CreateJoin
import LLVM2Lean.Tests.CaseStudies.F7.DanglingRetval
import LLVM2Lean.Tests.CaseStudies.F7.DeadlockAb
import LLVM2Lean.Tests.CaseStudies.F7.MutexCounter
import LLVM2Lean.Tests.CaseStudies.F8.Lb
import LLVM2Lean.Tests.CaseStudies.F8.Mp
import LLVM2Lean.Tests.CaseStudies.F8.Peterson
import LLVM2Lean.Tests.CaseStudies.F8.Sb
import LLVM2Lean.Tests.CaseStudies.F8.Spinlock
import LLVM2Lean.Tests.CaseStudies.F9.AtomicVsAtomic
import LLVM2Lean.Tests.CaseStudies.F9.BitfieldChars
import LLVM2Lean.Tests.CaseStudies.F9.FreeAfterJoin
import LLVM2Lean.Tests.CaseStudies.F9.RaceAfterJoin
import LLVM2Lean.Tests.CaseStudies.F9.WriteOnlyRace
import LLVM2Lean.Tests.CaseStudies.Pilot.GcdIR
import LLVM2Lean.Tests.CaseStudies.Pilot.Mp
import LLVM2Lean.Tests.CaseStudies.Ported.F1.CheckedMul
import LLVM2Lean.Tests.CaseStudies.RedTeam.RestrictAlias
import LLVM2Lean.Tests.CaseStudies.RedTeam.Rows
import LLVM2Lean.Tests.CaseStudies.Second.FloatToInt
import LLVM2Lean.Tests.CaseStudies.Second.Midpoint
import LLVM2Lean.IR.Concurrency.Bind.LogShape

/-!
# The bridges' module condition on every case study's module (`Module.logOk`, `ModOk`)

The step-shape bridges (`llvm_reports_stop_whole_iff_logShape`, `stopMoves_shape`) take `ModOk m`,
decided by `Module.logOk` (`Module.logOk_iff`). Its conjuncts (`IR/Concurrency/Bind/LogShape.lean`,
`ModOk.call`, `ModOk.invoke`): every call and `invoke` of a defined function has arguments and a
return of a step's shape (`callArgsOk`), checked against every callee the module declares:
* its write pass has a step's shape (`argsShp ≤ Shp.sh`, also at each variadic parameter count the
  module declares): no call with two `writable` arguments, and no `byval` argument before a
  `writable` one, since over the guessing heap a store-back reads the bytes it stores back in the
  write pass (`gStoreBack`);
* a call that frees a `byval` copy at its return asks no `dereferenceable` bytes of its result
  (`callResOk`), and an intrinsic call's result asks none.

`initializes` parameters are admitted.

Every module of the case studies (`ll_def`, clang 23 at `-O0`) satisfies it, by `decide` on the
parsed module: the table below evaluates it, and one theorem per module proves it in the kernel.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace CaseStudies.Kit.LogOk

/-- The case studies' modules, by name. -/
def mods : List (String × Module) := [
  ("CaseStudies.Control.NegOffsetKit.negMod", CaseStudies.Control.NegOffsetKit.negMod),
  ("CaseStudies.Control.NegOffsetPlain.negMod", CaseStudies.Control.NegOffsetPlain.negMod),
  ("CaseStudies.F1.AbsInt.absMod", CaseStudies.F1.AbsInt.absMod),
  ("CaseStudies.F1.Midpoint.midMod", CaseStudies.F1.Midpoint.midMod),
  ("CaseStudies.F1.MidpointNaive.naiveMod", CaseStudies.F1.MidpointNaive.naiveMod),
  ("CaseStudies.F1.SdivMin.sdivMod", CaseStudies.F1.SdivMin.sdivMod),
  ("CaseStudies.F2.Matmul2d.matMod", CaseStudies.F2.Matmul2d.matMod),
  ("CaseStudies.F2.MemmoveOverlap.mvMod", CaseStudies.F2.MemmoveOverlap.mvMod),
  ("CaseStudies.F2.ReverseInplace.revMod", CaseStudies.F2.ReverseInplace.revMod),
  ("CaseStudies.F3.RingBuffer.ringMod", CaseStudies.F3.RingBuffer.ringMod),
  ("CaseStudies.F4.Ackermann.ackMod", CaseStudies.F4.Ackermann.ackMod),
  ("CaseStudies.F4.FactRec.factMod", CaseStudies.F4.FactRec.factMod),
  ("CaseStudies.F4.FactRec.frameMod", CaseStudies.F4.FactRec.frameMod),
  ("CaseStudies.F5.SpinAtomicWait.saw0", CaseStudies.F5.SpinAtomicWait.saw0),
  ("CaseStudies.F5.SpinAtomicWait.saw0nfl", CaseStudies.F5.SpinAtomicWait.saw0nfl),
  ("CaseStudies.F5.SpinC.spinMod", CaseStudies.F5.SpinC.spinMod),
  ("CaseStudies.F5.SpinCppNt.nt", CaseStudies.F5.SpinCppNt.nt),
  ("CaseStudies.F6.FastmathNnan.nnanMod", CaseStudies.F6.FastmathNnan.nnanMod),
  ("CaseStudies.F6.FloatToInt.ftiMod", CaseStudies.F6.FloatToInt.ftiMod),
  ("CaseStudies.F6.NanCompare.ncMod", CaseStudies.F6.NanCompare.ncMod),
  ("CaseStudies.F6.NewtonSqrt.nsMod", CaseStudies.F6.NewtonSqrt.nsMod),
  ("CaseStudies.F7.CreateJoin.cjMod", CaseStudies.F7.CreateJoin.cjMod),
  ("CaseStudies.F7.DanglingRetval.drMod", CaseStudies.F7.DanglingRetval.drMod),
  ("CaseStudies.F7.DeadlockAb.dfMod", CaseStudies.F7.DeadlockAb.dfMod),
  ("CaseStudies.F7.MutexCounter.mcMod", CaseStudies.F7.MutexCounter.mcMod),
  ("CaseStudies.F8.Lb.lbMod", CaseStudies.F8.Lb.lbMod),
  ("CaseStudies.F8.Mp.mpMod", CaseStudies.F8.Mp.mpMod),
  ("CaseStudies.F8.Peterson.ptMod", CaseStudies.F8.Peterson.ptMod),
  ("CaseStudies.F8.Sb.sbMod", CaseStudies.F8.Sb.sbMod),
  ("CaseStudies.F8.Spinlock.slMod", CaseStudies.F8.Spinlock.slMod),
  ("CaseStudies.F9.AtomicVsAtomic.avaMod", CaseStudies.F9.AtomicVsAtomic.avaMod),
  ("CaseStudies.F9.BitfieldChars.bfcMod", CaseStudies.F9.BitfieldChars.bfcMod),
  ("CaseStudies.F9.FreeAfterJoin.fajMod", CaseStudies.F9.FreeAfterJoin.fajMod),
  ("CaseStudies.F9.RaceAfterJoin.rajMod", CaseStudies.F9.RaceAfterJoin.rajMod),
  ("CaseStudies.F9.WriteOnlyRace.worMod", CaseStudies.F9.WriteOnlyRace.worMod),
  ("CaseStudies.Pilot.Gcd.gcdMod", CaseStudies.Pilot.Gcd.gcdMod),
  ("CaseStudies.Pilot.Mp.mpMod", CaseStudies.Pilot.Mp.mpMod),
  ("CaseStudies.Pilot.Mp.mpMod0", CaseStudies.Pilot.Mp.mpMod0),
  ("CaseStudies.Ported.F1.CheckedMul.cmMod", CaseStudies.Ported.F1.CheckedMul.cmMod),
  ("CaseStudies.RedTeam.RestrictAlias.rMod", CaseStudies.RedTeam.RestrictAlias.rMod),
  ("CaseStudies.RedTeam.Rows.retMod", CaseStudies.RedTeam.Rows.retMod),
  ("CaseStudies.RedTeam.Rows.recMod", CaseStudies.RedTeam.Rows.recMod),
  ("CaseStudies.RedTeam.Rows.capMod", CaseStudies.RedTeam.Rows.capMod),
  ("CaseStudies.RedTeam.Rows.fmtMod", CaseStudies.RedTeam.Rows.fmtMod),
  ("CaseStudies.RedTeam.Rows.bigMod", CaseStudies.RedTeam.Rows.bigMod),
  ("CaseStudies.Second.FloatToInt.ftiMod", CaseStudies.Second.FloatToInt.ftiMod),
  ("CaseStudies.Second.Midpoint.midMod", CaseStudies.Second.Midpoint.midMod)
]

/-- The modules that fail the condition (none). -/
def failing : List String := (mods.filter fun p => !p.2.logOk).map (·.1)

#eval failing
#guard failing.isEmpty

theorem Control_NegOffsetKit_negMod_logOk :
    CaseStudies.Control.NegOffsetKit.negMod.logOk = true := by decide +kernel
theorem Control_NegOffsetPlain_negMod_logOk :
    CaseStudies.Control.NegOffsetPlain.negMod.logOk = true := by decide +kernel
theorem F1_AbsInt_absMod_logOk :
    CaseStudies.F1.AbsInt.absMod.logOk = true := by decide +kernel
theorem F1_Midpoint_midMod_logOk :
    CaseStudies.F1.Midpoint.midMod.logOk = true := by decide +kernel
theorem F1_MidpointNaive_naiveMod_logOk :
    CaseStudies.F1.MidpointNaive.naiveMod.logOk = true := by decide +kernel
theorem F1_SdivMin_sdivMod_logOk :
    CaseStudies.F1.SdivMin.sdivMod.logOk = true := by decide +kernel
theorem F2_Matmul2d_matMod_logOk :
    CaseStudies.F2.Matmul2d.matMod.logOk = true := by decide +kernel
theorem F2_MemmoveOverlap_mvMod_logOk :
    CaseStudies.F2.MemmoveOverlap.mvMod.logOk = true := by decide +kernel
theorem F2_ReverseInplace_revMod_logOk :
    CaseStudies.F2.ReverseInplace.revMod.logOk = true := by decide +kernel
theorem F3_RingBuffer_ringMod_logOk :
    CaseStudies.F3.RingBuffer.ringMod.logOk = true := by decide +kernel
theorem F4_Ackermann_ackMod_logOk :
    CaseStudies.F4.Ackermann.ackMod.logOk = true := by decide +kernel
theorem F4_FactRec_factMod_logOk :
    CaseStudies.F4.FactRec.factMod.logOk = true := by decide +kernel
theorem F4_FactRec_frameMod_logOk :
    CaseStudies.F4.FactRec.frameMod.logOk = true := by decide +kernel
theorem F5_SpinAtomicWait_saw0_logOk :
    CaseStudies.F5.SpinAtomicWait.saw0.logOk = true := by decide +kernel
theorem F5_SpinAtomicWait_saw0nfl_logOk :
    CaseStudies.F5.SpinAtomicWait.saw0nfl.logOk = true := by decide +kernel
theorem F5_SpinC_spinMod_logOk :
    CaseStudies.F5.SpinC.spinMod.logOk = true := by decide +kernel
theorem F5_SpinCppNt_nt_logOk :
    CaseStudies.F5.SpinCppNt.nt.logOk = true := by decide +kernel
theorem F6_FastmathNnan_nnanMod_logOk :
    CaseStudies.F6.FastmathNnan.nnanMod.logOk = true := by decide +kernel
theorem F6_FloatToInt_ftiMod_logOk :
    CaseStudies.F6.FloatToInt.ftiMod.logOk = true := by decide +kernel
theorem F6_NanCompare_ncMod_logOk :
    CaseStudies.F6.NanCompare.ncMod.logOk = true := by decide +kernel
theorem F6_NewtonSqrt_nsMod_logOk :
    CaseStudies.F6.NewtonSqrt.nsMod.logOk = true := by decide +kernel
theorem F7_CreateJoin_cjMod_logOk :
    CaseStudies.F7.CreateJoin.cjMod.logOk = true := by decide +kernel
theorem F7_DanglingRetval_drMod_logOk :
    CaseStudies.F7.DanglingRetval.drMod.logOk = true := by decide +kernel
theorem F7_DeadlockAb_dfMod_logOk :
    CaseStudies.F7.DeadlockAb.dfMod.logOk = true := by decide +kernel
theorem F7_MutexCounter_mcMod_logOk :
    CaseStudies.F7.MutexCounter.mcMod.logOk = true := by decide +kernel
theorem F8_Lb_lbMod_logOk :
    CaseStudies.F8.Lb.lbMod.logOk = true := by decide +kernel
theorem F8_Mp_mpMod_logOk :
    CaseStudies.F8.Mp.mpMod.logOk = true := by decide +kernel
theorem F8_Peterson_ptMod_logOk :
    CaseStudies.F8.Peterson.ptMod.logOk = true := by decide +kernel
theorem F8_Sb_sbMod_logOk :
    CaseStudies.F8.Sb.sbMod.logOk = true := by decide +kernel
theorem F8_Spinlock_slMod_logOk :
    CaseStudies.F8.Spinlock.slMod.logOk = true := by decide +kernel
theorem F9_AtomicVsAtomic_avaMod_logOk :
    CaseStudies.F9.AtomicVsAtomic.avaMod.logOk = true := by decide +kernel
theorem F9_BitfieldChars_bfcMod_logOk :
    CaseStudies.F9.BitfieldChars.bfcMod.logOk = true := by decide +kernel
theorem F9_FreeAfterJoin_fajMod_logOk :
    CaseStudies.F9.FreeAfterJoin.fajMod.logOk = true := by decide +kernel
theorem F9_RaceAfterJoin_rajMod_logOk :
    CaseStudies.F9.RaceAfterJoin.rajMod.logOk = true := by decide +kernel
theorem F9_WriteOnlyRace_worMod_logOk :
    CaseStudies.F9.WriteOnlyRace.worMod.logOk = true := by decide +kernel
theorem Pilot_Gcd_gcdMod_logOk :
    CaseStudies.Pilot.Gcd.gcdMod.logOk = true := by decide +kernel
theorem Pilot_Mp_mpMod_logOk :
    CaseStudies.Pilot.Mp.mpMod.logOk = true := by decide +kernel
theorem Pilot_Mp_mpMod0_logOk :
    CaseStudies.Pilot.Mp.mpMod0.logOk = true := by decide +kernel
theorem Ported_F1_CheckedMul_cmMod_logOk :
    CaseStudies.Ported.F1.CheckedMul.cmMod.logOk = true := by decide +kernel
theorem RedTeam_RestrictAlias_rMod_logOk :
    CaseStudies.RedTeam.RestrictAlias.rMod.logOk = true := by decide +kernel
theorem RedTeam_Rows_retMod_logOk :
    CaseStudies.RedTeam.Rows.retMod.logOk = true := by decide +kernel
theorem RedTeam_Rows_recMod_logOk :
    CaseStudies.RedTeam.Rows.recMod.logOk = true := by decide +kernel
theorem RedTeam_Rows_capMod_logOk :
    CaseStudies.RedTeam.Rows.capMod.logOk = true := by decide +kernel
theorem RedTeam_Rows_fmtMod_logOk :
    CaseStudies.RedTeam.Rows.fmtMod.logOk = true := by decide +kernel
theorem RedTeam_Rows_bigMod_logOk :
    CaseStudies.RedTeam.Rows.bigMod.logOk = true := by decide +kernel
theorem Second_FloatToInt_ftiMod_logOk :
    CaseStudies.Second.FloatToInt.ftiMod.logOk = true := by decide +kernel
theorem Second_Midpoint_midMod_logOk :
    CaseStudies.Second.Midpoint.midMod.logOk = true := by decide +kernel

end CaseStudies.Kit.LogOk
