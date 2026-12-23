import Equiv.Whole.PrefixLockGenJumpLeg
import Equiv.Whole.PrefixLockInstrLeg

/-!
# Instruction leg at `LkJ J`

`PrefixLockInstrLeg.leg_instr` over an abstract position invariant `J`: `leg_instr_gen` proves
`PrefixLockGen.leg_instr_gen_stmt Kp J` from the walk at `J` (`WalkJOs_stmt Kp J Ctx`, the walk at
`MidBlockF4Os`, so `R_F4XJ`'s OS pin carries), the converse
at `J` (`ConvJ_stmt Kp J`), layer 1 under `Kp` (`KeptBad4 Kp`) and the lock's context
(`CtxLock Kp Ctx`). The proof is `leg_instr`'s: the walk's single `VStep4` is the lock's
`InstrStep` (`instrStep_vstep4_eq`), so `R_F4XJ` holds at its successor, and the resume stack is
carried by `ResumeOKJ.mono`. `J` is carried by the walk itself, so no `ExactThread` is needed here.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockGenInstrLeg

open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.TopLevel Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 (FTab VPos LogExt)
open Equiv.Whole.GlueF4 (Reach4 Bad4 VStep4 VSteps4 withLogG)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF4 (MidBlockF4 MidBlockF4Os)
open Equiv.Whole.UBFreeF4 (BadIntrRange)
open Equiv.Whole.UBFreePrefixLockF4 (BadUB4)
open Equiv.Whole.UBFreePrefixLockProofF4 (LUb DoneL SimPos InstrStep)
open Equiv.Whole.PrefixLockInstrF4 (InstrStep.inv InstrStep.transport)
open Equiv.Whole.PrefixLockInstrLeg (instrStep_vstep4_eq isUCall_of_isCall doneL_of_lub bad4_callers
  instrStep_callers)
open Equiv.Whole.PrefixLockGen (PosInv InvXJ R_F4XJ LkJ KeptBad4 CtxLock WalkJOs_stmt ConvJ_stmt
  leg_instr_gen_stmt)
open Equiv.Whole.PrefixLockGenJumpLeg (ResumeOKJ.mono)
open LLVM2Lean.IR (Module)
open FVM (Orc)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **Layer 1 at a lock position** under `Kp` (`PrefixLockInstrLeg.kept_bad4_sim` with
`KeptBad4 Kp` for `kept_bad4`). -/
theorem keptBad4_sim {Kp : Equiv.Fragment.Prog → Prop} (hKB : KeptBad4 Kp) {p : Equiv.Fragment.Prog}
    (hKp : Kp p) {F : FTab} {x z : VPos}
    (hx : Reach4 p F x) (hs : SimPos F x z) (hb : Bad4 (Equiv.Corr.lower p) F z) :
    BadUB4 (Equiv.Corr.lower p) F z ∧
      ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG (Equiv.Corr.lower p) z) ∧ ¬ BadIntrRange F z := by
  obtain ⟨ht, hst, hl, -⟩ := hs
  obtain ⟨hu, hnr, hnir⟩ := hKB p hKp F x hx (bad4_callers ht hst hl hb)
  exact ⟨Equiv.Whole.UBFreePrefixLockProofF4.badUB4_callers ht hst hl hu,
    Equiv.Whole.UBFreePrefixLockProofF4.badRange_callers ht hst hl hnr,
    Equiv.Whole.UBFreePrefixLockProofF4.badIntrRange_callers ht hst hl hnir⟩

/-- **The instruction leg, segment level, at `J`** (`instr_leg_R` with `WalkJOs_stmt`/`ConvJ_stmt`). -/
theorem instr_leg_RJ {Kp : Equiv.Fragment.Prog → Prop} {J : PosInv}
    {Ctx : mcfg dtyp → FTab → VPos → Prop}
    (hW : WalkJOs_stmt Kp J Ctx) (hCv : ConvJ_stmt Kp J)
    (p : Equiv.Fragment.Prog) (m : Module) (file : String) (ws : List FnWit)
    (F : FTab) (genv : rmap dvalue) (o : Orc)
    (hS : Equiv.Whole.UBFreeF4.Setting p m file) (hKp : Kp p)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hLO : ∀ n, o.int n ≠ 1)
    {μ : MemMap} {z z' : VPos} {cv : SegV} {cl : SegL}
    (hCz : Ctx (Equiv.Corr.lower p) F z)
    (hR : R_F4XJ J (Equiv.Corr.lower p) ws m F genv o μ z cv cl)
    (h : InstrStep (Equiv.Corr.lower p) F z z')
    (hK : Bad4 (Equiv.Corr.lower p) F z →
      BadUB4 (Equiv.Corr.lower p) F z ∧
        ¬ Equiv.Whole.RunHypF3.BadRange F (withLogG (Equiv.Corr.lower p) z) ∧ ¬ BadIntrRange F z) :
    LUb cl ∨ ∃ μ', μ.Le μ' ∧ R_F4XJ J (Equiv.Corr.lower p) ws m F genv o μ' z' cv cl ∧
      VStep4 (Equiv.Corr.lower p) F z z' ∧ LogExt z.log z'.log := by
  obtain ⟨hSg, d, w, hH, hG, hGLog, hLib, hA⟩ := hR
  have hM : MidBlockF4Os (Equiv.Corr.lower p) μ F m o genv w d
      (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (InvXJ J (Equiv.Corr.lower p) genv μ d z cl) (some z) := by
    rcases hA with hA | hM
    · exact Equiv.Whole.RelF4.atBlock_mid4 _ ws m F genv o hH hA
    · exact hM
  obtain ⟨-, -, i, c, hc, hic⟩ := id h
  rcases hW p m file ws F genv o hS hKp hC hCz hH hSg hG hGLog hLib hM i c hc
      (isUCall_of_isCall hic) hLO with
    ⟨μ', x', hle, hst, -, hlog, -, hS', hM'⟩ | hub | hb
  · cases instrStep_vstep4_eq h hst
    exact .inr ⟨μ', hle, ⟨hS', d, w, hH, Equiv.Whole.RelF4.globalsInv_mono hle hG,
      Equiv.Whole.GlueF4.globalsLogInv_mono hle hGLog, hLib, .inr hM'⟩, hst, hlog⟩
  · exact .inl hub
  · obtain ⟨hu, hnr, hnir⟩ := hK hb
    exact .inl (hCv p m file ws F genv o hS hKp hC hH hSg hG hGLog hLib hM.toMid hu hnr hnir)

/-- **Leg I at `LkJ J`** (`leg_instr_gen_stmt`), from the walk and converse at `J`, layer 1 under
`Kp`, and the lock's context. -/
theorem leg_instr_gen {Kp : Equiv.Fragment.Prog → Prop} {J : PosInv}
    {Ctx : mcfg dtyp → FTab → VPos → Prop}
    (hKB : KeptBad4 Kp) (hCL : CtxLock Kp Ctx) (hW : WalkJOs_stmt Kp J Ctx) (hCv : ConvJ_stmt Kp J) :
    leg_instr_gen_stmt Kp J := by
  intro p m file ws o f args hctx F genv x x' z hx hz hs h
  obtain ⟨hS, hKp, hcw, -, hO⟩ := hctx
  have hCz : Ctx (Equiv.Corr.lower p) F z := hCL p m file F x z hS hKp hx hs
  have ht := InstrStep.transport h hs.1 hs.2.1 hs.2.2.1
  obtain ⟨μ, cv, cl, evs, K, hR, hK0, hrun, hRes⟩ := hz
  rcases instr_leg_RJ hW hCv p m file ws F genv o hS hKp hcw hO.1 hCz hR ht
      (keptBad4_sim hKB hKp hx hs) with hub | ⟨μ', hle, hR', hst, hlog⟩
  · exact .inl (doneL_of_lub hK0 hrun hub)
  · have hc := instrStep_callers ht
    have hRes' := ResumeOKJ.mono hRes hle (VSteps4.single hst) hc hlog
    rw [← hc] at hRes'
    exact .inr ⟨_, ht, μ', cv, cl, evs, K, hR', hK0, hrun, hRes'⟩

end Equiv.Whole.PrefixLockGenInstrLeg
