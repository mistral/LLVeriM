import Equiv.Whole.GlueF6
import Equiv.Whole.F6Heads
import Equiv.Whole.F6OracleTick
import Equiv.Whole.EntryF6
import Equiv.Whole.EntryF6Init
import Equiv.Whole.ArgvSealedF6Entry
import Equiv.Whole.BaFX

/-! # The oracle parts of `GlueF6`, closed

`GlueF6.LibOk6Stmt`, `TickInit6Stmt` and `TickSetup6Stmt` are the conclusions of existing
theorems: `F6Heads.libOk_oracleOf6_inF6` (`libOk_oracleOf6'` with `HeadsEval6` from
`headsEval6_of_InF6`), `F6OracleTick.tick_initModule6` and `F6OracleTick.tick_mainSetup6`. This file
only instantiates them, so the headline `equiv_F6a_of_parts*` carries no oracle premise.
Rule 6: the instances and mutations are those of the cited theorems
(`F6OracleGenv`/`F6OracleTick` Examples); this file adds no statement. -/

namespace Equiv.Whole.GlueF6OracleParts

/-- `LibOk6Stmt` holds (`F6Heads.libOk_oracleOf6_inF6`). -/
theorem libOk6Stmt : Equiv.Whole.GlueF6.LibOk6Stmt :=
  fun _ m file hp hA => Equiv.Whole.F6Heads.libOk_oracleOf6_inF6 hp m file hA

/-- `TickInit6Stmt` holds (`F6OracleTick.tick_initModule6`). -/
theorem tickInit6Stmt : Equiv.Whole.GlueF6.TickInit6Stmt :=
  fun _ _ _ hmi hf hty env _ _ _ hrun => Equiv.Whole.F6OracleTick.tick_initModule6 hmi hf hty env hrun

/-- `TickSetup6Stmt` holds (`F6OracleTick.tick_mainSetup6`). -/
theorem tickSetup6Stmt : Equiv.Whole.GlueF6.TickSetup6Stmt :=
  fun _ _ _ hmi hf hty file env _ _ _ _ hrun =>
    Equiv.Whole.F6OracleTick.tick_mainSetup6 hmi hf hty file env hrun

/-- **`EntryF6.equiv_F6a_noPtrGlob_of_init` without its oracle premises**: `hLib`/`hTI`/`hTS` are
`libOk6Stmt`/`tickInit6Stmt`/`tickSetup6Stmt`. The remaining premises are the entry memory facts
(`hMF0`/`hMFA`) and the step parts (`hS`). -/
theorem equiv_F6a_noPtrGlob_of_init'
    (hMF0 : ∀ p m, Equiv.Whole.EntryF6.NoPtrGlob6 p = true → Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m →
      Equiv.Whole.EntryF6.MemF6InitMain0 p m)
    (hMFA : ∀ p m, Equiv.Whole.EntryF6.NoPtrGlob6 p = true → Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m →
      Equiv.Whole.EntryF6.MemF6InitArgc p m)
    (hS : ∀ p ws m, Equiv.Whole.F6.InF6a p → Equiv.Corr.CorrP p m →
      Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m →
      Equiv.Whole.F6.RunHypF6 p → Equiv.Whole.GlueF6.StepParts6 p ws m) :
    ∀ (ι : Equiv.Bridge.PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
      Equiv.Whole.EntryF6.NoPtrGlob6 p = true → Equiv.Whole.F6.InF6a p →
      Equiv.Corr.CorrP p m → Equiv.Whole.FileOk file →
      Equiv.Whole.GlueF3.ArgcFileOk m file → Equiv.Whole.F6.RunHypF6 p →
      ∃ f args, Equiv.Whole.startL m file = some (f, args) ∧
        ∃ oV, Equiv.ObsV (Equiv.Whole.runV p) oV ∧
          Equiv.Agree (Equiv.Whole.RetRel ι) oV
            (Equiv.ObsL (Equiv.Whole.runL m f args (Equiv.Whole.F6.oracleOf6 p m file))) :=
  Equiv.Whole.EntryF6.equiv_F6a_noPtrGlob_of_init hMF0 hMFA libOk6Stmt tickInit6Stmt tickSetup6Stmt hS

/-- **The F6a headline for `NoPtrGlob6` programs, modulo the step parts only**:
`equiv_F6a_noPtrGlob_of_init'` with the entry memory facts `hMF0`/`hMFA` discharged by
`EntryF6Init.memF6InitMain0_of_F6`/`memF6InitArgc_of_F6`. The one remaining
premise is the named `hS : StepParts6`. -/
theorem equiv_F6a_noPtrGlob_of_stepParts
    (hS : ∀ p ws m, Equiv.Whole.F6.InF6a p → Equiv.Corr.CorrP p m →
      Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m →
      Equiv.Whole.F6.RunHypF6 p → Equiv.Whole.GlueF6.StepParts6 p ws m) :
    ∀ (ι : Equiv.Bridge.PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
      Equiv.Whole.EntryF6.NoPtrGlob6 p = true → Equiv.Whole.F6.InF6a p →
      Equiv.Corr.CorrP p m → Equiv.Whole.FileOk file →
      Equiv.Whole.GlueF3.ArgcFileOk m file → Equiv.Whole.F6.RunHypF6 p →
      ∃ f args, Equiv.Whole.startL m file = some (f, args) ∧
        ∃ oV, Equiv.ObsV (Equiv.Whole.runV p) oV ∧
          Equiv.Agree (Equiv.Whole.RetRel ι) oV
            (Equiv.ObsL (Equiv.Whole.runL m f args (Equiv.Whole.F6.oracleOf6 p m file))) :=
  equiv_F6a_noPtrGlob_of_init'
    (fun p m hn6 hp hc => Equiv.Whole.EntryF6Init.memF6InitMain0_of_F6 p m hp hc hn6)
    (fun p m hn6 hp hc => Equiv.Whole.EntryF6Init.memF6InitArgc_of_F6 p m hp hc hn6) hS

/-- **`EntrySealedP` for `NoPtrGlob6` programs** (in-tree, no `globInitPtr6_of_F6`): through
`ArgvSealedF6.entrySealedP_of_modF4` with `EntryF6.modF4_of_F6` and `BaFX.mcfg_ba_F6`. -/
theorem entrySealedP_of_noPtrGlob6 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF6 p) (hn : Equiv.Whole.EntryF6.NoPtrGlob6 p = true)
    (hc : Equiv.Corr.CorrP p m) : Equiv.Whole.ArgvSealedF6.EntrySealedP p :=
  Equiv.Whole.ArgvSealedF6.entrySealedP_of_modF4 (Equiv.Whole.EntryF6.modF4_of_F6 hp hn hc)
    (Equiv.Whole.BaFX.mcfg_ba_F6 p hp)

/-- **The F6a headline for `NoPtrGlob6` programs, modulo `stepParts6_of_F6a`'s shape**: the step
parts are asked only at `NoPtrGlob6` programs and may use `EntrySealedP p`
(`StepPartsF6.stepParts6_of_F6a`'s `hS0`), which `entrySealedP_of_noPtrGlob6` supplies. Through
`GlueF6.equiv_F6a_of_parts_scopedS` at `S p := NoPtrGlob6 p = true`; entry, oracle and entry-memory
parts as in `equiv_F6a_noPtrGlob_of_stepParts`. The closed headline is this at
`hS := fun _ _ _ => StepPartsF6.stepParts6_of_F6a`. -/
theorem equiv_F6a_noPtrGlob_of_stepPartsS
    (hS : ∀ p ws m, Equiv.Whole.F6.InF6a p → Equiv.Corr.CorrP p m →
      Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m → Equiv.Whole.F6.RunHypF6 p →
      Equiv.Whole.ArgvSealedF6.EntrySealedP p → Equiv.Whole.GlueF6.StepParts6 p ws m) :
    ∀ (ι : Equiv.Bridge.PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
      Equiv.Whole.EntryF6.NoPtrGlob6 p = true → Equiv.Whole.F6.InF6a p →
      Equiv.Corr.CorrP p m → Equiv.Whole.FileOk file →
      Equiv.Whole.GlueF3.ArgcFileOk m file → Equiv.Whole.F6.RunHypF6 p →
      ∃ f args, Equiv.Whole.startL m file = some (f, args) ∧
        ∃ oV, Equiv.ObsV (Equiv.Whole.runV p) oV ∧
          Equiv.Agree (Equiv.Whole.RetRel ι) oV
            (Equiv.ObsL (Equiv.Whole.runL m f args (Equiv.Whole.F6.oracleOf6 p m file))) :=
  Equiv.Whole.GlueF6.equiv_F6a_of_parts_scopedS (fun p => Equiv.Whole.EntryF6.NoPtrGlob6 p = true)
    Equiv.Whole.EntryF6.entryOf_scoped
    (Equiv.Whole.EntryF6.entryMain0_scoped
      (fun p m hn6 hp hc => Equiv.Whole.EntryF6Init.memF6InitMain0_of_F6 p m hp hc hn6))
    (Equiv.Whole.EntryF6.entryArgc_scoped
      (fun p m hn6 hp hc => Equiv.Whole.EntryF6Init.memF6InitArgc_of_F6 p m hp hc hn6))
    libOk6Stmt tickInit6Stmt tickSetup6Stmt
    (fun p ws m hn hpa hc hC hrun => hS p ws m hpa hc hC hrun (entrySealedP_of_noPtrGlob6 hpa.1 hn hc))

end Equiv.Whole.GlueF6OracleParts
