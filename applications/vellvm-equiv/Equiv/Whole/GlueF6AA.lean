import Equiv.Whole.GlueF6FullParts
import Equiv.Whole.AAStmtProvisional
import Equiv.Whole.F6OracleAA
import Equiv.Whole.F6FullAA
import Equiv.Whole.GlueF6RqKeyExamples

/-!
# The `equiv_F6F_aa` skeleton

The top-level composition of the relocating headline `F6FullAA.equiv_F6F_aa_stmt`, with every piece
that is not yet proved as a **named hypothesis**.

`equiv_F6F_aa_of_lock` is `GlueF6Full.equiv_F6_of_lock_gen` at `RH := RunHypF6AA`,
`O := oracleOf6AA` and `Rq := Rq6AA`, at `wild := true`. The entry, oracle and tick parts are
discharged here:
* `hOf`: `EntryF6Ptr.entry_of_F6p` (it reads no address premise);
* `hE0`/`hEA`: `GlueF6General.entryMain0F6_of_partsI`/`entryArgcF6_of_partsI` at `AddrAdmInit`,
  which is `AddrAdmissibleAA`'s first conjunct word for word (`hr.1.2.1.1`), with the general entry
  leaves of `GlueF6FullParts.equiv_F6F`;
* `hO`: `F6EntryF0.oracleFrom6_oracleOf6AA_F0` (`F6OracleAA.oracleFrom6_oracleOf6AA` with the
  chosen entry's table `e.1 = F0 p` exposed); `StartsInit6` is its third conjunct;
* `hLib`: `F6OracleAA.libOk6StmtAA` from `AddrAdmissibleAA`'s run arm (`hr.1.2.1.2`);
* `hTI`/`hTS`: `GlueF6OracleParts.tickInit6Stmt`/`tickSetup6Stmt`.

**Open hypotheses**:
* `hNB6`: `¬ Bad6` along `Reach6` under `RunHypF6AA`. The gen glue asks for it at `Bad6`; it is
  false in general for a program with a relocated `malloc` (`BadPlace` holds there). It is eliminated
  when `equiv_F6_of_lock_gen` takes `Bx`, at
  `Bx := AAStmtProvisional.Bad6AA`, discharged by `runHypF6AA_not_bad6AA`.
* `hBL`: the block lock at `Rq6AA` (also at `AdAA`/`Bad6AA`). It comes from
  `blockLockF6F_of_parts` and a `StepParts6F` at those parameters (the class wrappers, the malloc
  arm, the readers, and `AdCarry`).

`equiv_F6F_aa_of_parts` is the same with `hBL` from `StepParts6F … Rq6AA` through
`blockLockF6F_of_parts`.
-/

namespace Equiv.Whole.GlueF6AA

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Corr (CorrP CorrWith FnWit)
open Equiv.Fragment (InF6)
open Equiv.Whole.F6 (Reach6)
open Equiv.Whole.F6FullAA (RunHypF6AA equiv_F6F_aa_stmt)
open Equiv.Whole.F6OracleAA (Rq6AA oracleOf6AA)
open Equiv.Whole.GlueF6GeneralAssembly
open Equiv.Bridge (PtrMap)

/-- **The AA glue at one program** (rule 6's per-program form): for a fixed `p`, `¬ Bad6` along
`p`'s run and the block lock at `Rq6AA` give `equiv_F6F_aa_stmt`'s conclusion at `p`.
`GlueF6Full.equiv_F6_of_lock_gen` at `RH := fun q => q = p ∧ RunHypF6AA q`, with the entry, oracle
and tick parts discharged as below. `equiv_F6F_aa_of_lock` is its instance at every `p`. -/
theorem equiv_F6F_aa_at (p : Equiv.Fragment.Prog)
    (hNB6 : ∀ F x, Reach6 p F x → ¬ Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F x)
    (hBL : ∀ ws m, CorrP p m → CorrWith ws (Equiv.Corr.lower p) m →
      Equiv.Whole.GlueF6.BlockLock6 p ws m true (Rq := Rq6AA)) :
    ∀ (ι : PtrMap) (m : LLVM2Lean.IR.Module) (file : String),
      InF6 p → CorrP p m → FileOk file → GlueF3.ArgcFileOk m file → RunHypF6AA p →
      ∃ f args, startL m file = some (f, args) ∧
        ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f args (oracleOf6AA p m file))) :=
  fun ι m file hp hc hf ha hr =>
  let L : GeneralLeaves :=
    ⟨lRet6_leaf, back0_leaf, backA_leaf, noPad_leaf, noTail_leaf, null0_leaf, nullA_leaf⟩
  let hG := partsN L.lRet
  Equiv.Whole.GlueF6Full.equiv_F6_of_lock_gen (fun q => q = p ∧ RunHypF6AA q) oracleOf6AA
    (fun _ => Rq6AA) (Ad := fun _ => Equiv.Whole.RelF6.AddrAgreeNoArgv)
    (Ad0 := fun _ => Equiv.Whole.RelF6.AddrAgreeNoArgv)
    (Bx := fun p F => Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F)
    (fun _ => Equiv.Whole.RelF6.adCarry_default)
    (fun p m hp hc _ => Equiv.Whole.EntryF6Ptr.entry_of_F6p hG.vEntry p m hp hc)
    (fun p m hp hc hr => Equiv.Whole.GlueF6General.entryMain0F6_of_partsI hG p m hp hc hr.2.1.2.1.1
      (memF6InitMain0_of_leaves L p m hp hc (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc)))
    (fun p m file hp hc hr _ => Equiv.Whole.GlueF6General.entryArgcF6_of_partsI hG p m file hp hc
      hr.2.1.2.1.1
      (memF6InitArgc_of_leaves L p m hp hc (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc)))
    (by rintro q - ⟨rfl, -⟩; exact hNB6)
    (fun _ _ hr _ _ cv hx => Equiv.Whole.GlueF6Bx.not_excusedVG_of_runHypF6X hr.2.1 hx cv)
    (fun _ _ _ _ h => h)
    (fun _ m file hp _ hE =>
      Equiv.Whole.F6EntryF0.oracleFrom6_oracleOf6AA_F0 hp m file hE)
    (fun p m file hp hr => Equiv.Whole.F6OracleAA.libOk6StmtAA p m file hp hr.2.1.2.1.2)
    Equiv.Whole.GlueF6OracleParts.tickInit6Stmt Equiv.Whole.GlueF6OracleParts.tickSetup6Stmt
    (by rintro q ws m' - hc' hcw ⟨rfl, -⟩; exact (hBL ws m' hc' hcw).at _)
    ι p m file hp hc hf ha ⟨rfl, hr⟩

/-- **`equiv_F6F_aa` from the block lock at `Rq6AA`** (the AA skeleton). The entry, oracle and tick
parts are discharged (`equiv_F6F_aa_at` at every `p`); `hNB6` (until the glue takes `Bx`) and `hBL`
are the open premises. -/
theorem equiv_F6F_aa_of_lock
    (hNB6 : ∀ p, InF6 p → RunHypF6AA p → ∀ F x, Reach6 p F x →
      ¬ Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F x)
    (hBL : ∀ p ws m, InF6 p → CorrP p m → CorrWith ws (Equiv.Corr.lower p) m → RunHypF6AA p →
      Equiv.Whole.GlueF6.BlockLock6 p ws m true (Rq := Rq6AA)) :
    equiv_F6F_aa_stmt := by
  unfold equiv_F6F_aa_stmt
  intro ι p m file hp hc hf ha hr
  exact equiv_F6F_aa_at p (hNB6 p hp hr) (fun ws m hc hcw => hBL p ws m hp hc hcw hr)
    ι m file hp hc hf ha hr

/-- **`equiv_F6F_aa` from the step parts at `Rq6AA`**: `equiv_F6F_aa_of_lock` with the lock from
`GlueF6Full.blockLockF6F_of_parts`. -/
theorem equiv_F6F_aa_of_parts
    (hNB6 : ∀ p, InF6 p → RunHypF6AA p → ∀ F x, Reach6 p F x →
      ¬ Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F x)
    (hS : ∀ p ws m, InF6 p → CorrP p m → CorrWith ws (Equiv.Corr.lower p) m → RunHypF6AA p →
      Equiv.Whole.GlueF6Full.StepParts6F p ws m Rq6AA) :
    equiv_F6F_aa_stmt :=
  equiv_F6F_aa_of_lock hNB6 fun p ws m hp hc hcw hr =>
    Equiv.Whole.GlueF6Full.blockLockF6F_of_parts p ws m hcw (hS p ws m hp hc hcw hr)

/-! ## The route's `Ad`/`Bx`, without `hNB6`

`equiv_F6_of_lock_gen` (form A) at `Ad := AdAA (R p) relocK`, `Ad0 := Ad0AA (R p)`,
`Bx := Bad6AA`. `¬ Bad6AA` along the run is `runHypF6AA_not_bad6AA`, so `hNB6` is gone. The entry
statements at `Ad0AA` (the default ones plus the entry-map conjunct) are premises here.
`equiv_F6F_aa_at_AA` is on the headline path: `GlueF6AALeaves.equiv_F6F_aa_of_leaves` discharges
its premises at `R := RA p`. -/

open Equiv.Whole.GlueF6RqKeyExamples (Ad0AA hAd0_AA)

/-- **The AA glue at one program, for any run hypothesis `RH` that gives `RunHypF6X`**: the route reads
the run hypothesis only through `RunHypF6X (AddrAdmissibleAA p) p` (the `¬ Bad6AA` discharge, the
excused-step discharge and the oracle's library clause), so `RH` needs only the projection `hRH`.
`equiv_F6F_aa_at_AA` is it at `RunHypF6AA` (`hRH := And.left`), and the mallocs-only route uses it at
`RunHypF6AAM`. -/
theorem equiv_F6F_aa_at_RH (RH : Equiv.Fragment.Prog → Prop)
    (hRH : ∀ q, RH q → Equiv.Whole.F6.RunHypF6X (Equiv.Whole.F6FullAA.AddrAdmissibleAA q) q)
    (p : Equiv.Fragment.Prog) (R : N → Prop)
    (hE0 : ∀ m, CorrP p m → Equiv.Whole.GlueF6.EntryMain0F6 p m (Ad := Ad0AA R))
    (hEA : ∀ m file, CorrP p m → Equiv.Whole.GlueF6.EntryArgcF6 p m file (Ad := Ad0AA R))
    (hBL : ∀ ws m, CorrP p m → CorrWith ws (Equiv.Corr.lower p) m →
      Equiv.Whole.GlueF6.BlockLock6At p ws m (Equiv.Whole.F6EntryF0.F0 p) true (Rq := Rq6AA)
        (Ad := Equiv.Whole.RelF6.AdAA R Equiv.Whole.RelF6.Reloc.relocK)
        (Bx := fun F => Equiv.Whole.AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F)) :
    ∀ (ι : PtrMap) (m : LLVM2Lean.IR.Module) (file : String),
      InF6 p → CorrP p m → FileOk file → GlueF3.ArgcFileOk m file → RH p →
      ∃ f args, startL m file = some (f, args) ∧
        ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f args (oracleOf6AA p m file))) :=
  fun ι m file hp hc hf ha hr =>
  let L : GeneralLeaves :=
    ⟨lRet6_leaf, back0_leaf, backA_leaf, noPad_leaf, noTail_leaf, null0_leaf, nullA_leaf⟩
  let hG := partsN L.lRet
  Equiv.Whole.GlueF6Full.equiv_F6_of_lock_gen (fun q => q = p ∧ RH q) oracleOf6AA
    (fun _ => Rq6AA)
    (Ad := fun _ => Equiv.Whole.RelF6.AdAA R Equiv.Whole.RelF6.Reloc.relocK)
    (Ad0 := fun _ => Ad0AA R)
    (Bx := fun p F => Equiv.Whole.AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F)
    (fun _ => Equiv.Whole.RelF6.adCarry_AA R Equiv.Whole.RelF6.Reloc.relocK)
    (fun p m hp hc _ => Equiv.Whole.EntryF6Ptr.entry_of_F6p hG.vEntry p m hp hc)
    (by rintro q m' - hc' ⟨rfl, -⟩; exact hE0 m' hc')
    (by rintro q m' file' - hc' ⟨rfl, -⟩ -; exact hEA m' file' hc')
    (fun q _ hr _ _ hx => Equiv.Whole.AAStmtProvisional.runHypF6X_not_bad6AA (hRH q hr.2) hx)
    (fun q _ hr _ _ cv hx => Equiv.Whole.GlueF6Bx.not_excusedVG_of_runHypF6X (hRH q hr.2) hx cv)
    (fun _ _ => hAd0_AA R Equiv.Whole.RelF6.Reloc.relocK)
    (fun _ m file hp _ hE => Equiv.Whole.F6EntryF0.oracleFrom6_oracleOf6AA_F0 hp m file hE)
    (fun q m file hp hr => Equiv.Whole.F6OracleAA.libOk6StmtAA q m file hp (hRH q hr.2).2.1.2)
    Equiv.Whole.GlueF6OracleParts.tickInit6Stmt Equiv.Whole.GlueF6OracleParts.tickSetup6Stmt
    (by rintro q ws m' - hc' hcw ⟨rfl, -⟩; exact hBL ws m' hc' hcw)
    ι p m file hp hc hf ha ⟨rfl, hr⟩

/-- **The AA glue at one program, at the route's parameters** (row 5): no `hNB6`.
`equiv_F6F_aa_at_RH` at `RunHypF6AA`. -/
theorem equiv_F6F_aa_at_AA (p : Equiv.Fragment.Prog) (R : N → Prop)
    (hE0 : ∀ m, CorrP p m → Equiv.Whole.GlueF6.EntryMain0F6 p m (Ad := Ad0AA R))
    (hEA : ∀ m file, CorrP p m → Equiv.Whole.GlueF6.EntryArgcF6 p m file (Ad := Ad0AA R))
    (hBL : ∀ ws m, CorrP p m → CorrWith ws (Equiv.Corr.lower p) m →
      Equiv.Whole.GlueF6.BlockLock6At p ws m (Equiv.Whole.F6EntryF0.F0 p) true (Rq := Rq6AA)
        (Ad := Equiv.Whole.RelF6.AdAA R Equiv.Whole.RelF6.Reloc.relocK)
        (Bx := fun F => Equiv.Whole.AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F)) :
    ∀ (ι : PtrMap) (m : LLVM2Lean.IR.Module) (file : String),
      InF6 p → CorrP p m → FileOk file → GlueF3.ArgcFileOk m file → RunHypF6AA p →
      ∃ f args, startL m file = some (f, args) ∧
        ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f args (oracleOf6AA p m file))) :=
  equiv_F6F_aa_at_RH RunHypF6AA (fun _ h => h.1) p R hE0 hEA hBL

/-- **`equiv_F6F_aa` from the step parts at the route's parameters** (no `hNB6`):
`GlueF6Full.equiv_F6_of_parts_gen` at `RH := RunHypF6AA`, with the relocated set `R p` per
program, the entry statements at `Ad0AA (R p)` and `StepParts6FAt` at the chosen entry's
table `F6EntryF0.F0 p`, at `Rq6AA` / `AdAA (R p) relocK` / `Bad6AA`, via
`stepParts6F_AA_at`. -/
theorem equiv_F6F_aa_of_parts_AA (R : Equiv.Fragment.Prog → N → Prop)
    (hE0 : ∀ p m, InF6 p → CorrP p m → RunHypF6AA p →
      Equiv.Whole.GlueF6.EntryMain0F6 p m (Ad := Ad0AA (R p)))
    (hEA : ∀ p m file, InF6 p → CorrP p m → RunHypF6AA p →
      Equiv.Whole.GlueF6.EntryArgcF6 p m file (Ad := Ad0AA (R p)))
    (hS : ∀ p ws m, InF6 p → CorrP p m → CorrWith ws (Equiv.Corr.lower p) m → RunHypF6AA p →
      Equiv.Whole.GlueF6Full.StepParts6FAt p ws m (Equiv.Whole.F6EntryF0.F0 p) Rq6AA
        (Equiv.Whole.RelF6.AdAA (R p) Equiv.Whole.RelF6.Reloc.relocK)
        (fun F => Equiv.Whole.AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F)) :
    equiv_F6F_aa_stmt := by
  unfold equiv_F6F_aa_stmt
  let L : GeneralLeaves :=
    ⟨lRet6_leaf, back0_leaf, backA_leaf, noPad_leaf, noTail_leaf, null0_leaf, nullA_leaf⟩
  let hG := partsN L.lRet
  exact Equiv.Whole.GlueF6Full.equiv_F6_of_parts_gen RunHypF6AA oracleOf6AA (fun _ => Rq6AA)
    (Ad := fun p => Equiv.Whole.RelF6.AdAA (R p) Equiv.Whole.RelF6.Reloc.relocK)
    (Ad0 := fun p => Ad0AA (R p))
    (Bx := fun p F => Equiv.Whole.AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F)
    (fun p => Equiv.Whole.RelF6.adCarry_AA (R p) Equiv.Whole.RelF6.Reloc.relocK)
    (fun p m hp hc _ => Equiv.Whole.EntryF6Ptr.entry_of_F6p hG.vEntry p m hp hc)
    hE0 (fun p m file hp hc hr _ => hEA p m file hp hc hr)
    (fun _ _ hr _ _ hx => Equiv.Whole.AAStmtProvisional.runHypF6AA_not_bad6AA hr hx)
    (fun _ _ hr _ _ cv hx => Equiv.Whole.GlueF6Bx.not_excusedVG_of_runHypF6X hr.1 hx cv)
    (fun p _ => hAd0_AA (R p) Equiv.Whole.RelF6.Reloc.relocK)
    (fun _ m file hp _ hE => Equiv.Whole.F6EntryF0.oracleFrom6_oracleOf6AA_F0 hp m file hE)
    (fun p m file hp hr => Equiv.Whole.F6OracleAA.libOk6StmtAA p m file hp hr.1.2.1.2)
    Equiv.Whole.GlueF6OracleParts.tickInit6Stmt Equiv.Whole.GlueF6OracleParts.tickSetup6Stmt hS

end Equiv.Whole.GlueF6AA
