import Equiv.Whole.GlueF6AA
import Equiv.Whole.GlueF6FullPartsAA
import Equiv.Whole.GlueF6EntryAA
import Equiv.Whole.AALinksF0Free
import Equiv.Whole.AALinksF0Load
import Equiv.Whole.AARelocLinkHeadRelocR
import Equiv.Whole.AALinksF0Puts
import Equiv.Whole.PutsArgSingleF6

/-!
# `equiv_F6F_aa` from its open leaves

`AALeaves p` has one field per open leaf premise of the relocation route.
`equiv_F6F_aa_of_leaves` proves `equiv_F6F_aa_stmt`'s
conclusion at one program from `InF6 p`, `RunHypF6AA p` and `AALeaves p` only. Each leaf's
field is deleted and its producer is called in the proof, so the number of fields is the number of
open leaves.

**The seam**: the table is the chosen entry's, `F6EntryF0.F0 p`, and
the relocated set is `RA p := RelocTestAA.relocR p (F0 p)`. `Ad`/`Ad0` are indexed by `p` only.

**Discharged here:**
* `hRc` and `hnR`: `RelocTestAA.relocTest_relocR`
  and `RelocTestAA.relocR_not_alloca`, inside `stepParts6F_AA_relocR_at` at `F0 p`;
* `hEH`: `AARelocSink.relocLinkHead_relocR_F0 hp` as `hRL` of
  `stepParts6F_AA_relocR_at`, which derives `ExemptHeadOpd` by `exemptHeadOpd_AA`;
* `hPutchar`: `CallLibF6.callPutchar6_rq` at `{Bx}`;
* `hE0`/`hEA`: `GlueF6EntryAA.entryMain0F6_AA` / `entryArgcF6_AA`;
* `hFHR`:
  `AALinksF0Load.loadFragHead_RA_of_runHyp`, the load's `R` half from `relocLogged_F0`, `RNotGlobal`
  and `NoRelocObs`;
* `hZR`: `AALinksF0Free.hZR_F0_bad`, the `free`
  arm's `R` half from `NoRelocObs`, `relocLogged_F0` and `relocR_notGlobal_F0` through
  `AARelocObsLogged.freeLinkHead_of_closed`;
* `RelocMappedRun.relocLogged_F0`, the
  input of the link producers; it subsumes `HeapLogAlign`;
* the step parts: `GlueF6FullPartsAA.stepParts6F_AA_relocR_at` at `F0 p`, then
  `GlueF6Full.blockLock6At_of_partsAt`;
* the glue: `GlueF6AA.equiv_F6F_aa_at_AA` (`equiv_F6_of_lock_gen` at
  `Ad := AdAA (RA p) relocK`, `Ad0 := Ad0AA (RA p)`, `Bx := Bad6AA`, `hO` at the chosen entry).

* `hPuts`: `AALinksF0Puts.hPuts_F0 hp hr hsg`, from `relocLogged_F0`,
  `RNotGlobal` (`relocR_notGlobal_F0`) and the observed-id-logged lemmas.

* `hsg`, `hPuts_F0`'s premise: `PutsArgSingleF6.putsArgSingle hp`
  (`aaLeaves_of_inF6`).

No leaf is open: `equiv_F6F_aa : equiv_F6F_aa_stmt` is proved, with no named hypothesis beyond the
statement's own `InF6` and `RunHypF6AA`.

`equiv_F6F_aa_of_leaves_all` is the headline `equiv_F6F_aa_stmt` from `AALeaves` at every admitted
program, and `equiv_F6F_aa` is the headline itself, with `aaLeaves_of_inF6`.

`aaLeaves_ret1` meets every field on `ret1.ll` (vacuous there: no reached position has code).
The discharged premises are not vacuous on a relocating program:
`GlueF6FullPartsAA.not_hRc_empty_heap_gap`
and `not_exemptHead_heap_gap` (`heap_gap.ll`), `RelocTestAA.Examples.heap_gap_relocR`. `heap_gap.ll`
is not `RunHypF6AA` (`GlueF6BxAA.not_runHypF6AA_heap_gap`), so the owed relocating instance is on
`witness_ret.ll` (`witness_ret_aa_of`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.GlueF6AALeaves

open LLVM2Lean.IR (Module)
open Equiv.Corr (CorrP CorrWith FnWit)
open Equiv.Fragment (InF6)
open Equiv.Whole.F6 (Reach6)
open Equiv.Whole.F6FullAA (RunHypF6AA equiv_F6F_aa_stmt)
open Equiv.Whole.F6OracleAA (Rq6AA oracleOf6AA)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.RelF6 (AdAA ArgvAid)
open Equiv.Whole.RelF6.Reloc (relocK)
open Equiv.Whole.AAStmtProvisional (Bad6AA)
open Equiv.Whole.GlueF6RqKeyExamples (Ad0AA)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **The leaves** at `F := F6EntryF0.F0 p` and `R := RA p`. Every leaf is proved: `hsg` is
`aaLeaves_of_inF6` below, so `AALeaves p` holds at every `InF6` program and the headline
`equiv_F6F_aa` has no named hypothesis beyond `InF6` and `RunHypF6AA`. The structure has zero open
fields. -/
structure AALeaves (p : Equiv.Fragment.Prog) : Prop where
  /-- Under `puts` at the route's parameters: the `puts` operand has a single
  provenance at every reached `puts` head (`∃ aid, sp.2 = some [aid]`). Proved by
  `PutsArgSingleF6.putsArgSingle hp` on the `puts`-callee binder. Consumer:
  `AALinksF0Puts.hPuts_F0` through `AARelocObsLogged.relocLinkPuts_of_closed`. -/
  hsg : Equiv.Whole.AARelocObsLogged.PutsArgSingle p (Equiv.Whole.F6EntryF0.F0 p)

/-- **Every leaf is proved**: `AALeaves p` at every `InF6` program, with `hsg` proved. -/
theorem aaLeaves_of_inF6 {p : Equiv.Fragment.Prog} (hp : InF6 p) : AALeaves p :=
  ⟨Equiv.Whole.PutsArgSingleF6.putsArgSingle hp⟩

/-- **`equiv_F6F_aa` at one program from its leaves**: `equiv_F6F_aa_stmt`'s conclusion at `p`, from
`InF6 p`, `RunHypF6AA p` and `AALeaves p` only. -/
theorem equiv_F6F_aa_of_leaves (p : Equiv.Fragment.Prog) (hp : InF6 p) (hr : RunHypF6AA p)
    (hL : AALeaves p) :
    ∀ (ι : Equiv.Bridge.PtrMap) (m : Module) (file : String),
      CorrP p m → Equiv.Whole.FileOk file → Equiv.Whole.GlueF3.ArgcFileOk m file →
      ∃ f args, Equiv.Whole.startL m file = some (f, args) ∧
        ∃ oV, Equiv.ObsV (Equiv.Whole.runV p) oV ∧
          Equiv.Agree (Equiv.Whole.RetRel ι) oV
            (Equiv.ObsL (Equiv.Whole.runL m f args (oracleOf6AA p m file))) :=
  fun ι m file hc hf ha =>
  Equiv.Whole.GlueF6AA.equiv_F6F_aa_at_AA p (RA p)
    (fun m' hc' => Equiv.Whole.GlueF6EntryAA.entryMain0F6_AA p m' hp hc' hr)
    (fun m' file' hc' => Equiv.Whole.GlueF6EntryAA.entryArgcF6_AA p m' file' hp hc' hr)
    (fun ws m' hc' hC => Equiv.Whole.GlueF6Full.blockLock6At_of_partsAt p ws m' hC
      (Equiv.Whole.GlueF6FullPartsAA.stepParts6F_AA_relocR_at hp hc' hC hr
        (Equiv.Whole.F6EntryF0.F0 p) (Equiv.Whole.AARelocSink.relocLinkHead_relocR_F0 hp)
        (Equiv.Whole.AALinksF0Load.loadFragHead_RA_of_runHyp hp hr)
        (Equiv.Whole.AALinksF0Free.hZR_F0_bad hp hr)
        (Equiv.Whole.AALinksF0Puts.hPuts_F0 hp hr hL.hsg ws m' hc' hC)
        (fun genv o => Equiv.Whole.CallLibF6.callPutchar6_rq p ws m' _ genv o hC hp
          Equiv.Whole.F6OracleAA.rqStd_rq6AA)))
    ι m file hp hc hf ha hr

/-- **The headline from the leaves**: `equiv_F6F_aa_stmt` if every admitted program has its leaves. -/
theorem equiv_F6F_aa_of_leaves_all (hL : ∀ p, InF6 p → RunHypF6AA p → AALeaves p) :
    equiv_F6F_aa_stmt :=
  fun ι p m file hp hc hf ha hr => equiv_F6F_aa_of_leaves p hp hr (hL p hp hr) ι m file hc hf ha

/-- **`equiv_F6F_aa`, the AA headline**: `equiv_F6F_aa_stmt`, with no hypothesis. At every program,
`InF6 p`, `CorrP p m`, `FileOk file`, `ArgcFileOk m file` and `RunHypF6AA p` (the statement's own
premises) give agreement of Vellvm's run with LLVM2Lean's under the relocating oracle `oracleOf6AA`.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F6F_aa : equiv_F6F_aa_stmt :=
  equiv_F6F_aa_of_leaves_all fun _ hp _ => aaLeaves_of_inF6 hp

/-! ## Rule 6 -/

open Equiv.Whole.ExamplesRunF1 (ret1P)
open Equiv.Whole.GlueF6AAExamples (code_nil_r1)

/-- `ret1.ll` relocates nothing: no reached position of its run is a `malloc` head. -/
theorem ra_ret1_empty (aid : N) : ¬ RA ret1P aid := fun ⟨_, hy, hm, _⟩ => by
  simp [Equiv.Whole.GlueF4.headMalloc, code_nil_r1 hy] at hm

/-- **Instance (rule 6)**: `ret1.ll`'s leaves, with no premise: `hsg` is
`AALinksF0Puts.putsArgSingle_ret1` (vacuous: empty code at every reached position). -/
theorem aaLeaves_ret1 : AALeaves ret1P where
  hsg := Equiv.Whole.AALinksF0Puts.putsArgSingle_ret1

end Equiv.Whole.GlueF6AALeaves
