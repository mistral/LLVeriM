import Equiv.Whole.F6FullAA

/-!
# `NoRelocObs` at the run's relocated `malloc` blocks

`F6FullAA.NoRelocObs` forbids reading the address of a `RelocAid` allocation: one logged with
alignment `GlueF4.mallocAlign` at a base `8 mod 16`. The log cannot tell a `malloc` block from an
`alloca` with declared alignment 8, so `RelocAid` also holds of such an `alloca`, which
`oracleOf6AA` never moves (the widening in `F6FullAA`'s module docstring). Its cost is 51 target
rows (35 ret / 16 poison, counted against the malloc-only premise b1) and three suite rows that
agree but are rejected (`alloca8_mis16`, `exact_cascade`, `exact_cascade_nomalloc`).

This file narrows the set by **run history**:

* `MallocMade p F aid`: `aid` is the next allocation id at a reached `malloc` head of `p`'s run in
  F6's machine at table `F` (`Reach6 p F y`, `GlueF4.headMalloc y`, and
  `next_provenance y.st.1.state_provenance = aid`). Vellvm's `malloc` takes exactly that id.
* `MallocAid p F x aid`: `RelocAid x aid ∧ MallocMade p F aid`, i.e. a relocated allocation at `x`
  that the run produced at a `malloc`.
* `NoRelocObsM p` and `RunHypF6AAM p`: `NoRelocObs` and `RunHypF6AA` with `MallocAid` in place of
  `RelocAid`; `equiv_F6F_aam_stmt` is `equiv_F6F_aa_stmt` at `RunHypF6AAM`, the same conclusion
  (`Agree (RetRel ι) oV (ObsL …)` at `oracleOf6AA`).

`MallocAid ⊆ RelocAid` at every position (`mallocAid_relocAid`), so `NoRelocObs p → NoRelocObsM p`
(`noRelocObsM_of`) and `RunHypF6AA p → RunHypF6AAM p` (`runHypF6AAM_of_AA`): the new hypothesis is
weaker and `equiv_F6F_aam_stmt` is the stronger theorem (`equiv_F6F_aa_stmt_of_aam`).

Axioms: every declaration here uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Equiv.Bridge (PtrMap)
open Equiv.Corr (CorrP)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6 (Reach6 RunHypF6X)
open Equiv.Whole.F6OracleAA (oracleOf6AA)
open Equiv.Whole.F6FullAA (RelocAid BadAddrObsAA NoRelocObs RunHypF6AA AddrAdmissibleAA
  equiv_F6F_aa_stmt)

open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.F6FullAAM

/-! ## The set -/

/-- **An id the run produced at a `malloc`**: `aid` is the next allocation id at a reached `malloc`
head of `p`'s run at table `F`. `Reach6 p F y` ranges over every entry at `F`, so this is the union
over `F`'s runs, and `y` may come after the observation. For an InF6 `p` any two
reached positions at one `F` lie on one run (`RelocTestAA.reach6_cmp`), and a reached `malloc` head's
id is not one that an `alloca` or a defined call takes (`mallocMade_not_alloca` /
`mallocMade_not_call`, module `F6FullAAMReloc`). That the id is the one `RelocAid` reads in `x.log`
is `relocR_mallocMade` / `mallocAid_relocR` there. -/
def MallocMade (p : Equiv.Fragment.Prog) (F : FTab) (aid : N) : Prop :=
  ∃ y : VPos, Reach6 p F y ∧ (GlueF4.headMalloc y).isSome = true ∧
    Vellvm.Semantics.Interfaces.Provenance.next_provenance y.st.1.state_provenance = aid

/-- **A relocated `malloc` allocation at `x`**: a `RelocAid` at `x` that the run produced at a
reached `malloc` head. -/
def MallocAid (p : Equiv.Fragment.Prog) (F : FTab) (x : VPos) (aid : N) : Prop :=
  RelocAid x aid ∧ MallocMade p F aid

/-- `MallocAid ⊆ RelocAid`. -/
theorem mallocAid_relocAid {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {aid : N}
    (h : MallocAid p F x aid) : RelocAid x aid :=
  h.1

/-- A `RelocAid` that the run produced at a `malloc` is a `MallocAid`. -/
theorem mallocAid_of {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {aid : N}
    (hr : RelocAid x aid) (hm : MallocMade p F aid) : MallocAid p F x aid :=
  ⟨hr, hm⟩

/-- **The guarded link at `MallocAid`**: for any set `R` of ids the run produced at a `malloc`, an
`R` id that is logged and `RelocAid` at `x` is `MallocAid` at `x`. -/
theorem mallocAid_of_sub {p : Equiv.Fragment.Prog} {F : FTab} {R : N → Prop}
    (hR : ∀ aid, R aid → MallocMade p F aid) {x : VPos} {aid : N} (ha : R aid)
    (hr : RelocAid x aid) : MallocAid p F x aid :=
  ⟨hr, hR aid ha⟩

/-! ## The new conjunct and the run hypotheses -/

/-- **NoRelocObsM**: no reached position reads the address of a relocated `malloc` allocation. -/
def NoRelocObsM (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach6 p F x → ¬ BadAddrObsAA (MallocAid p F x) F x

/-- **F6's run hypotheses, relocating form at `MallocAid`**: `RunHypF6AA`'s text with
`NoRelocObsM` for `NoRelocObs`. -/
def RunHypF6AAM (p : Equiv.Fragment.Prog) : Prop :=
  RunHypF6X (AddrAdmissibleAA p) p ∧ NoRelocObsM p

/-- **`NoRelocObs` gives `NoRelocObsM`** (`MallocAid ⊆ RelocAid`, `AASink.badAddrObs_mono`). -/
theorem noRelocObsM_of {p : Equiv.Fragment.Prog} (h : NoRelocObs p) : NoRelocObsM p :=
  fun F x hR hB => h F x hR (AASink.badAddrObs_mono (fun _ => mallocAid_relocAid) hB)

/-- **`RunHypF6AA` gives `RunHypF6AAM`**: the new hypothesis is weaker. -/
theorem runHypF6AAM_of_AA {p : Equiv.Fragment.Prog} (h : RunHypF6AA p) : RunHypF6AAM p :=
  ⟨h.1, noRelocObsM_of h.2⟩

/-- `RunHypF6AAM`'s first conjunct is `RunHypF6AA`'s. -/
theorem runHypF6AAM_runHypF6X {p : Equiv.Fragment.Prog} (h : RunHypF6AAM p) :
    RunHypF6X (AddrAdmissibleAA p) p :=
  h.1

/-- **`NoRelocObsM` at a position**: the head of a reached `x` reads no address of a `RelocAid` the
run produced at a `malloc`. -/
theorem not_bad_of {p : Equiv.Fragment.Prog} (h : NoRelocObsM p) {F : FTab} {x : VPos}
    (hR : Reach6 p F x) : ¬ BadAddrObsAA (MallocAid p F x) F x :=
  h F x hR

/-- **A set inside `MallocAid` at `x`** has no sink at a reached `x` under `NoRelocObsM`. This is the
form the readers consume: `R` is the proof side's relocated set and `hRL` its link at `x`. -/
theorem not_bad_sub {p : Equiv.Fragment.Prog} (h : NoRelocObsM p) {F : FTab} {x : VPos}
    (hR : Reach6 p F x) {R : N → Prop} (hRL : ∀ aid, R aid → MallocAid p F x aid) :
    ¬ BadAddrObsAA R F x :=
  fun hB => h F x hR (AASink.badAddrObs_mono hRL hB)

/-! ## The statement -/

/-- **The statement of `equiv_F6F` with D-0039's heap arm replaced, at `MallocAid`**:
`F6FullAA.equiv_F6F_aa_stmt`'s text with
`RunHypF6AAM p` for `RunHypF6AA p`. The conclusion is the same: `Agree (RetRel ι)` at
`oracleOf6AA`. A `Prop`; nothing assumes it. -/
def equiv_F6F_aam_stmt : Prop :=
  ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
    Equiv.Fragment.InF6 p → CorrP p m → FileOk file → GlueF3.ArgcFileOk m file → RunHypF6AAM p →
    ∃ f args, startL m file = some (f, args) ∧
      ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f args (oracleOf6AA p m file)))

/-- **The `MallocAid` statement is the stronger one**: it gives `equiv_F6F_aa_stmt`. -/
theorem equiv_F6F_aa_stmt_of_aam (h : equiv_F6F_aam_stmt) : equiv_F6F_aa_stmt :=
  fun ι p m file h1 h2 h3 h4 h5 => h ι p m file h1 h2 h3 h4 (runHypF6AAM_of_AA h5)

/-- `equiv_F6F_aam_stmt` gives E3 at every pair it covers. -/
theorem equiv_F6F_aam_stmt.E3 (h : equiv_F6F_aam_stmt) {ι : PtrMap} {p : Equiv.Fragment.Prog}
    {m : LLVM2Lean.IR.Module} {file : String} (h1 : Equiv.Fragment.InF6 p)
    (h3 : CorrP p m) (h4 : FileOk file)
    (h5 : GlueF3.ArgcFileOk m file) (h6 : RunHypF6AAM p) : E3 ι p m file :=
  let ⟨f, a, hs, oV, hV, hA⟩ := h ι p m file h1 h3 h4 h5 h6
  ⟨f, a, hs, oV, hV, _, hA⟩

end Equiv.Whole.F6FullAAM
