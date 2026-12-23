import Equiv.Whole.F6

/-!
# The full-F6 statement of record `equiv_F6F_stmt`

An `inbounds` `getelementptr` off a **wildcard** base (Vellvm provenance `none`, an `inttoptr` result)
at a nonzero address is D-0007's cause ("`inbounds` is checked only for a null base", a V-deviation)
at a new base kind, D-0007 case B. The full-F6 theorem has the exclusion that removes these programs:
the clause `BadInboundsWild`.

**Clause 7 of `F6.RunHypF6`**. `BadInboundsWild`/`NoInboundsWild`
live in `F6` (`F6.lean`), and `F6.RunHypF6` is
`RunHypF6₇ ∧ NoInboundsWild` (`F6.runHypF6_iff`; `RunHypF6₇` is the seven-conjunct text).
The proved F6a discharge
`F6FullNoInbF6aEntry.noInboundsWild_of_F6a_proof : InF6a p → CorrP p m → NoInboundsWild p`
has no `RunHypF6`/`RunHypF6₇` premise, so is not circular. The F6a headline over `RunHypF6₇`
holds (`HeadlineF6NoInb.equiv_F6a_run7`). On F6a the clause is a theorem; on full F6 (with
`inttoptr`) it is an assumption, the D-0007 case B exclusion.

**Absent here** are the wrapper `RunHypF6F := RunHypF6 ∧ NoInboundsWild`
and this file's own copies of `BadInboundsWild`/`NoInboundsWild`. With the fold, `RunHypF6F` would
hold clause 7 twice. Users take `RunHypF6` and read clause 7 with `noInboundsWild_of_runHypF6`.
`equiv_F6F_stmt` is `F6.equiv_F6_stmt` with the same text (`equiv_F6F_iff`, `Iff.rfl`); it is the
full-F6 statement of record.

**Coarse on purpose**, like `BadWild` (F6's open point 3): every nonzero wildcard `inbounds` gep
with not-all-zero indices is excluded, including one whose LLVM2Lean contributor happens to keep
it in bounds (`D-0007-wild-live-inb.ll`, `prv_gep_inbounds_sole`).

Rule 6: `F6NoInbExamples` (Vellvm's value at the mutation, the position-level mutation, and
controls: address 0, flagless, a single-aid base and all-zero indices), against `F6.BadInboundsWild`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (PtrMap)
open Equiv.Corr (CorrP)
open Equiv.Whole.F6 (RunHypF6 NoInboundsWild oracleOf6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.F6Full

/-- **Clause 7 of `RunHypF6`, read off** (`F6.NoInboundsWild`): the projection corresponding to
`RunHypF6F p`'s `.2`. -/
theorem noInboundsWild_of_runHypF6 {p : Equiv.Fragment.Prog} (h : RunHypF6 p) : NoInboundsWild p :=
  ((F6.runHypF6_iff p).1 h).2

/-- **The statement of `equiv_F6` over full F6** (with `inttoptr`), the full-F6 statement of record.
Its run hypotheses are `F6.RunHypF6`, which has carried clause 7 (`NoInboundsWild`) since the fold;
the text is `F6.equiv_F6_stmt`'s (`equiv_F6F_iff`). A `Prop`; nothing assumes it. -/
def equiv_F6F_stmt : Prop :=
  ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
    Equiv.Fragment.InF6 p → CorrP p m → FileOk file →
    GlueF3.ArgcFileOk m file → RunHypF6 p →
    ∃ f args, startL m file = some (f, args) ∧
      ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f args (oracleOf6 p m file)))

/-- **`equiv_F6F_stmt` is `F6.equiv_F6_stmt`**, by `Iff.rfl`: the two texts are the same. -/
theorem equiv_F6F_iff : equiv_F6F_stmt ↔ F6.equiv_F6_stmt := Iff.rfl

/-- `equiv_F6_stmt` gives `equiv_F6F_stmt` (kept for its users; now `equiv_F6F_iff.2`). -/
theorem equiv_F6F_of_F6 (h : F6.equiv_F6_stmt) : equiv_F6F_stmt := h

/-- `equiv_F6F_stmt` gives E3 at every pair it covers. -/
theorem equiv_F6F_stmt.E3 (h : equiv_F6F_stmt) {ι : PtrMap} {p : Equiv.Fragment.Prog}
    {m : LLVM2Lean.IR.Module} {file : String} (h1 : Equiv.Fragment.InF6 p)
    (h3 : CorrP p m) (h4 : FileOk file)
    (h5 : GlueF3.ArgcFileOk m file) (h6 : RunHypF6 p) : E3 ι p m file :=
  let ⟨f, a, hs, oV, hV, hA⟩ := h ι p m file h1 h3 h4 h5 h6
  ⟨f, a, hs, oV, hV, _, hA⟩

end Equiv.Whole.F6Full
