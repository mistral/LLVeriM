import Equiv.Whole.F6CorpusRun
import Equiv.Whole.F6Mutations
import Equiv.Whole.GlueF6FullErrAt

/-!
# `wild_next.ll`, the NoWildAccess witness

`wild_next.ll` (rule-6 mutation of clause 3 of `RunHypF6`,
`NoWildAccess`; D-0038 with small values): `%a = ptrtoint ptr @g4`, `%b = add %a, 4`,
`%p = inttoptr %b`, an 8-byte `load i64` through `%p` (align 1), `lshr 32`, `trunc`, `ret`.

* **Vellvm** (`F6Corpus.obs_wild_next`): returns `i32 7`. `%p` has wildcard provenance, and the
  load reads `@g4`'s high half and `@g5`'s low half.
* **LLVM2Lean** (`LErrAll`): `%p` is `.noprov (addr @g4 + 4)` resolved to `@g4`'s block; the load
  of 8 bytes at offset 4 of that 8-byte block fails `Mem.check`'s bounds clause ("out-of-bounds
  access", `D0038.prog_why` at `Orc.zero`), and an earlier step can only end the run in another
  error. The run ends in an error, never in `ret`, at every oracle.
* **`GlueF6FullErrAt.not_E3_of_err_at`**: a Vellvm `ret` against an LLVM2Lean run that
  ends in an error at every oracle refutes E3.

`LErrAll`, the all-oracle LLVM2Lean walk, is stated here; `noWildAccess_witness_of` is the witness
from it. The premise failure is `F6Mutations.not_noWildAccess_wild_next`.
-/

open LLVM2Lean FVM LLVM2Lean.IR Equiv Equiv.Whole Equiv.Sim.L
open Equiv.Bridge (PtrMap)

namespace Equiv.Whole.GlueF6FullWildNext
open Equiv.Whole.F6Corpus (wild_nextM wild_nextP)

/-- **LLVM2Lean's run of `wild_next.ll` ends in an error at every oracle** (the `load i64`'s
out-of-bounds UB, or an earlier error). -/
def LErrAll : Prop := ∀ o, ∃ l e s, runL wild_nextM 0 (pure []) o = .ret l (.error e, s)

/-- **E3 fails on `wild_next.ll`**, from `LErrAll`. -/
theorem not_E3_of (hL : LErrAll) (ι : PtrMap) : ¬ E3 ι wild_nextP wild_nextM "wild_next.ll" :=
  GlueF6FullErrAt.not_E3_of_err_at Equiv.Whole.F6Corpus.start_wild_next
    Equiv.Whole.F6Corpus.obs_wild_next ⟨_, rfl⟩ hL

/-! ## The rule-6 witness for `RunHypF6`'s clause `NoWildAccess` -/

section Witness
open Equiv.Corr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Full Equiv.Whole.GlueF6FullExamples
open Equiv.Whole.F6Corpus (inF6_wild_next corrP_wild_next)

theorem fileOk_wn : FileOk "wild_next.ll" := by unfold FileOk; decide +kernel

theorem argcFileOk_wn : GlueF3.ArgcFileOk wild_nextM "wild_next.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := wild_nextM.funcs[0]) _ (by decide +kernel) (by rfl)
    (by rfl)

/-- `RunHypF6` fails on `wild_next.ll` through its clause 3, `NoWildAccess`. -/
theorem not_runHypF6_wn : ¬ RunHypF6 wild_nextP :=
  fun h => F6Mutations.not_noWildAccess_wild_next h.2.2.2.1

/-- **Witness for `RunHypF6`, clause `NoWildAccess`** (`wild_next.ll`), from `LErrAll`: every
other premise of `equiv_F6F_stmt` holds, `RunHypF6` fails (clause 3), and so does the conclusion
(Vellvm's `ret 7` against LLVM2Lean's error at every oracle). Of `RunHypF6`'s other clauses, none
is established here. -/
theorem noWildAccess_witness_of (hL : LErrAll) (ι : PtrMap) :
    Equiv.Fragment.InF6 wild_nextP ∧ CorrP wild_nextP wild_nextM ∧
      FileOk "wild_next.ll" ∧ GlueF3.ArgcFileOk wild_nextM "wild_next.ll" ∧
      ¬ NoWildAccess wild_nextP ∧ ¬ RunHypF6 wild_nextP ∧
      ¬ ConclF6F ι wild_nextP wild_nextM "wild_next.ll" :=
  ⟨inF6_wild_next, corrP_wild_next, fileOk_wn, argcFileOk_wn,
    F6Mutations.not_noWildAccess_wild_next, not_runHypF6_wn, not_concl_of_not_E3 (not_E3_of hL ι)⟩

end Witness

end Equiv.Whole.GlueF6FullWildNext
