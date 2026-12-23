import Equiv.Whole.GlueF6FullAggFragL
import Equiv.Whole.GlueF6FullAggFragReach

/-!
# `agg_fragbits.ll`, a NoPtrMix witness (D-0059)

`differences/D-0059.ll`: `%x = alloca
i32`, `%d = alloca ptr`, `store ptr %x, %d`, `store i32 0` at `%d + 4`, then a `{ptr}` load from
`%d`, whose bytes are `&x`'s fragments 0-3 followed by 4 zero bytes; `extractvalue 0`, `icmp eq
null`, `zext`, `ret`.

* **Vellvm** (`GlueF6FullAggFragCorpus.obs_agg_fragbits`): returns `i32 0`. The mixed bytes decode
  to a `nil_prov` pointer at a non-null address.
* **LLVM2Lean** (`GlueF6FullAggFragL.lErrAll`): the `{ptr}` load is refused with `Mem.addrRead`
  (`loadHidesAddr` → `leafHidesAddr`'s `.ptr` arm), which reads the bytes only; the run ends in an
  error at every oracle.
* **`GlueF6FullAggFragL.not_E3`** refutes E3 from these two, by
  `GlueF6FullErrAt.not_E3_of_err_at`.
* **The premise failure** (`GlueF6FullAggFragReach.not_noPtrMix_agg_fragbits`): the load is
  reached under `Reach6` and is a `BadFragPtrLoad` (arm 1 of `NoPtrMix`, RunHypF6 clause 6).

`noPtrMix_witness` is the rule-6 witness: every other premise of `equiv_F6F_stmt` holds,
`RunHypF6` fails through clause 6, and so does the conclusion. It is unconditional.
-/

open LLVM2Lean FVM LLVM2Lean.IR Equiv Equiv.Whole
open Equiv.Bridge (PtrMap)

namespace Equiv.Whole.GlueF6FullAggFrag

section Witness
open Equiv.Corr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Full Equiv.Whole.GlueF6FullExamples

theorem fileOk_af : FileOk "agg_fragbits.ll" := by unfold FileOk; decide +kernel

theorem argcFileOk_af : GlueF3.ArgcFileOk agg_fragbitsM "agg_fragbits.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := agg_fragbitsM.funcs[0]) _ (by decide +kernel) (by rfl)
    (by rfl)

/-- `RunHypF6` fails on `agg_fragbits.ll` through its clause 6, `NoPtrMix`. -/
theorem not_runHypF6_af : ¬ RunHypF6 agg_fragbitsP :=
  fun h => GlueF6FullAggFragReach.not_noPtrMix_agg_fragbits h.2.2.2.2.2.2.1

/-- **Witness for `RunHypF6`, clause 6 `NoPtrMix`** (`agg_fragbits.ll`, D-0059), unconditional:
every other premise of `equiv_F6F_stmt` holds, `RunHypF6` fails (clause 6, arm 1
`BadFragPtrLoad`), and so does the conclusion (Vellvm's `ret 0` against LLVM2Lean's `addrRead`
refusal at every oracle). Of `RunHypF6`'s other clauses, none is established here. -/
theorem noPtrMix_witness (ι : PtrMap) :
    Equiv.Fragment.InF6 agg_fragbitsP ∧ CorrP agg_fragbitsP agg_fragbitsM ∧
      FileOk "agg_fragbits.ll" ∧ GlueF3.ArgcFileOk agg_fragbitsM "agg_fragbits.ll" ∧
      ¬ NoPtrMix agg_fragbitsP ∧ ¬ RunHypF6 agg_fragbitsP ∧
      ¬ ConclF6F ι agg_fragbitsP agg_fragbitsM "agg_fragbits.ll" :=
  ⟨inF6_agg_fragbits, corrP_agg_fragbits, fileOk_af, argcFileOk_af,
    GlueF6FullAggFragReach.not_noPtrMix_agg_fragbits, not_runHypF6_af,
    not_concl_of_not_E3 (not_E3 ι)⟩

end Witness

end Equiv.Whole.GlueF6FullAggFrag
