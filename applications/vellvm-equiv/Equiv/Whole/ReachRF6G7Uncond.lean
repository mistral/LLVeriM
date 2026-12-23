import Equiv.Whole.ReachRF6G7NoUB
import Equiv.Whole.RunHypG7rtInvF6

/-!
# g7_roundtrip: the reached `R_F6R … true` with no premise

`ReachRF6G7NoUB.g7_rf6_reached_noub` gives, on `g7_roundtrip.ll`, both sides' real runs reaching
`%q = load ptr, ptr %s` in `R_F6R … true`, with one premise `hI : ∀ F x, Reach6 g7P F x → G7Facts x`.
`RunHypG7rtInvF6.reach_g7_inv` proves that premise. `g7_rf6_reached_uncond` is the corollary with
`hI` discharged: the conclusion is `g7_rf6_reached_noub`'s, word for word.
-/

open LLVM2Lean FVM LLVM2Lean.IR Equiv Equiv.Whole Equiv.Sim.L
open Equiv.Whole.LdstReachedF6 (g7M g7P)

namespace Equiv.Whole.ReachRF6G7Uncond
open ITree Vellvm.Semantics.DynamicValues Vellvm.Semantics.Interfaces.Memory Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Bridge (MemMap)
open Equiv.Corr (FnWit)
open Equiv.Whole.GlueF1 (SegV)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6 (oracleOf6 Reach6)
open Equiv.Whole.GlueF6Step (R_F6R)
open Equiv.Whole.LdstReachedF6 (g7B0)

/-- **A reached `R_F6R … true` of a whole walk, with no premise.** On `g7_roundtrip.ll`, from
`@main`'s entry pair, both sides' real runs (`initModule` at `oracleOf6 g7P g7M file`, then
`entryL4`, the run of `@main`'s entry block) reach `%q = load ptr, ptr %s` in `R_F6R … true`.
`g7_rf6_reached_noub` with `hI := RunHypG7rtInvF6.reach_g7_inv`. Mutation: at `wild := false` the
same position is not related (`LdstReachedF6.g7_store_reached`, cited in `ReachRF6G7`). -/
theorem g7_rf6_reached_uncond (file : String) :
    ∃ (ws : List FnWit) (F : FTab) (genv : rmap dvalue) (f : FnId) (fn : Func) (s1 : St) (n : Nat)
      (cv : SegV),
      mainIdx g7M = some f ∧ g7M.funcs[f]? = some fn ∧
      (letI : Who := Who.main; (initModule g7M : M Unit)).run (oracleOf6 g7P g7M file)
        { mem := Mem.empty } = .ret [] (.ok (), s1) ∧
      ∃ (μ : MemMap) (y : VPos), y.top.code = g7B0.blk_code.drop 5 ∧
        R_F6R g7P ws g7M F genv (oracleOf6 g7P g7M file) μ y cv
          (GlueF4.entryL4 g7M (oracleOf6 g7P g7M file) f fn [] s1 n) true :=
  ReachRF6G7NoUB.g7_rf6_reached_noub file RunHypG7rtInvF6.reach_g7_inv

end Equiv.Whole.ReachRF6G7Uncond
