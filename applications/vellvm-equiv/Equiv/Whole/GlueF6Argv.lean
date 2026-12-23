import Equiv.Whole.ArgvSealedCleanF6
import Equiv.Whole.PtrOpStepF6
import Equiv.Whole.PutsStrF6

/-!
# The `argv` premises of the class steps, from `ArgvSealed`

Two class steps take a program-level `argv` premise, and both follow from the `ArgvSealed`
invariant through `ArgvSealedCleanF6`, with `OpDeepAids` and `ProvGe2` already discharged:

* `PtrOpStepF6.ArgvSealedOpd p F` (`PtrOpStep6`'s `hAS`, the text of `storeSim6`'s `hAS`) is
  `ArgvSealedF6.argvSealed_opdF6` read pointwise (`argvSealedOpd_of_F6`).
* `PutsStrF6.PutsArgv6 p F` (`callPuts6`'s `hargv`) is `ArgvSealedF6.argvSealed_reach6F6`'s
  second and third conjuncts: the global's value carries no `ArgvHolder` id
  (`AidsDeep.dvAids_sub_deep`), so a byte the global points to is owned outside the `ArgvHolder`
  blocks and its `mbAids` carry no `ArgvHolder` id, in particular no `ArgvAid` (`.inl`)
  (`putsArgv6_of_F6`).

Both take `CorrWith`, `InF6`, the entry premise `EntrySealedP p`
(`ArgvSealedF6.entrySealedP_of_F6`) and `NoWildAccess p` (`RunHypF6`'s clause 3). Neither
statement is new: each conclusion is the consumer's premise text, unchanged. Rule 6 for the two
conclusions: `PutsStrF6Examples`, `ArgvSealedF6`'s examples.
-/

namespace Equiv.Whole.GlueF6Argv

open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6 (Reach6 NoWildAccess)
open Equiv.Whole.ArgvSealedF6 (EntrySealedP ArgvSealed ArgvHolder argvSealed_reach6F6 argvSealed_opdF6)

/-- **`PtrOpStep6`'s `hAS`** from `ArgvSealed`: no operand of a reachable head evaluates to a value
with an `argv` aid. -/
theorem argvSealedOpd_of_F6 {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : FTab}
    (hc : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hS0 : EntrySealedP p) (hW : NoWildAccess p) :
    Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F :=
  fun _x _i _c _op _v hx hcode ho he => argvSealed_opdF6 hc hp hS0 hW hx hcode ho he

/-- **`callPuts6`'s `hargv`** from `ArgvSealed`: at every `Reach6` position, a byte owned by an
allocation that a global's value points to carries no `argv` aid. -/
theorem putsArgv6_of_F6 {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : FTab}
    (hc : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hS0 : EntrySealedP p) (hW : NoWildAccess p) :
    Equiv.Whole.PutsStrF6.PutsArgv6 p F := by
  intro x hx a mb aid hr hg k hk hA
  obtain ⟨g, v, hgv, haid⟩ := hg
  have hS : ArgvSealed (Equiv.Corr.lower p) x := argvSealed_reach6F6 hc hp hS0 hW hx
  have hnh : ¬ ArgvHolder x aid := hS.2.2 g v hgv aid (Equiv.Whole.AidsDeep.dvAids_sub_deep v aid haid)
  exact hS.2.1 a mb (some aid) hr (fun k' hk' => by cases hk'; exact hnh) k hk (.inl hA)

end Equiv.Whole.GlueF6Argv
