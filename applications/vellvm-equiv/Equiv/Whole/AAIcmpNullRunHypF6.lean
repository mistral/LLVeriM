import Equiv.Whole.AAIcmpNullProgF6
import Equiv.Whole.RunHypTplF6AA

/-!
# Only the sink excludes `icmp_null_wrap`

For `icmp_null_wrap.ll` (loaded in
`AAIcmpNullProgF6`), of the AA run hypothesis `F6FullAA.RunHypF6AA`, only `NoRelocObs` excludes the
program. Its one address-dependent operation is `icmp eq ptr %g2, null`. It has no memory access,
so `NoWildAccess` does not apply, and its `getelementptr`s carry no flag, so `NoInboundsWild` does
not apply either.

* `RunHypF6XIcmpNullStmt`: `RunHypF6X (AddrAdmissibleAA icmp_null_wrapP) icmp_null_wrapP`, every
  clause of `RunHypF6AA` except `NoRelocObs`. The route is `RunHypTplF6AA.runHypF6X_AA_of_tpl`.
* `icmp_null_wrap_only_sink`: from the statement, the program meets `RunHypF6X` at
  `AddrAdmissibleAA`, fails `RunHypF6` (`not_addrAdmissible_icmp_null_wrap`), and reaches a position
  where the sink `F6FullAA.BadAddrObsAA` (definitionally `AASink.BadAddrObs`) fires at every `S`
  holding `%q`'s block
  (`icmp_null_wrap_reach_addrObs`). If that block's base is 8 mod 16 (for example, `56`), the block
  is in `RelocAid`, so `NoRelocObs` fails and so does `RunHypF6AA`.

The base stays existential, as in `icmp_null_wrap_reach_addrObs`. So the
last step is stated under `base.toInt % 16 = 8`.

No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.AAIcmpNullRunHypF6

open Equiv Equiv.Whole Equiv.Whole.F6 Vellvm.Numeric
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.AAIcmpNullProgF6
open Equiv.Whole.F6FullAA (AddrAdmissibleAA RunHypF6AA NoRelocObs RelocAid)
open Equiv.Whole.AASinkExamples (mLog)

set_option autoImplicit false

/-- **The run hypotheses other than `NoRelocObs`**: `icmp_null_wrap` meets F6's run hypotheses
with clause 1 replaced by `AddrAdmissibleAA`. -/
def RunHypF6XIcmpNullStmt : Prop :=
  RunHypF6X (AddrAdmissibleAA icmp_null_wrapP) icmp_null_wrapP

/-- A `malloc` block logged at a base 8 mod 16 is in `RelocAid`. -/
theorem relocAid_of_mLog {x : VPos} {aid : N} {base : Z}
    (hl : x.log aid = some (mLog base)) (h8 : base.toInt % 16 = 8) : RelocAid x aid :=
  ⟨_, hl, rfl, h8⟩

/-- **Only the sink excludes `icmp_null_wrap`.** Under `RunHypF6XIcmpNullStmt`, the program meets
every clause of `RunHypF6AA` except `NoRelocObs`, and it fails `RunHypF6`. Vellvm's run reaches a
position where the sink fires at every `S` holding `%q`'s block, and if that block's base is
8 mod 16, `NoRelocObs` fails, and with it `RunHypF6AA`. -/
theorem icmp_null_wrap_only_sink (h1 : RunHypF6XIcmpNullStmt) :
    RunHypF6X (AddrAdmissibleAA icmp_null_wrapP) icmp_null_wrapP ∧ ¬ RunHypF6 icmp_null_wrapP ∧
    ∃ F x aid base, Reach6 icmp_null_wrapP F x ∧ x.log aid = some (mLog base) ∧
      (∀ S : N → Prop, S aid → F6FullAA.BadAddrObsAA S F x) ∧
      (base.toInt % 16 = 8 → ¬ NoRelocObs icmp_null_wrapP ∧ ¬ RunHypF6AA icmp_null_wrapP) := by
  obtain ⟨F, x, aid, base, _, hR, hl, _, _, hB⟩ := icmp_null_wrap_reach_addrObs
  have hN : base.toInt % 16 = 8 → ¬ NoRelocObs icmp_null_wrapP := fun h8 hN =>
    hN F x hR (hB _ (relocAid_of_mLog hl h8))
  exact ⟨h1, fun h => not_addrAdmissible_icmp_null_wrap h.2.1, F, x, aid, base, hR, hl, hB,
    fun h8 => ⟨hN h8, fun h => hN h8 h.2⟩⟩

end Equiv.Whole.AAIcmpNullRunHypF6
