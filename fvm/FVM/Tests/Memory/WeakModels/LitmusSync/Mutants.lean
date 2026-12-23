import FVM.Tests.Memory.WeakModels.LitmusBase
import FVM.Tests.Memory.WeakModels.LitmusSync.ThreadCreation1
import FVM.Tests.Memory.WeakModels.LitmusSync.ThreadCreation2

/-!
# The litmus suite: the mutants of RC11

The tests that tell RC11 from each mutant are in `FVM.Tests.Memory.WeakModels.LitmusBase`
(`uFuture`, `iriwF`, `scbPol`) and `FVM.Tests.Memory.WeakModels.LitmusSync.ThreadCreation1` and
`ThreadCreation2` (`sbSpawn`, `sbJoin`). Sources, conventions and credits as in
`FVM.Tests.Memory.WeakModels.LitmusSync`.
-/

open FVM.Memory.WeakModels

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

/-! ## Mutants

Each mutant drops or weakens one part of RC11 (release sequence `rs11`); a test of the suite that
RC11 forbids is allowed by it, so the suite checks that part:
* `mutUEco`, without `irrefl ([U] ; eco)`, the only axiom that orders an update's read before its
  own write (one event per update): `uFuture`;
* `mutPscF`, the SC order without its fence part `psc_F`: `iriwF`;
* `mutPol`, `scb` without `sb|≠loc ; hb ; sb|≠loc`: `scbPol`;
* `mutScbSb`, `scb` and `sb|≠loc` over the order within a thread instead of program order:
  `sbSpawn` and `sbJoin`.
`rc11With_cohAxs` and `psc_split` check that the scaffolding rebuilds RC11 exactly, so each
mutant differs from RC11 in its named part only. -/

open RE

section Mutants
variable {X V O : Type} [DecidableEq X]

/-- RC11 with the given axioms in place of `RC11.cohAxs` -/
def rc11With (axs : List (Ax Mo X V O)) : Cat Mo X V O where
  axs := axs ++ [.acyclic (union po rf), Cat.causalAx]
  hb := RC11.hb RC11.rs11

/-- RC11's happens-before, release sequence `rs11` -/
abbrev hb11 : RE Mo X V O := RC11.hb RC11.rs11

/-- `psc_base` over a given `scb` -/
def pscBase (scb : RE Mo X V O) : RE Mo X V O :=
  seq (union RC11.esc (seq RC11.fsc (opt hb11)))
    (seq scb (union RC11.esc (seq (opt hb11) RC11.fsc)))

/-- `psc_F` -/
def pscF : RE Mo X V O := seq RC11.fsc (seq (union hb11 (seq hb11 (seq eco hb11))) RC11.fsc)

/-- the coherence axioms with a given SC order -/
def cohWith (psc : RE Mo X V O) : List (Ax Mo X V O) :=
  [.irrefl (seq hb11 (opt eco)), .irrefl (seq (filt Lab.isU) eco), .irrefl atomicity, .acyclic psc]

theorem psc_split :
    (RC11.psc RC11.rs11 : RE Mo X V O) = union (pscBase (RC11.scb RC11.rs11)) pscF :=
  rfl

theorem rc11With_cohAxs : (rc11With (cohWith (RC11.psc RC11.rs11)) : Cat Mo X V O) = RC11.cat11 :=
  rfl

/-- `scb` without `sb|≠loc ; hb ; sb|≠loc` -/
def scbNoPol : RE Mo X V O := union po (union (inter hb11 loc) (union co frAll))

/-- `scb` and `sb|≠loc` over the order within a thread -/
def scbSb : RE Mo X V O :=
  union sb (union (seq (inter sb nloc) (seq hb11 (inter sb nloc)))
    (union (inter hb11 loc) (union co frAll)))

end Mutants

abbrev mutUEco : Cat Mo Nat Nat Empty :=
  rc11With [.irrefl (seq hb11 (opt eco)), .irrefl atomicity, .acyclic (RC11.psc RC11.rs11)]
abbrev mutPscF : Cat Mo Nat Nat Empty := rc11With (cohWith (pscBase (RC11.scb RC11.rs11)))
abbrev mutPol : Cat Mo Nat Nat Empty := rc11With (cohWith (union (pscBase scbNoPol) pscF))
abbrev mutScbSb : Cat Mo Nat Nat Empty := rc11With (cohWith (union (pscBase scbSb) pscF))

example : ¬ Allowed .forbidden rc11 uFuture uFutureCo ∧
    Allowed .forbidden mutUEco uFuture uFutureCo := ⟨uFuture_rc11, allowed (by decide +kernel)⟩
example : ¬ Allowed .forbidden rc11 iriwF [] ∧ Allowed .forbidden mutPscF iriwF [] :=
  ⟨iriwF_rc11, allowed (by decide +kernel)⟩
example : ¬ Allowed .forbidden rc11 scbPol [] ∧ Allowed .forbidden mutPol scbPol [] :=
  ⟨scbPol_rc11, allowed (by decide +kernel)⟩
example : ¬ Allowed .forbidden rc11 sbSpawn [] ∧ Allowed .forbidden mutScbSb sbSpawn [] :=
  ⟨sbSpawn_rc11, allowed (by decide +kernel)⟩
example : ¬ Allowed .forbidden rc11 sbJoin [] ∧ Allowed .forbidden mutScbSb sbJoin [] :=
  ⟨sbJoin_rc11, allowed (by decide +kernel)⟩

end FVM.Tests.Memory.WeakModels
