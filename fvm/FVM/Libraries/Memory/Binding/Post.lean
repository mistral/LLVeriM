import FVM.Libraries.Memory.Binding.Chain

/-!
# The postcondition chain: from a proof of the sequential program to the consistent runs that end

The chain (`Binding.safe_of_chain`, `FVM.Libraries.Memory.Binding.Chain`) carries safety from a
program `p` proved over a sequential memory to a program `q` judged by a binding: no UB, no
`unsupported` end. A functional claim needs more: what `p`'s runs that end satisfy, `q`'s consistent
runs that end satisfy too. The same links give that claim, with a simulation of the runs that end in
place of the simulation of the runs that fault:

* `SimEnd`: every run of `q` that ends (`Fin`, every thread finished, say, `Cfg.allDone`),
  consistent and satisfying `RF` (race-free and SC, from DRF-SC), is matched by a run of `p` that
  ends, consistent, the two ends related by `End` (the same observations, the same results);
* `post_of_sim`: with every consistent run of `q` satisfying `RF` (`ConsRF`, links 2 and 3 of the
  chain), what `p`'s runs that end satisfy (`hpost`, from a proof of `p`: the pool logic's
  `adequacy_done` gives each finished thread's postcondition) carries along `End` (`hend`) to `q`'s;
* `Binding.post_of_chain`: the same from the chain's links: the realizability, the race freedom of
  the realized SC executions and DRF-SC over the judged logs (`Binding.DrfSc`).

`Reach.reachJ` makes a run with no fault a judged run with no silenced thread, the form `ConsRF`
speaks of.
-/

namespace FVM.Concurrency

variable {σ μ ε E C R M : Type}

/-- **A run with no fault is a judged run with no silenced thread**, for every judge. -/
theorem Reach.reachJ {J : Judge σ μ ε E C R M} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ k : Cfg σ μ E C R} {L : List (Ev E M)} (h : Reach p po k₀ L k) :
    ReachJ J p po k₀ L k [] := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .step ih (fun _ h => nomatch h) hs

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels

section Sim

variable {σ μ ε E C R M σ' μ' ε' E' C' R' M' : Type}

/-- **A simulation of the runs that end**: every run of `q` from `k₀` that ends (`Fin`), consistent
as a whole (`Mdl`) and satisfying `RF`, is matched by a run of `p` from `k₀'` that ends (`Fin'`),
consistent (`Mdl'`), the two ends related by `End`. -/
def SimEnd (Mdl : RunModel (Ev E M)) (RF : List (Ev E M) → Prop) (q : Prog σ μ ε E C R M)
    (k₀ : Cfg σ μ E C R) (Fin : Cfg σ μ E C R → Prop) (Mdl' : RunModel (Ev E' M'))
    (p : Prog σ' μ' ε' E' C' R' M') (k₀' : Cfg σ' μ' E' C' R') (Fin' : Cfg σ' μ' E' C' R' → Prop)
    (End : List (Ev E M) → Cfg σ μ E C R → List (Ev E' M') → Cfg σ' μ' E' C' R' → Prop) : Prop :=
  ∀ po L k, Reach q po k₀ L k → Fin k → Mdl (.fin L) → RF L →
    ∃ po' L' k', Reach p po' k₀' L' k' ∧ Fin' k' ∧ Mdl' (.fin L') ∧ End L k L' k'

variable {keep drop : Ev E M → Bool} {Mdl : RunModel (Ev E M)} {RF : List (Ev E M) → Prop}
  {q : Prog σ μ ε E C R M} {k₀ : Cfg σ μ E C R} {Fin : Cfg σ μ E C R → Prop}
  {Mdl' : RunModel (Ev E' M')} {p : Prog σ' μ' ε' E' C' R' M'} {k₀' : Cfg σ' μ' E' C' R'}
  {Fin' : Cfg σ' μ' E' C' R' → Prop}
  {End : List (Ev E M) → Cfg σ μ E C R → List (Ev E' M') → Cfg σ' μ' E' C' R' → Prop}

/-- **A program's runs that end simulate themselves**, the ends equal, whatever `RF`. Provisional:
no language uses it yet, so a release may change it without an alias (CONTRIBUTING, "Stability
tiers"). -/
theorem SimEnd.refl : SimEnd Mdl RF q k₀ Fin Mdl q k₀ Fin fun L k L' k' => L' = L ∧ k' = k :=
  fun po L k hr hf hm _ => ⟨po, L, k, hr, hf, hm, rfl, rfl⟩

/-- **The postcondition carries from `p`'s runs that end to `q`'s consistent ones**: every
consistent run of `q` satisfies `RF` (`hrf`), so it is simulated (`hsim`) by a run of `p` that
ends, whose postcondition `Post'` (`hpost`) gives `q`'s `Post` along the relation of the ends
(`hend`). -/
theorem post_of_sim {Post : List (Ev E M) → Cfg σ μ E C R → Prop}
    {Post' : List (Ev E' M') → Cfg σ' μ' E' C' R' → Prop}
    (hrf : ConsRF keep drop Mdl q k₀ RF) (hsim : SimEnd Mdl RF q k₀ Fin Mdl' p k₀' Fin' End)
    (hpost : ∀ po' L' k', Reach p po' k₀' L' k' → Fin' k' → Mdl' (.fin L') → Post' L' k')
    (hend : ∀ L k L' k', End L k L' k' → Post' L' k' → Post L k) :
    ∀ po L k, Reach q po k₀ L k → Fin k → Mdl (.fin L) → Post L k := by
  intro po L k hr hf hm
  obtain ⟨po', L', k', hr', hf', hm', he⟩ := hsim po L k hr hf hm (hrf po L [] (.reach hr.reachJ) hm)
  exact hend L k L' k' he (hpost po' L' k' hr' hf' hm')

end Sim

namespace Binding

variable {Q : Type → Type} {Err E Md X V O : Type} [DecidableEq X]
  {b : Binding Q Err E Md X V O} {σ μ ε C R : Type} {q : Prog σ μ ε E C R (Access X V b.AMd)}
  {k₀ : Cfg σ μ E C R} {src : Sourceless} {Free : Graph Md X V O → Prop}
  {RF : List (Ev E (Access X V b.AMd)) → Prop}

/-- **The postcondition chain**: every run of `q` that ends (`Fin`), consistent as a whole under the
binding, satisfies `Post`. Provisional: no language uses it yet, so a release may change it without
an alias (CONTRIBUTING, "Stability tiers"). It holds from
* `hreal`, `hfree`, `hdrf`: links 2 and 3 of the chain (`safe_of_chain`): `p`'s runs realize the SC
  executions of the judged logs' label functions, those are race-free, and DRF-SC over the judged
  logs;
* `hsim`: the simulation of `q`'s runs that end, consistent and `RF`, by `p`'s runs that end;
* `hpost`: what `p`'s runs that end satisfy, consistent under `p`'s judgement `Mdl'`;
* `hend`: the relation of the ends carrying `p`'s postcondition to `q`'s. -/
theorem post_of_chain {σ' μ' ε' E' C' R' : Type} {p : Prog σ' μ' ε' E' C' R' (Access X V Md)}
    {k₀' : Cfg σ' μ' E' C' R'} {Mdl' : RunModel (Ev E' (Access X V Md))} {obs : E' → Option O}
    {Fin : Cfg σ μ E C R → Prop} {Fin' : Cfg σ' μ' E' C' R' → Prop}
    {End : List (Ev E (Access X V b.AMd)) → Cfg σ μ E C R → List (Ev E' (Access X V Md)) →
      Cfg σ' μ' E' C' R' → Prop}
    {Post : List (Ev E (Access X V b.AMd)) → Cfg σ μ E C R → Prop}
    {Post' : List (Ev E' (Access X V Md)) → Cfg σ' μ' E' C' R' → Prop}
    (hreal : ScRealized p k₀' obs (b.LogLabs (b.SafeLogs q k₀)) src)
    (hfree : ScRealized p k₀' obs (b.LogLabs (b.SafeLogs q k₀)) src →
      ScFree (b.LogLabs (b.SafeLogs q k₀)) src Free)
    (hdrf : b.DrfSc (b.SafeLogs q k₀) src Free RF)
    (hsim : SimEnd b.wholeModel RF q k₀ Fin Mdl' p k₀' Fin' End)
    (hpost : ∀ po' L' k', Reach p po' k₀' L' k' → Fin' k' → Mdl' (.fin L') → Post' L' k')
    (hend : ∀ L k L' k', End L k L' k' → Post' L' k' → Post L k) :
    ∀ po L k, Reach q po k₀ L k → Fin k → b.WCons L → Post L k :=
  post_of_sim (consRF_of_drfSc hdrf (hfree hreal)) hsim hpost hend

end Binding

end FVM.Memory.Binding
