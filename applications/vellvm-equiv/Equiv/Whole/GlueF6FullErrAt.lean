import Equiv.Whole.GlueF6FullExamples

/-!
# E3 fails when Vellvm returns and LLVM2Lean errs at every oracle

`not_E3_of_err_at` is the shared step of the all-oracle rule-6 witnesses of `RunHypF6`'s clauses
on programs where Vellvm returns a value and LLVM2Lean's run ends in an error at every oracle
(`wild_next.ll`, `GlueF6FullWildNext`; `unnamed_ptrtoint.ll`). A Vellvm observation
`fin {} (ret v)` agrees with no LLVM2Lean end other than a `ret` (`End.Agree` of `ret` and any
other end is `False`; an unsupported end is `noClaim`, which agrees with nothing).

On `nullpun.ll`, LLVM2Lean returns `i32 1`, as Vellvm does, so the all-oracle error premise is
false. This lemma does not depend on that program.
-/

open LLVM2Lean FVM LLVM2Lean.IR Equiv Equiv.Whole Equiv.Sim.L
open Equiv.Bridge (PtrMap)

namespace Equiv.Whole.GlueF6FullErrAt

/-- **E3 fails when Vellvm returns and LLVM2Lean errs at every oracle**: a Vellvm observation
`fin {} (ret v)` against an LLVM2Lean run of `m` from `@main` at index `f` that ends in
`.error e` at every oracle (any `e`, `ub` included). -/
theorem not_E3_of_err_at {ι : PtrMap} {p : Equiv.Fragment.Prog} {m : Module} {file : String} {f : FnId}
    {oV : Obs _}
    (hs : startL m file = some (f, pure [])) (hV : ObsV (runV p) oV) (hR : ∃ v, oV = .fin {} (.ret v))
    (hL : ∀ o, ∃ l e s, runL m f (pure []) o = .ret l (.error e, s)) :
    ¬ E3 ι p m file := by
  obtain ⟨v, rfl⟩ := hR
  rintro ⟨f', args, hs', oV', hV', o, hA⟩
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs').symm
  rw [ObsV.unique hV' hV] at hA
  obtain ⟨l, e, s, hr⟩ := hL o
  rw [hr] at hA
  simp only [ObsL] at hA
  revert hA
  rcases L.events l with ⟨out, _ | sc⟩
  · cases e <;> simp [L.finish, Agree, End.Agree]
  · simp [Agree, End.Agree]

end Equiv.Whole.GlueF6FullErrAt
