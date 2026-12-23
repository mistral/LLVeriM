import Equiv.Whole.RelF6

/-!
# `LocalsLiveF6 … wild`: instances and mutations (rule 6)

The instances weaken `LocalsLiveF6`'s (L0) and (L4) at `wild := true`
(`RelF6.LeafProv6`, `RelF6.NoprovOk6`). The leaf both new clauses are about is
`wild_inside.ll`'s `%p = inttoptr i64 %b to ptr`: Vellvm binds `%p`
to a pointer with wildcard provenance `(a, none)`, and LLVM2Lean to `.noprov (ofInt a) …` (with an
`I2PStamp` for `PtrRel.noprovWild`).

* `leafProv6_wild`: **instance**, the wildcard leaf satisfies (L0) at `wild := true`;
* `not_leafProv6_wild`: **mutation**, the same leaf breaks (L0) at the default `wild := false`, so
  the F6a form excludes `wild_inside.ll`'s `%p`;
* `noprovOk6_wild`: **instance**, an environment holding a stamped `noprov` pointer satisfies (L4) at
  `wild := true`;
* `not_noprovOk6_noprov`: **mutation**, the unstamped environment breaks (L4) at `wild := false`;
* `leafProv6_weaken_aid`: the F6a leaves are kept (`LeafProv6.weaken`), and `not_leafProv6_pair`:
  a two-id provenance is excluded at both values, so `wild := true` adds exactly `p.2 = none`.
-/

namespace Equiv.Whole.RelF6WildExamples

open Equiv.Whole.RelF6 (LeafProv6 NoprovOk6)
open LLVM2Lean.IR (Env Val PPtr I2PStamp)

set_option autoImplicit false

/-- `wild_inside.ll`'s `%p` on the Vellvm side, at an address `a`: wildcard provenance. -/
def wildLeaf (a : Z) : Equiv.Bridge.VPtr := (a, none)

/-- **Instance**: the wildcard leaf is an F6 (L0) leaf. -/
theorem leafProv6_wild (a : Z) : LeafProv6 true (wildLeaf a) := .inr (.inr rfl)

/-- **Mutation**: the wildcard leaf is not an F6a (L0) leaf. -/
theorem not_leafProv6_wild (a : Z) : ¬ LeafProv6 false (wildLeaf a) := by
  rintro (⟨aid, h⟩ | h) <;> cases h

/-- `%p` on the LLVM2Lean side: a `noprov` pointer, with stamp `st`. -/
def envNoprov (a : BitVec 64) (st : Option I2PStamp) : Env := #[.ptr (.noprov a none false st)]

/-- **Instance**: any `noprov` environment, stamped or not, satisfies (L4) at `wild := true`. -/
theorem noprovOk6_wild (a : BitVec 64) (st : Option I2PStamp) : NoprovOk6 true (envNoprov a st) :=
  trivial

/-- **Mutation**: the unstamped environment breaks F6a's (L4). (`RelF3.valNoprov` matches
`.noprov ..`, not only `.noprov _ _ _` with `st = none`, so this holds for every stamp.) -/
theorem not_noprovOk6_noprov (a : BitVec 64) : ¬ NoprovOk6 false (envNoprov a none) := fun h => by
  have := h (.ptr (.noprov a none false none)) (by simp [envNoprov])
  simp [RelF3.valNoprov] at this

/-- The F6a leaves stay F6 leaves. -/
theorem leafProv6_weaken_aid (a : Z) (aid : N) : LeafProv6 true (a, some [aid]) :=
  RelF6.LeafProv6.weaken (.inl ⟨aid, rfl⟩)

/-- A two-id provenance is excluded at both values of `wild`. -/
theorem not_leafProv6_pair (w : Bool) (a : Z) (i j : N) : ¬ LeafProv6 w (a, some [i, j]) := by
  cases w <;> rintro (⟨aid, h⟩ | h) <;> simp_all
  
end Equiv.Whole.RelF6WildExamples
