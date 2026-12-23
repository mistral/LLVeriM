import Equiv.Whole.WalkOkF6LeafExamples

/-!
# `WalkOkF6.LocalsLive6 … wild`: instances and mutations (rule 6)

The `wild := true` rule weakens codesim's locals invariant
(`WalkOkF6.NullOrWild6`, `RelF6.NoprovOk6`), as the locals-live rule does for
`RelF6.LocalsLiveF6` (`RelF6WildExamples`). The local the new clause is about is
`wild_inside.ll`'s `%p = inttoptr i64 %b to ptr`: Vellvm binds `%p` to a pointer with
wildcard provenance `(a, none)`, and LLVM2Lean to a `noprov` pointer.

* `localsLive6_wild`: **instance**, a locals map holding only the wildcard `%p` satisfies
  `LocalsLive6` at `wild := true`, with an LLVM2Lean environment holding a `noprov` pointer;
* `not_localsLive6_wild`: **mutation**, the same locals break `LocalsLive6` at the default
  `wild := false` (with an empty environment, so only the leaf clause fails): the default form
  excludes `wild_inside.ll`'s `%p`;
* `not_localsLive6_noprov`: **mutation**, a `noprov` environment breaks the default form's second
  conjunct (`NoNoprov`), even with no Vellvm local;
* `livePtr6_weaken_null` / `not_livePtr6_pair`: the `nil_prov` leaf is kept (`LivePtr6.weaken`),
  and a two-id provenance with no block is excluded at both values, so `wild := true` adds exactly
  `p.2 = none` to `LivePtr6`'s 4th disjunct.
-/

namespace Equiv.Whole.WalkOkF6.WildExamples

open Vellvm.Syntax.LLVMAst Vellvm.Semantics.DynamicValues Vellvm.Semantics.Handlers.Local
open Equiv.Bridge (MemMap)
open Equiv.Sim.InstrF3 (PtrIn)
open Equiv.Whole.WalkOkF6.LeafExamples (μH sH xp lookup_empty)
open LLVM2Lean.IR (Env Val PPtr I2PStamp Mem)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- `wild_inside.ll`'s `%p` on the Vellvm side, at address `a`: wildcard provenance. -/
def vW (a : Z) : dvalue := DVALUE_Base (DVALUE_Pointer (a, none))

/-- The locals: only `%p`. -/
def lW (a : Z) : local_env := Maps.add xp (vW a) Maps.empty

/-- `%p` on the LLVM2Lean side: a `noprov` pointer with stamp `st`. -/
def ρW (b : BitVec 64) (st : Option I2PStamp) : Env := #[.ptr (.noprov b none false st)]

theorem lookup_lW {a : Z} {y : local_id} {v : dvalue} (h : Maps.lookup y (lW a) = some v) :
    v = vW a := by
  unfold lW at h
  rw [Equiv.Sim.RMLaw.lookup_add] at h
  split at h
  · exact (Option.some.inj h).symm
  · rw [lookup_empty] at h; cases h

theorem ptrIn_vW {a : Z} {p : Equiv.Bridge.VPtr} (h : PtrIn p (vW a)) : p = (a, none) := by
  cases h; rfl

/-- **Instance**: the wildcard local, with a `noprov` environment, is F6 locals at `wild := true`. -/
theorem localsLive6_wild (a : Z) (b : BitVec 64) (st : Option I2PStamp) :
    LocalsLive6 μH sH.mem none (lW a) (ρW b st) true := by
  refine ⟨fun y v hy _ p hp => ?_, trivial⟩
  obtain rfl := lookup_lW hy
  obtain rfl := ptrIn_vW hp
  exact .inr (.inr (.inr (.inr rfl)))

/-- A provenance-`none` pointer is not an F6a `LivePtr6` pointer (none of its disjuncts). -/
theorem not_livePtr6_none (m : Mem) (a : Z) : ¬ LivePtr6 μH m (a, none) false := by
  rintro (⟨_, _, _, _, _, hp, -⟩ | ⟨_, _, _, _, _, _, hp, -⟩ | ⟨_, _, _, _, _, hp, -⟩ | hp) <;>
    simp_all

/-- **Mutation**: the same locals are not F6a locals (`wild := false`), even with an empty
environment. -/
theorem not_localsLive6_wild (a : Z) : ¬ LocalsLive6 μH sH.mem none (lW a) #[] := by
  intro h
  exact not_livePtr6_none sH.mem a
    (h.1 xp (vW a) (by simp [lW, Equiv.Sim.RMLaw.lookup_add_eq]) (by simp) (a, none) .base)

/-- **Mutation**: a `noprov` environment breaks the F6a form's `NoNoprov`, with no local at all. -/
theorem not_localsLive6_noprov (b : BitVec 64) :
    ¬ LocalsLive6 μH sH.mem none Maps.empty (ρW b none) := fun h => by
  have := h.2 (.ptr (.noprov b none false none)) (by simp [ρW])
  simp [RelF3.valNoprov] at this

/-- The F6a `nil_prov` leaf stays an F6 leaf. -/
theorem livePtr6_weaken_null (m : Mem) (a : Z) : LivePtr6 μH m (a, some []) true :=
  LivePtr6.weaken (.inr (.inr (.inr rfl)))

/-- A two-id provenance is in none of the disjuncts at either value of `wild`. -/
theorem not_livePtr6_pair (w : Bool) (m : Mem) (a : Z) (i j : N) :
    ¬ LivePtr6 μH m (a, some [i, j]) w := by
  cases w
  · rintro (⟨_, _, _, _, _, hp, -⟩ | ⟨_, _, _, _, _, _, hp, -⟩ | ⟨_, _, _, _, _, hp, -⟩ | hp) <;>
      simp_all
  · rintro (⟨_, _, _, _, _, hp, -⟩ | ⟨_, _, _, _, _, _, hp, -⟩ | ⟨_, _, _, _, _, hp, -⟩ | hp | hp) <;>
      simp_all

end Equiv.Whole.WalkOkF6.WildExamples
