import FVM.Libraries.Memory.Binding.Behave
import FVM.Tests.Memory.WeakModels.Support

/-!
# Tests of `FVM.Libraries.Memory.Binding.Behave`

Two threads write `x`, plain: with no happens-before edge between them they race; with an edge one
way they do not; two atomic writes never race. With modes that carry an extent, two atomic writes of
different extents race apart (`Graph.ApartRace`), two of the same extent do not; under the default
no two modes are apart (`Graph.apartFree_of`). The behaviours of programs under a binding, with a
race ending in undefined behaviour and a fault under both post-UB rules, are tested on the toy
(`FVM.Tests.Memory.Binding.Pool`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.Behave

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
  FVM.Tests.Memory.WeakModels

/-- Thread `0` and thread `1` each write `x` with mode `m`. -/
def W2 (m : Mo) : Graph Mo Nat Nat Empty := ⟨[[.wr m 0 1], [.wr m 0 2]], fun _ => none, fun _ _ => False⟩

theorem sameLoc_W2 (m : Mo) : (W2 m).sameLoc ⟨0, 0⟩ ⟨1, 0⟩ := ⟨0, rfl, rfl⟩

/-- **Two plain writes unordered by happens-before race.** -/
example : (W2 .na).Racy fun _ _ => False :=
  ⟨⟨0, 0⟩, ⟨1, 0⟩, by decide, sameLoc_W2 _, .inl ((has_iff _ _).mpr rfl),
    fun ⟨h, _⟩ => by have := (has_iff _ _).mp h; revert this; decide, id, id⟩

/-- Ordered by happens-before, they do not. -/
example : ¬ (W2 .na).Race (fun a b => a = ⟨0, 0⟩ ∧ b = ⟨1, 0⟩) ⟨0, 0⟩ ⟨1, 0⟩ :=
  fun h => h.2.2.2.2.1 ⟨rfl, rfl⟩

/-- **Two atomic writes do not race**, unordered as they are. -/
example : ¬ (W2 .sc).Race (fun _ _ => False) ⟨0, 0⟩ ⟨1, 0⟩ :=
  fun h => h.2.2.2.1 ⟨(has_iff _ _).mpr rfl, (has_iff _ _).mpr rfl⟩

/-- A race is a race both ways. -/
example (hb : Rel) (h : (W2 .na).Race hb ⟨0, 0⟩ ⟨1, 0⟩) : (W2 .na).Race hb ⟨1, 0⟩ ⟨0, 0⟩ := h.symm

/-- Under the default no two modes are apart, so no graph has an apart race. -/
example (hb : Rel) : (W2 .sc).ApartFree hb := apartFree_of (fun _ _ => rfl) hb

/-! ## Apart modes

Atomic modes that carry an extent, two of different extents apart: two atomic writes of
different extents, unordered by happens-before, race apart, though they are no data race of
atomicity; two of the same extent do not. -/

/-- An atomic mode with an extent. -/
structure Ext where
  /-- the extent -/
  size : Nat
  deriving DecidableEq

/-- Every mode is atomic and sequentially consistent; two modes of different extents are apart. -/
instance : ModeClass Ext where
  atomic _ := true
  rel _ := true
  acq _ := true
  sc _ := true
  apart m m' := m.size != m'.size

/-- Thread `0` writes `x` with extent `a`, thread `1` with extent `b`. -/
def E2 (a b : Nat) : Graph Ext Nat Nat Empty :=
  ⟨[[.wr ⟨a⟩ 0 1], [.wr ⟨b⟩ 0 2]], fun _ => none, fun _ _ => False⟩

/-- **Two atomic writes of different extents, unordered, race apart**, and are no data race. -/
example : (E2 4 2).ApartRace (fun _ _ => False) ⟨0, 0⟩ ⟨1, 0⟩ ∧
    ¬ (E2 4 2).Race (fun _ _ => False) ⟨0, 0⟩ ⟨1, 0⟩ :=
  ⟨⟨by decide, ⟨0, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, ⟨_, _, rfl, rfl, by decide⟩, id, id⟩,
    fun h => h.2.2.2.1 ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩⟩

/-- Two of the same extent do not. -/
example : ¬ (E2 4 4).ApartRace (fun _ _ => False) ⟨0, 0⟩ ⟨1, 0⟩ :=
  fun ⟨_, _, _, ⟨_, _, h1, h2, h⟩, _⟩ => by cases h1; cases h2; revert h; decide

end FVM.Tests.Memory.Binding.Behave
