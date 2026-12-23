import FVM.Core.Trace.Map

/-!
# Tests for `FVM.Core.Trace.Map`

Mapping the events of concrete runs, halted and diverging, and its commutation with `iter`; the
known prefixes of a stream; the filter on a finite trace, on a stream with a gap (the map keeps
what follows it, the filter stops at it), and along a chain.
-/

open Lean.Order

namespace FVM.Tests.Core.Trace.Map

open FVM

/-! ## Mapping every event -/

#guard (Str.ofList [1, 2, 3]).map (· * 10) 1 == some 20
#guard (Str.ofList [1, 2, 3]).map (· * 10) 3 == none
#guard ((T.ret [1, 2] true : T Nat Bool).mapEv (· + 1)).toOption == some ([2, 3], true)

/-- A diverging run stays diverging, with the mapped stream. -/
example (s : Str Nat) : (T.div s : T Nat Unit).mapEv (· + 1) = .div (s.map (· + 1)) := rfl

/-- A countdown that emits each value it leaves. -/
def step (n : Nat) : T Nat (Nat ⊕ Unit) :=
  if n = 0 then pure (.inr ()) else T.ret [n] (.inl (n - 1))

/-- Tagging the events of the loop's run is running the loop with tagged events. -/
example (n : Nat) : T.mapEv (fun k => (0, k)) (iter step n) =
    iter (fun s => T.mapEv (fun k => (0, k)) (step s)) n :=
  (T.mapEv_iterMorph _).map_iter step n

#guard (T.mapEv (· * 2) (iter step 3)).toOption == some ([6, 4, 2], ())

/-! ## Known prefixes -/

#guard Str.take? (Str.ofList [1, 2, 3]) 2 == some [1, 2]
#guard Str.take? (Str.ofList [1, 2, 3]) 4 == none

/-- A stream known at every index but `1`. -/
def gappy : Str Nat := fun n => if n = 1 then none else some n

#guard Str.take? gappy 1 == some [0]
#guard Str.take? gappy 3 == none

/-! ## Filtering -/

/-- On a finite trace, the list's `filterMap`. -/
example : Str.filterMap (fun n => if n % 2 = 0 then some n else none) (Str.ofList [1, 2, 3, 4]) =
    Str.ofList [2, 4] := by
  rw [Str.filterMap_ofList]; rfl

/-- On a stream without gaps, filtering through a total map is the map. -/
example (f : Nat → Nat) (s : Str Nat) (hs : s.GapFree) :
    Str.filterMap (fun e => some (f e)) s = s.map f :=
  Str.filterMap_of_total hs fun _ _ _ => rfl

/-- On a stream with a gap, the map keeps what follows the gap... -/
example : gappy.map id 2 = some 2 := rfl

/-- ...and the filter does not: no known prefix reaches past the gap. -/
example : Str.filterMap some gappy 2 = none := by
  cases h : Str.filterMap some gappy 2 with
  | none => rfl
  | some x =>
    obtain ⟨n, l, hl, hx⟩ := Str.filterMap_apply.mp h
    rw [List.filterMap_some] at hx
    have hn := Str.take?_length hl
    have h2 := (List.getElem?_eq_some_iff.mp hx).1
    have h1 : l[1]? = none := (Str.take?_get hl 1 (by omega)).trans (by simp [gappy])
    rw [List.getElem?_eq_none_iff] at h1
    omega

/-- The filter's image has no gap, whatever the stream. -/
example : (Str.filterMap some gappy).GapFree := Str.filterMap_gapFree _ _

/-- A filter that keeps nothing has the empty image. -/
example (s : Str Nat) : Str.filterMap (fun _ => (none : Option Nat)) s = Str.empty :=
  Str.filterMap_of_none fun _ _ _ => rfl

/-- Continuity: the image of a chain's supremum extends the image of every element. -/
example (f : Nat → Option Nat) {c : Str Nat → Prop} (hc : chain c) {s : Str Nat} (hs : c s) :
    Str.filterMap f s ⊑ Str.filterMap f (CCPO.csup hc) := by
  rw [Str.filterMap_csup]
  exact le_csup (Str.chain_filterMap f hc) ⟨s, hs, rfl⟩

end FVM.Tests.Core.Trace.Map
