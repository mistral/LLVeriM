import FVM.Core.Choice.Decoders

/-!
# Tests for `FVM.Core.Choice.Decoders`

The decoders at concrete allowed sets, and their commands run at a concrete oracle:

* each decoder computes (`#guard`);
* **landing in the set**: every answer decodes into the allowed set, checked on a range of answers
  and applied (`decLe_le`, `decGe_range`, `decList_mem`); a decoder makes its set non-empty
  (`allowed_nonempty`);
* **onto**: every allowed value is the decoding of some answer, checked on the whole allowed set
  for `decLe`, `decGe`, `decFin`, `decBool` and `decList`, and applied (`decFin_surj`,
  `decBool_surj`, `decBV_surj`, `decLe_surj`, `decGe_surj`, `decList_surj`), and its use
  (`decode_complete`): a property of every answer holds of every allowed value; without
  surjectivity it does not;
* the commands read their own oracle at their own counter, and are the decoder mapped over `choose`
  (`decode_id`, `decode_eq_map`).

The commands run over an `Option` base, not `SemM`: they are generic in the base monad, and this
module imports no `SemM`. The specifications over the allowed values are tested in `DecoderSpecs`.
-/

namespace FVM.Tests.Core.Choice.Decoders

open FVM

/-! ## The decoders compute -/

#guard decBool 0 == false && decBool 1 == true && decBool 7 == true
#guard (decFin 3 (by decide) 7).val == 1
#guard decBV 8 300 == 44#8
#guard decLe 4 13 == 3
#guard decGe 4 10 13 == 10 && decGe 4 10 3 == 7
-- a list of candidates, cyclically, the head at index 0 (`decList_zero`)
#guard decList 'a' ['b', 'c'] 0 == 'a' && decList 'a' ['b', 'c'] 4 == 'b'
#guard decList 7 [] 5 == 7

/-! ## Landing in the allowed set -/

-- Every answer less than 50 lands in the set.
#guard (List.range 50).all fun n => decLe 4 n ≤ 4
#guard (List.range 50).all fun n => 4 ≤ decGe 4 10 n && decGe 4 10 n ≤ 10

example (n : Nat) : decLe 4 n ≤ 4 := decLe_le 4 n
example (n : Nat) : 4 ≤ decGe 4 10 n ∧ decGe 4 10 n ≤ 10 := decGe_range 4 10 n (by decide)
example : ∀ n, decList 3 [5, 8] n ≤ 8 := fun n => by
  have := decList_mem 3 [5, 8] n; simp at this; omega

/-- A decoder that lands in a set makes it non-empty. -/
example : ∃ v, 4 ≤ v ∧ v ≤ 10 :=
  allowed_nonempty (decGe 4 10) _ fun n => decGe_range 4 10 n (by decide)

/-- Hence no decoder lands in the empty set. -/
example (dec : Nat → Nat) : ¬ ∀ n, (fun _ => False) (dec n) := fun h =>
  (allowed_nonempty dec _ h).elim fun _ hv => hv

/-! ## Onto the allowed set -/

-- Every allowed value is reached by an answer less than the size of the set.
#guard (List.range 5).all fun v => (List.range 5).any fun n => decLe 4 n == v
#guard (List.range 7).all fun v => (List.range 7).any fun n => decGe 4 10 n == 4 + v
#guard (List.finRange 3).all fun v => (List.range 3).any fun n => decFin 3 (by decide) n == v
#guard [false, true].all fun b => (List.range 2).any fun n => decBool n == b
#guard [3, 5, 8].all fun v => (List.range 3).any fun n => decList 3 [5, 8] n == v

example : ∃ n, decFin 3 (by decide) n = ⟨2, by decide⟩ := decFin_surj 3 (by decide) _
example : ∃ n, decBool n = true := decBool_surj true
example (v : BitVec 8) : ∃ n, decBV 8 n = v := decBV_surj 8 v
example : ∃ n, decLe 4 n = 3 := decLe_surj 4 3 (by decide)
example : ∃ n, decGe 4 10 n = 9 := decGe_surj 4 10 9 (by decide) (by decide)
example (v : Nat) (h : v ∈ [3, 5, 8]) : ∃ n, decList 3 [5, 8] n = v := decList_surj h

/-- With a decoder onto the set (`decode_complete`), a property of every answer holds of every
allowed value. -/
example : ∀ v, v ≤ 4 → v * 2 ≤ 8 :=
  decode_complete (decLe 4) (· ≤ 4) (decLe_surj 4) (fun v => v * 2 ≤ 8)
    (fun n => by have := decLe_le 4 n; omega)

example : ∀ v, 4 ≤ v ∧ v ≤ 10 → v ≠ 11 :=
  decode_complete (decGe 4 10) (fun v => 4 ≤ v ∧ v ≤ 10)
    (fun v hv => decGe_surj 4 10 v hv.1 hv.2) (· ≠ 11)
    (fun n => by have := decGe_range 4 10 n (by decide); omega)

/-- A decoder that lands in `[0, 4]` but is not onto it: it decodes every answer to `0`. -/
def onlyZero (_ : Nat) : Nat := 0

/-- Surjectivity is needed: with `onlyZero`, "the value is `0`" holds of every answer, but not of
every allowed value. -/
example : (∀ n, onlyZero n ≤ 4) ∧ (∀ n, onlyZero n = 0) ∧ ¬ ∀ v, v ≤ 4 → v = 0 :=
  ⟨fun _ => Nat.zero_le _, fun _ => rfl, fun h => absurd (h 1 (by decide)) (by decide)⟩

/-! ## The decoders' commands at a concrete oracle -/

/-- A monad without `T`: the oracle reader, outcomes and the counters over `Option`. -/
abbrev M := ReaderT Orc (ExceptT Unit (StateT Ticks Option))

def orc : Orc := ⟨fun i => 10 + i, fun i => 20 + i⟩

/-- Each decoded choice reads its own oracle at its own counter. -/
def three : M (Bool × Nat × BitVec 4) := do
  let b ← chooseBool .int
  let n ← chooseLe .env 5
  let v ← chooseBV .int 4
  pure (b, n, v)

#guard (match (three orc).run {} with
  | some (.ok r, t) => some (r, t)
  | _ => none) == some ((false, 2, 11#4), { int := 2, env := 1 })

/-- The identity decoder is `choose`, by definition. -/
example : (decode .int id : M Nat) = choose .int := decode_id .int

/-- A decoded choice is the decoder mapped over `choose`, at a lawful base. -/
example : (chooseLe .env 5 : M Nat) = decLe 5 <$> choose .env := decode_eq_map .env (decLe 5)

#guard (match ((decLe 5 <$> choose .env : M Nat) orc).run {} with
  | some (.ok r, t) => some (r, t)
  | _ => none) == some (2, { env := 1 })

end FVM.Tests.Core.Choice.Decoders
