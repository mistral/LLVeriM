import Plausible.Gen

/-!
# Generator combinators and biased integer constants

Hand-written generators: every generator here is total and well-formed by
construction, so no property needs a guard and no case is discarded. Integer constants are biased
towards the values where integer semantics changes behaviour: `0`, `1`, `-1`, `INT_MIN`, `INT_MAX`,
`width - 1` and `width` (shift amounts), and their neighbours.
-/

namespace Pbt

open Plausible

/-- A natural number in `[lo, hi]` (`lo` if the range is empty). -/
def natIn (lo hi : Nat) : Gen Nat := do
  if h : lo ≤ hi then return (← Gen.choose Nat lo hi h).val else return lo

/-- `true` with probability `p` percent. -/
def chance (p : Nat) : Gen Bool := return (← natIn 0 99) < p

/-- A uniformly chosen element, or `d` for an empty list. -/
def pickD {α : Type} (d : α) (xs : List α) : Gen α := do
  return xs.getD (← natIn 0 (xs.length - 1)) d

/-- A uniformly chosen element of a non-empty list given as head and tail. -/
def pick {α : Type} (x : α) (xs : List α) : Gen α := pickD x (x :: xs)

/-- A weighted choice among generators; the first one if all weights are `0`. -/
def weighted {α : Type} (g : Gen α) (gs : List (Nat × Gen α)) : Gen α := do
  let total := gs.foldl (· + ·.1) 0
  if total = 0 then return ← g
  let r ← natIn 0 (total - 1)
  let rec go : List (Nat × Gen α) → Nat → Gen α
    | [], _ => g
    | (k, x) :: rest, r => if r < k then x else go rest (r - k)
  go gs r

/-- A random permutation (Fisher–Yates on a list). -/
def shuffle {α : Type} (xs : List α) : Gen (List α) := do
  let mut arr := xs.toArray
  let n := arr.size
  for i in [0:n] do
    let j ← natIn i (n - 1)
    if h : i < arr.size ∧ j < arr.size then
      arr := arr.swap i j h.1 h.2
  return arr.toList

/-- The integer widths of the program generators, biased towards LLVM's common ones. -/
def progWidth : Gen Nat := weighted (pure 32) [(3, pure 1), (3, pure 8), (3, pure 32), (3, pure 64)]

/-- Widths of the value-layer laws: the common ones plus odd and large ones. -/
def lawWidth : Gen Nat :=
  weighted (pure 8) [(3, pure 1), (3, pure 8), (3, pure 32), (3, pure 64),
    (4, pick 2 [3, 5, 7, 13, 16, 24, 33, 48, 63, 65, 128])]

/-- The edge residues of width `w`, as natural numbers in `[0, 2^w)`: `0`, `1`, `-1`, `INT_MIN`,
`INT_MAX`, `w - 1`, `w`, `2`, `-2`, `INT_MIN + 1`. -/
def edgeNats (w : Nat) : List Nat :=
  let m := 2 ^ w
  [0, 1 % m, m - 1, 2 ^ (w - 1) % m, (2 ^ (w - 1) - 1) % m, (w - 1) % m, w % m, 2 % m, (m - 2) % m,
   (2 ^ (w - 1) + 1) % m]

/-- A biased residue of width `w`: `0` (19%), `1` and `-1` (12% each), the other edge residues
(25%), uniform (19%), small (12%). -/
def bitsNat (w : Nat) : Gen Nat :=
  weighted (pure 0) [
    (3, pure 0),
    (2, pure (1 % 2 ^ w)),
    (2, pure (2 ^ w - 1)),
    (4, pickD 0 (edgeNats w)),
    (3, natIn 0 (2 ^ w - 1)),
    (2, natIn 0 (min 17 (2 ^ w - 1)))]

/-- A biased bit vector of width `w`. -/
def bitVec (w : Nat) : Gen (BitVec w) := BitVec.ofNat w <$> bitsNat w

/-- A shift amount of width `w`: mostly in range `[0, w)`, sometimes `w` or beyond. -/
def shiftAmt (w : Nat) : Gen Nat :=
  weighted (pure 0) [(6, natIn 0 (w - 1)), (1, pure (w % 2 ^ w)), (1, bitsNat w)]

/-- The signed reading of a residue of width `w`. -/
def toSigned (w v : Nat) : Int := if 0 < w ∧ 2 ^ (w - 1) ≤ v then (v : Int) - 2 ^ w else v

/-- A spelling of the residue `v` of width `w` as an `.ll` integer literal: unsigned or signed,
and rarely out of range (LLVM truncates literals to the type, `Raw.Value.int`). -/
def spell (w v : Nat) : Gen Int :=
  weighted (pure (v : Int)) [
    (5, pure (toSigned w v)),
    (3, pure (v : Int)),
    (1, pure ((v : Int) + 2 ^ w)),
    (1, pure (toSigned w v - 2 ^ w))]

end Pbt
