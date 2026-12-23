import FVM.Libraries.IEEEFloat.Compare

/-!
# Minimum and maximum

The minimum and maximum operations of IEEE 754-2019 §9.6 order their operands with `−0` before
`+0` (`below`) and return one of them, or a NaN. A NaN result is `.notANumber`: its encoding is
the language's (`NaNPolicy`), from the operands. Two equal operands of the same sign have the
same encoding in a binary format, so the clause's "either x or y" leaves no choice here.

* `minimum`, `maximum`: a NaN when either operand is a NaN.
* `minimumNumber`, `maximumNumber`: the number when the other operand is a NaN, a NaN when both
  are. A signalling NaN raises invalid and is otherwise ignored unless both operands are NaNs.

All four raise invalid exactly when an operand is a signalling NaN (§6.2, §7.2), and no other
flag (`pickOut`).

## Choices

A language may allow more than one result (`MinMaxRule`): either operand for `+0` and `−0`
(IEEE 754-2008's `minNum`, or a flag that ignores the sign of zero), and, for an operation that
ignores NaNs, a NaN or the number for a signalling NaN operand (`SNaNRule`). `minMaxPicks` gives
the results allowed as operands (`none` for a NaN), with the IEEE 754-2019 operation's result
first when the rule allows it, so a language can return an operand's encoding as it is;
`minCands` and `maxCands` give them as flagged values, whose values are the operands decoded.
Under the rule that allows nothing more they are the four operations of IEEE 754-2019
(`minCands_propagate` …); a rule that allows more keeps every result of one that allows less
(`minCands_subset`); every result is an operand or a NaN (`mem_minMaxPicks`,
`val_of_mem_minCands`).

**Credits.** The four operations are IEEE 754-2019's (§9.6), and `MinMaxRule.ieee2008` is
IEEE 754-2008's minNum and maxNum (§5.3.1) (docs: credits, "IEEE floating point").
-/

namespace FVM.IEEEFloat

open Float.Model

/-! ## The order -/

/-- `x` comes before `y` in the order of the minimum and maximum operations: the order of
values, with `−0` before `+0` (IEEE 754-2019 §9.6). False when either is a NaN. -/
def below (fmt : Format) (x y : Bits fmt) : Bool :=
  match compare fmt x y with
  | some .lt => true
  | some .eq => x.msb && !y.msb
  | _ => false

/-- The lesser of two numbers: `y` when it comes before `x`, else `x`. -/
def lesser (fmt : Format) (x y : Bits fmt) : Bits fmt := if below fmt y x then y else x

/-- The greater of two numbers: `y` when `x` comes before it, else `x`. -/
def greater (fmt : Format) (x y : Bits fmt) : Bits fmt := if below fmt x y then y else x

/-! ## IEEE 754-2019 §9.6 -/

/-- The flagged value of a minimum or maximum of `x` and `y` that returns the operand `o`, or a
NaN for `none`: its value, and the invalid flag of a signalling NaN operand (`Out.ofOp`). -/
def pickOut (fmt : Format) (x y : Bits fmt) (o : Option (Bits fmt)) : Out fmt :=
  Out.ofOp fmt [x, y] ((match o with | some z => unpack fmt z | none => .notANumber), {})

/-- The result of an operation that propagates NaNs: a NaN (`none`) if either operand is one,
else the operand `pick` chooses. -/
def propagatePick (fmt : Format) (pick : Bits fmt → Bits fmt → Bits fmt) (x y : Bits fmt) :
    Option (Bits fmt) :=
  if isNaN fmt x || isNaN fmt y then none else some (pick x y)

/-- The result of an operation that ignores NaNs: a NaN (`none`) if both operands are, the number
if one is, else the operand `pick` chooses. -/
def numberPick (fmt : Format) (pick : Bits fmt → Bits fmt → Bits fmt) (x y : Bits fmt) :
    Option (Bits fmt) :=
  if isNaN fmt x then (if isNaN fmt y then none else some y)
  else if isNaN fmt y then some x
  else some (pick x y)

/-- minimum (IEEE 754-2019 §9.6): the lesser operand, `−0` before `+0`; a NaN when either operand
is a NaN. Invalid when an operand is a signalling NaN. -/
def minimum (fmt : Format) (x y : Bits fmt) : Out fmt :=
  pickOut fmt x y (propagatePick fmt (lesser fmt) x y)

/-- maximum (IEEE 754-2019 §9.6): the greater operand, `+0` after `−0`; a NaN when either operand
is a NaN. Invalid when an operand is a signalling NaN. -/
def maximum (fmt : Format) (x y : Bits fmt) : Out fmt :=
  pickOut fmt x y (propagatePick fmt (greater fmt) x y)

/-- minimumNumber (IEEE 754-2019 §9.6): the lesser operand, `−0` before `+0`; the number when the
other operand is a NaN; a NaN when both are. Invalid when an operand is a signalling NaN, which is
otherwise ignored unless both operands are NaNs. -/
def minimumNumber (fmt : Format) (x y : Bits fmt) : Out fmt :=
  pickOut fmt x y (numberPick fmt (lesser fmt) x y)

/-- maximumNumber (IEEE 754-2019 §9.6): the greater operand, `+0` after `−0`; the number when the
other operand is a NaN; a NaN when both are. Invalid when an operand is a signalling NaN, which is
otherwise ignored unless both operands are NaNs. -/
def maximumNumber (fmt : Format) (x y : Bits fmt) : Out fmt :=
  pickOut fmt x y (numberPick fmt (greater fmt) x y)

/-! ## Choices -/

/-- What a signalling NaN operand does to an operation that ignores NaNs, when the other operand
is a number. -/
inductive SNaNRule where
  /-- Ignored, as a quiet NaN is: the number (minimumNumber, IEEE 754-2019 §9.6). -/
  | asQuiet
  /-- A NaN (minNum, IEEE 754-2008 §5.3.1, by its §6.2). -/
  | nan
  /-- Either the number or a NaN. -/
  | either
  deriving DecidableEq, Repr, Inhabited

/-- The results a rule allows when the other operand is the number `a`: `a`, a NaN (`none`), or
both, `a` first. -/
def SNaNRule.picks {α : Type} : SNaNRule → α → List (Option α)
  | .asQuiet, a => [some a]
  | .nan, _ => [none]
  | .either, a => [some a, none]

/-- **FVM's default rule for a signalling NaN** (`MinMaxRule.sNaN`): ignored, as a quiet NaN is
(`asQuiet`). It is the reading of the operations the library gives without choices, IEEE 754-2019's
minimumNumber and maximumNumber (§9.6), so that a rule that sets only `propagate` allows exactly
their result (`minCands_number`). A language whose operation may give a NaN for a signalling NaN
operand names `nan` or `either`. -/
abbrev MinMaxRule.defaultSNaN : SNaNRule := .asQuiet

/-- **FVM's default for `+0` and `−0`** (`MinMaxRule.zeroEither`): no choice, `−0` below `+0`. It is
the reading of the operations the library gives without choices, IEEE 754-2019's four (§9.6), so
that a rule that sets only `propagate` allows exactly their result (`minCands_propagate`,
`minCands_number`). A language that lets either zero come out (IEEE 754-2008's minNum, a flag that
ignores the sign of zero) sets it. -/
abbrev MinMaxRule.defaultZeroEither : Bool := false

/-- The results a language allows a minimum or maximum operation. -/
structure MinMaxRule where
  /-- A NaN operand gives a NaN (minimum, maximum); otherwise a NaN operand is ignored when the
  other operand is a number (minimumNumber, maximumNumber). No default, since IEEE 754-2019 defines
  both operations and they disagree whenever one operand is a NaN and the other a number: either
  default would give a language that meant the other operation a NaN where its operation returns
  the number, or the number where it returns a NaN. -/
  propagate : Bool
  /-- For an operation that ignores NaNs, what a signalling NaN operand does. Default: ignored, as
  a quiet NaN is (`MinMaxRule.defaultSNaN`). -/
  sNaN : SNaNRule := MinMaxRule.defaultSNaN
  /-- With `+0` and `−0`, either operand. Default: no (`MinMaxRule.defaultZeroEither`). -/
  zeroEither : Bool := MinMaxRule.defaultZeroEither
  deriving DecidableEq, Repr

/-- `r` allows every result `s` allows. -/
structure MinMaxRule.Allows (r s : MinMaxRule) : Prop where
  /-- The same rule for NaN operands. -/
  propagate : r.propagate = s.propagate
  /-- The same rule for a signalling NaN, or `either`. -/
  sNaN : r.sNaN = .either ∨ r.sNaN = s.sNaN
  /-- Either zero if `s` allows it. -/
  zeroEither : s.zeroEither = true → r.zeroEither = true

/-- minNum and maxNum of IEEE 754-2008 §5.3.1: a NaN operand ignored when the other is a number,
a signalling one giving a NaN (§6.2), and either zero for `+0` and `−0`, which compare equal. -/
def MinMaxRule.ieee2008 : MinMaxRule := { propagate := false, sNaN := .nan, zeroEither := true }

/-- The results allowed under `r` when an operand is a NaN, as operands (`none` for a NaN). -/
def nanPicks (r : MinMaxRule) (fmt : Format) (x y : Bits fmt) : List (Option (Bits fmt)) :=
  if r.propagate || isNaN fmt x && isNaN fmt y then [none]
  else if isSignaling fmt x || isSignaling fmt y then
    r.sNaN.picks (if isNaN fmt x then y else x)
  else [some (if isNaN fmt x then y else x)]

/-- The results allowed for two numbers: the operand `pick` chooses, then, when `e` lets `+0` and
`−0` give either, the other one. -/
def zeroPicks (e : Bool) (fmt : Format) (pick : Bits fmt → Bits fmt → Bits fmt)
    (x y : Bits fmt) : List (Option (Bits fmt)) :=
  if e && isZero fmt x && isZero fmt y && x != y then
    [some (pick x y), some (if pick x y == x then y else x)]
  else [some (pick x y)]

/-- The results allowed under `r`, as operands (`none` for a NaN), with the IEEE 754-2019
operation's result first when `r` allows it; `pick` chooses between two numbers. -/
def minMaxPicks (r : MinMaxRule) (fmt : Format) (pick : Bits fmt → Bits fmt → Bits fmt)
    (x y : Bits fmt) : List (Option (Bits fmt)) :=
  if isNaN fmt x || isNaN fmt y then nanPicks r fmt x y else zeroPicks r.zeroEither fmt pick x y

/-- The flagged values of a minimum under `r`, with the IEEE 754-2019 operation's result first
when `r` allows it. -/
def minCands (r : MinMaxRule) (fmt : Format) (x y : Bits fmt) : List (Out fmt) :=
  (minMaxPicks r fmt (lesser fmt) x y).map (pickOut fmt x y)

/-- The flagged values of a maximum under `r`, with the IEEE 754-2019 operation's result first
when `r` allows it. -/
def maxCands (r : MinMaxRule) (fmt : Format) (x y : Bits fmt) : List (Out fmt) :=
  (minMaxPicks r fmt (greater fmt) x y).map (pickOut fmt x y)

/-! ## Properties -/

theorem lesser_eq {fmt : Format} (x y : Bits fmt) : lesser fmt x y = x ∨ lesser fmt x y = y := by
  unfold lesser; split <;> simp

theorem greater_eq {fmt : Format} (x y : Bits fmt) :
    greater fmt x y = x ∨ greater fmt x y = y := by
  unfold greater; split <;> simp

/-! ### The operations without choices -/

theorem minMaxPicks_propagate {fmt : Format} (s : SNaNRule)
    (pick : Bits fmt → Bits fmt → Bits fmt) (x y : Bits fmt) :
    minMaxPicks { propagate := true, sNaN := s } fmt pick x y = [propagatePick fmt pick x y] := by
  unfold minMaxPicks nanPicks zeroPicks propagatePick
  cases isNaN fmt x <;> cases isNaN fmt y <;> simp

theorem minMaxPicks_number {fmt : Format} (pick : Bits fmt → Bits fmt → Bits fmt)
    (x y : Bits fmt) :
    minMaxPicks { propagate := false } fmt pick x y = [numberPick fmt pick x y] := by
  unfold minMaxPicks nanPicks zeroPicks numberPick SNaNRule.picks
  cases isNaN fmt x <;> cases isNaN fmt y <;> simp

/-- Without choices, `minCands` is `minimum` when NaNs propagate. -/
theorem minCands_propagate {fmt : Format} (x y : Bits fmt) :
    minCands { propagate := true } fmt x y = [minimum fmt x y] := by
  rw [minCands, minMaxPicks_propagate]; rfl

/-- Without choices, `maxCands` is `maximum` when NaNs propagate. -/
theorem maxCands_propagate {fmt : Format} (x y : Bits fmt) :
    maxCands { propagate := true } fmt x y = [maximum fmt x y] := by
  rw [maxCands, minMaxPicks_propagate]; rfl

/-- Without choices, `minCands` is `minimumNumber` when NaNs are ignored. -/
theorem minCands_number {fmt : Format} (x y : Bits fmt) :
    minCands { propagate := false } fmt x y = [minimumNumber fmt x y] := by
  rw [minCands, minMaxPicks_number]; rfl

/-- Without choices, `maxCands` is `maximumNumber` when NaNs are ignored. -/
theorem maxCands_number {fmt : Format} (x y : Bits fmt) :
    maxCands { propagate := false } fmt x y = [maximumNumber fmt x y] := by
  rw [maxCands, minMaxPicks_number]; rfl

/-! ### Every result is an operand or a NaN -/

theorem SNaNRule.mem_picks {α : Type} {s : SNaNRule} {a : α} {o : Option α}
    (h : o ∈ s.picks a) : o = some a ∨ o = none := by
  cases s <;> simp [SNaNRule.picks] at h <;> simp [h]

theorem mem_nanPicks {r : MinMaxRule} {fmt : Format} {x y : Bits fmt} {o : Option (Bits fmt)}
    (h : o ∈ nanPicks r fmt x y) : o = some x ∨ o = some y ∨ o = none := by
  unfold nanPicks at h
  by_cases h1 : (r.propagate || isNaN fmt x && isNaN fmt y) = true
  · rw [ite_eq_left h1, List.mem_singleton] at h
    exact .inr (.inr h)
  · rw [ite_eq_right h1] at h
    by_cases h2 : (isSignaling fmt x || isSignaling fmt y) = true
    · rw [ite_eq_left h2] at h
      rcases SNaNRule.mem_picks h with h | h
      · rw [h]; split <;> simp
      · exact .inr (.inr h)
    · rw [ite_eq_right h2, List.mem_singleton] at h
      rw [h]; split <;> simp

theorem mem_zeroPicks {e : Bool} {fmt : Format} {pick : Bits fmt → Bits fmt → Bits fmt}
    {x y : Bits fmt} {o : Option (Bits fmt)} (hp : pick x y = x ∨ pick x y = y)
    (h : o ∈ zeroPicks e fmt pick x y) : o = some x ∨ o = some y := by
  unfold zeroPicks at h
  by_cases hc : (e && isZero fmt x && isZero fmt y && x != y) = true
  · rw [ite_eq_left hc, List.mem_cons, List.mem_singleton] at h
    rcases h with h | h <;> rw [h]
    · rcases hp with he | he <;> rw [he] <;> simp
    · split <;> simp
  · rw [ite_eq_right hc, List.mem_singleton] at h
    rw [h]; rcases hp with he | he <;> rw [he] <;> simp

/-- Every result allowed is an operand or a NaN, when `pick` chooses an operand. -/
theorem mem_minMaxPicks {r : MinMaxRule} {fmt : Format} {pick : Bits fmt → Bits fmt → Bits fmt}
    {x y : Bits fmt} {o : Option (Bits fmt)} (hp : pick x y = x ∨ pick x y = y)
    (h : o ∈ minMaxPicks r fmt pick x y) : o = some x ∨ o = some y ∨ o = none := by
  unfold minMaxPicks at h
  by_cases hc : (isNaN fmt x || isNaN fmt y) = true
  · rw [ite_eq_left hc] at h; exact mem_nanPicks h
  · rw [ite_eq_right hc] at h; exact (mem_zeroPicks hp h).elim .inl (fun h => .inr (.inl h))

/-- Every flagged value of a minimum is an operand or a NaN. -/
theorem val_of_mem_minCands {r : MinMaxRule} {fmt : Format} {x y : Bits fmt} {o : Out fmt}
    (h : o ∈ minCands r fmt x y) :
    o.val = unpack fmt x ∨ o.val = unpack fmt y ∨ o.val = .notANumber := by
  simp only [minCands, List.mem_map] at h
  obtain ⟨p, hp, rfl⟩ := h
  rcases mem_minMaxPicks (lesser_eq x y) hp with rfl | rfl | rfl <;> simp [pickOut, Out.ofOp]

/-- Every flagged value of a maximum is an operand or a NaN. -/
theorem val_of_mem_maxCands {r : MinMaxRule} {fmt : Format} {x y : Bits fmt} {o : Out fmt}
    (h : o ∈ maxCands r fmt x y) :
    o.val = unpack fmt x ∨ o.val = unpack fmt y ∨ o.val = .notANumber := by
  simp only [maxCands, List.mem_map] at h
  obtain ⟨p, hp, rfl⟩ := h
  rcases mem_minMaxPicks (greater_eq x y) hp with rfl | rfl | rfl <;> simp [pickOut, Out.ofOp]

/-! ### A rule that allows more keeps every result -/

private theorem ite_subset_ite {α : Type} {c : Prop} [Decidable c] {a b a' b' : List α}
    (ha : a ⊆ a') (hb : b ⊆ b') : (if c then a else b) ⊆ (if c then a' else b') := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]; exact ha
  · rw [ite_eq_right hc, ite_eq_right hc]; exact hb

theorem SNaNRule.picks_subset {α : Type} {r s : SNaNRule} (h : r = .either ∨ r = s) (a : α) :
    s.picks a ⊆ r.picks a := by
  rcases h with rfl | rfl
  · cases s <;> simp [SNaNRule.picks]
  · exact List.Subset.refl _

theorem zeroPicks_subset {e e' : Bool} {fmt : Format} {pick : Bits fmt → Bits fmt → Bits fmt}
    {x y : Bits fmt} (h : e = true → e' = true) :
    zeroPicks e fmt pick x y ⊆ zeroPicks e' fmt pick x y := by
  cases e
  · intro o ho
    unfold zeroPicks at ho ⊢
    simp at ho
    rw [ho]; split <;> simp
  · obtain rfl := h rfl
    exact List.Subset.refl _

/-- A rule that allows more keeps every result of one that allows less. -/
theorem minMaxPicks_subset {r s : MinMaxRule} (h : r.Allows s) {fmt : Format}
    (pick : Bits fmt → Bits fmt → Bits fmt) (x y : Bits fmt) :
    minMaxPicks s fmt pick x y ⊆ minMaxPicks r fmt pick x y := by
  unfold minMaxPicks nanPicks
  rw [h.propagate]
  exact ite_subset_ite
    (ite_subset_ite (List.Subset.refl _)
      (ite_subset_ite (SNaNRule.picks_subset h.sNaN _) (List.Subset.refl _)))
    (zeroPicks_subset h.zeroEither)

/-- A rule that allows more keeps every flagged value of a minimum of one that allows less. -/
theorem minCands_subset {r s : MinMaxRule} (h : r.Allows s) {fmt : Format} (x y : Bits fmt) :
    minCands s fmt x y ⊆ minCands r fmt x y :=
  List.map_subset _ (minMaxPicks_subset h _ x y)

/-- A rule that allows more keeps every flagged value of a maximum of one that allows less. -/
theorem maxCands_subset {r s : MinMaxRule} (h : r.Allows s) {fmt : Format} (x y : Bits fmt) :
    maxCands s fmt x y ⊆ maxCands r fmt x y :=
  List.map_subset _ (minMaxPicks_subset h _ x y)

end FVM.IEEEFloat
