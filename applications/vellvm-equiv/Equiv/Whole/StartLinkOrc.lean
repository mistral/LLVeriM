import Equiv.Whole.StartLink

/-!
# The start link's oracle translation `o ↦ o'`

**Every statement proved below; no `sorry`.**

`StartLink.startLink_stmt` concludes `∀ o, LibOk m file o → ∃ o', LibOk m file o' ∧ ObsSame …`. The
witness `o'` is given here as `orcPrime m lm file o` (the simulation `R` consumes, which the
development also checked on runs).

## Why `o'` is not `o`

`withStart (startOf m lm file) o` already hands the program's draws `o`'s answers at the program's
own indices: `skipOwn` answers the link's own placements (`startDraws`) `0`, and reads `o` at
`q - #{own < q}` elsewhere (StartLink.lean:104). But the link places blocks of its own first (its
globals, `errno` among them, the start function's code and label blocks, the start built-ins' code
blocks), so the bump floor (`Mem.floor`, Mem.lean:564) and the alive ranges of the linked run differ
from the unlinked run's, and a placement whose answer `c` is not taken as it is (`Mem.place`,
Mem.lean:577: `c` not `Static`, e.g. `0`, or `c` below the high-water mark and inadmissible) decodes
to another address on each side. `o'` therefore answers each of the unlinked run's placements with
the address the **linked** run placed there, so the program's addresses are equal on both sides.

## The definition

* `placedFuel fuel m lm file o`: the linked run's placements within `fuel` machine steps, as pairs
  (unlinked internal index, address). A machine position `q` of the linked run that is not one of
  the link's own (`startDraws`) is the unlinked index `q - #{own < q}` (`unlinkIdx`, as `skipOwn`).
  The block of a step is matched to a position as the differential runs' E3 check does: a step
  that places `k` blocks read their addresses last (`Mem.alloc` after `allocOk`); the set-up reads
  one position per block. A step whose blocks cannot be so matched is counted (`PlacedRun.unmatched`)
  and gives no pair. Computable (the harness's form).
* `placed m lm file o : Nat → Option Nat`: the same at any fuel that reaches the index.
* `orcOf o pl`: answers index `i` with `x` when `pl i = some x` and `x ≠ 1`, with `0` when `x = 1`,
  and with `o.int i` when `pl i = none`; the environment oracle is `o`'s.
* `orcPrime m lm file o := orcOf o (placed m lm file o)`; `orcPrimeFuel fuel …` with `placedFuel`.

**The address-1 corner (`addr1_witness`).** `Mem.place` can return `1`: answer `c` inadmissible,
`align = 1`, and the floor candidate `alignUp 16 floor` inadmissible (overlapping an alive block, or
below the high-water mark), so `Layout.decode` takes its `align` candidate, `1`. `LibOk` forbids the
answer `1`, so `o'` cannot replay it; it answers `0`, whose decoding on the
unlinked side is `1` too (`place_zero_align1`) unless `errno` is the floor candidate's only obstacle,
the residual `R` carries.

## Statements

* (i) `orcOf_int_cases_stmt`: every answer of `o'` is `o`'s, or the image of a placed address
  (`x`, or `0` for `x = 1`); `orcOf_int_ne_one_stmt`: no answer is `1` when no answer of `o` is.
* (ii) `orcOf_env_stmt` (`o'.env = o.env`) and `withStart_env_skip_stmt`: `o.env` is the linked
  run's environment oracle with `withStart`'s start slice removed.
* `libOk_orcOf_stmt`: `LibOk m file o → LibOk m file (orcOf o pl)`, for every `pl`; so for
  `orcPrime` and `orcPrimeFuel`.
* `place_self_stmt`: an address `x` that is `Static` and at or above the high-water mark or
  admissible against the rivals is placed at `x` on answer `x`; `admissible_mono_stmt`: admissibility
  against a superset of the rivals gives it against the subset (the unlinked rivals are the linked
  ones without the link's blocks).
* `place_zero_align1_stmt` and `addr1_witness_stmt`.
* **Fuel independence**: `placedRun_out_mono_stmt` (more fuel extends the pairs; the
  machine step never diverges, `machineT_total`), `placedMapFuel_mono_stmt` (a placement found at
  some fuel is kept at every larger fuel) and `placed_iff_stmt` (`placed … i = some x` iff some
  fuel's map has `x` at `i`, so the fuel `Classical.choose` picks does not matter).
* **The matching rule** (`close_spec_stmt`): exactly which pairs a step appends, and when it is
  counted unmatched. This is the bookkeeping only: that the `j`-th new block of a placing step was
  placed on the step's `j`-th of its last `k` draws is a fact of the semantics, which R's place
  lemma supplies; `place_match` checks it per run.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLink (withStart startOf StartState)

namespace Equiv.Whole.StartLinkOrc
set_option autoImplicit false

/-! ## The translation, generic in the placements -/

/-- **`o` with the placements `pl` replayed**: index `i` answers the placed address `x`, or `0` when
`x = 1` (an answer `LibOk` forbids); an index with no placement answers `o`'s. -/
def orcOf (o : Orc) (pl : Nat → Option Nat) : Orc :=
  { int := fun i => match pl i with
      | some x => if x = 1 then 0 else x
      | none => o.int i,
    env := o.env }

/-! ## The linked run's placements -/

/-- The unlinked internal index of the linked machine position `q`: none for the link's own
placements (`own`), else `q - #{own < q}` (`StartLink.skipOwn`). -/
def unlinkIdx (own : List Nat) (q : Nat) : Option Nat :=
  if own.contains q then none else some (q - (own.filter (· < q)).length)

/-- How many of the newest blocks a step's summary keeps the addresses of. -/
def window : Nat := 16

/-- A configuration's summary, taken before its step: the internal counter, the number of blocks,
and the addresses of the newest `window` blocks. -/
structure Snap where
  t : Nat
  b : Nat
  addrs : Array Nat

/-- The summary of a state, keeping the addresses of its newest `w` blocks. -/
def snapSt (w : Nat) (s : St) : Snap :=
  let bs := s.mem.blocks
  { t := s.ticks.int, b := bs.size,
    addrs := (bs.extract (bs.size - min w bs.size) bs.size).map (·.addr.toNat) }

/-- The placements found so far, as (machine position, address), the open step's counter and
block count, and the steps whose blocks could not be matched to positions. -/
structure PlacedRun where
  out : Array (Nat × Nat) := #[]
  pend : Nat × Nat := (0, 0)
  unmatched : Nat := 0

/-- Close the open step at the summary `s` of the configuration after it: its `k` new blocks read
the last `k` positions (as the differential runs' E3 check does). -/
def PlacedRun.close (a : PlacedRun) (s : Snap) : PlacedRun :=
  let t0 := a.pend.1
  let b0 := a.pend.2
  let k := s.b - b0
  if k = 0 then { a with pend := (s.t, s.b) }
  else if k ≤ s.t - t0 ∧ k ≤ s.addrs.size then
    let base := s.addrs.size - k
    { out := (List.range k).foldl (fun o i => o.push (s.t - k + i, s.addrs.getD (base + i) 0)) a.out,
      pend := (s.t, s.b), unmatched := a.unmatched }
  else { a with pend := (s.t, s.b), unmatched := a.unmatched + 1 }

/-- **The linked run's placements within `fuel` machine steps** (`runLinked`'s run: the set-up
`initModule lm`, then the machine from the start function), as machine positions and addresses,
and the count of unmatched steps. -/
def placedRun (fuel : Nat) (m lm : Module) (file : String) (o : Orc) : PlacedRun :=
  haveI : Who := Who.main
  let o1 := withStart (startOf m lm file) o
  match (Equiv.Whole.mainSetupG (H := Mem) lm (Start.startFn lm) (pure [])).run o1 St.init with
  | .ret _ (.ok c, s) =>
    let a0 : PlacedRun := { pend := (0, St.init.mem.blocks.size) }
    let a1 := a0.close (snapSt s.mem.blocks.size s)
    let (h, a2) := FVM.Exec.loop (machineT {} lm o1) (fun x => snapSt window x.2)
      (fun a sn _ => a.close sn) fuel #[] a1 (.call c rootStack, s)
    match h with
    | .done _ y => a2.close (snapSt window y.2)
    | .outOfFuel _ x => a2.close (snapSt window x.2)
    | .stuck _ => a2
  | _ => {}

/-- **The placements, by unlinked internal index**: `placedRun`'s pairs whose position is not one
of the link's own, re-indexed by `unlinkIdx`. The witness checks (i) against. -/
def placedFuel (fuel : Nat) (m lm : Module) (file : String) (o : Orc) : Array (Nat × Nat) :=
  (placedRun fuel m lm file o).out.filterMap fun (q, x) =>
    (unlinkIdx (startOf m lm file).own q).map (·, x)

/-- `placedFuel` as a map (the first pair of an index wins). -/
def placedMapFuel (fuel : Nat) (m lm : Module) (file : String) (o : Orc) : Std.HashMap Nat Nat :=
  (placedFuel fuel m lm file o).foldl (fun h (i, x) => h.insertIfNew i x) {}

/-- **The placements at any fuel**: the address of index `i` at some fuel that reaches it. -/
noncomputable def placed (m lm : Module) (file : String) (o : Orc) (i : Nat) : Option Nat :=
  open Classical in
  if h : ∃ fuel x, (placedMapFuel fuel m lm file o)[i]? = some x then
    some (Classical.choose (Classical.choose_spec h))
  else none

/-- **The translation `o ↦ o'`** (startlink's witness). -/
noncomputable def orcPrime (m lm : Module) (file : String) (o : Orc) : Orc :=
  orcOf o (placed m lm file o)

/-- **The translation at a fuel** (computable; `orcPrime`). Bind it once per oracle:
each call runs the linked run. -/
def orcPrimeFuel (fuel : Nat) (m lm : Module) (file : String) (o : Orc) : Orc :=
  let h := placedMapFuel fuel m lm file o
  orcOf o (fun i => h[i]?)

/-! ## The address-1 corner -/

/-- Two blocks placed from the empty memory: 16 bytes aligned 16 at `32`, then 8 bytes aligned 8 at
`16` (a high answer, then a low one; both `LibOk`). Floor `24`, high-water mark `48`. -/
def addr1Mem : Mem :=
  let m1 := ((Mem.empty.alloc 16 16 .global .alive 32).toOption.map (·.2)).getD Mem.empty
  ((m1.alloc 8 8 .global .alive 16).toOption.map (·.2)).getD Mem.empty

/-! ## Statements -/

/-- (i) Every answer of `orcOf o pl` is `o`'s (no placement) or the image of a placed address. -/
def orcOf_int_cases_stmt : Prop :=
  ∀ (o : Orc) (pl : Nat → Option Nat) (i : Nat),
    (pl i = none ∧ (orcOf o pl).int i = o.int i) ∨
    ∃ x, pl i = some x ∧ (orcOf o pl).int i = if x = 1 then 0 else x

/-- (i) No answer is `1` when no answer of `o` is. -/
def orcOf_int_ne_one_stmt : Prop :=
  ∀ (o : Orc) (pl : Nat → Option Nat), (∀ n, o.int n ≠ 1) → ∀ i, (orcOf o pl).int i ≠ 1

/-- (ii) The environment oracle is `o`'s. -/
def orcOf_env_stmt : Prop :=
  ∀ (o : Orc) (pl : Nat → Option Nat), (orcOf o pl).env = o.env

/-- (ii) `o.env` is `withStart`'s environment oracle with the start slice removed. -/
def withStart_env_skip_stmt : Prop :=
  ∀ (st : StartState) (o : Orc) (i : Nat),
    (withStart st o).env (if i < st.skip then i else i + st.env.length) = o.env i

/-- **`LibOk` carries over**, for every placement map. -/
def libOk_orcOf_stmt : Prop :=
  ∀ (m : Module) (file : String) (o : Orc) (pl : Nat → Option Nat),
    LibOk m file o → LibOk m file (orcOf o pl)

/-- An address that is `Static` and at or above the high-water mark, or admissible against the
rivals, is placed at itself on that answer. -/
def place_self_stmt : Prop :=
  ∀ (m : Mem) (live : Live) (size align x : Nat), Layout.Static Mem.layout size align x →
    (m.hwm ≤ x ∨ Layout.Admissible Mem.layout (m.rivals live) size align x) →
    m.place live size align x = some x

/-- Admissibility against `occ` gives it against any `occ'` whose ranges are among `occ`'s. -/
def admissible_mono_stmt : Prop :=
  ∀ (occ occ' : List Layout.Range) (size align x : Nat), (∀ r ∈ occ', r ∈ occ) →
    Layout.Admissible Mem.layout occ size align x → Layout.Admissible Mem.layout occ' size align x

/-- **Answer `0` for an align-1 block whose floor candidate is out**: the
decoding is the `align` candidate `1` when it is admissible. -/
def place_zero_align1_stmt : Prop :=
  ∀ (m : Mem) (live : Live) (size : Nat),
    let f := Layout.alignUp (Nat.lcm 1 Mem.layout.maxAlign) m.floor
    ¬ (Layout.Static Mem.layout size 1 f ∧ m.hwm ≤ f) →
    ¬ Layout.Admissible Mem.layout (m.rivals live) size 1 f →
    Layout.Admissible Mem.layout (m.rivals live) size 1 1 →
    m.place live size 1 0 = some 1

/-- **The corner is reached**: a 4-byte align-1 block placed at answer `0` in `addr1Mem` lands at
address `1`. -/
def addr1_witness_stmt : Prop := addr1Mem.place .alive 4 1 0 = some 1

/-! ### Fuel independence and the matching rule -/

/-- **The placements only grow with fuel**: `placedRun`'s pairs at more fuel extend those at less
(the machine step never diverges, `machineT_total`, and `close` only pushes). -/
def placedRun_out_mono_stmt : Prop :=
  ∀ (fuel fuel' : Nat), fuel ≤ fuel' → ∀ (m lm : Module) (file : String) (o : Orc),
    ∃ t, (placedRun fuel' m lm file o).out.toList = (placedRun fuel m lm file o).out.toList ++ t

/-- **A placement found at some fuel is kept at every larger fuel** (the first pair of an index
wins). -/
def placedMapFuel_mono_stmt : Prop :=
  ∀ (fuel fuel' : Nat), fuel ≤ fuel' → ∀ (m lm : Module) (file : String) (o : Orc) (i x : Nat),
    (placedMapFuel fuel m lm file o)[i]? = some x → (placedMapFuel fuel' m lm file o)[i]? = some x

/-- **`placed` does not depend on the fuel `Classical.choose` picks**: it is `x` exactly when some
fuel's map has `x` at `i`. -/
def placed_iff_stmt : Prop :=
  ∀ (m lm : Module) (file : String) (o : Orc) (i x : Nat),
    placed m lm file o i = some x ↔ ∃ fuel, (placedMapFuel fuel m lm file o)[i]? = some x

/-- **The matching rule, as `close` keys it.** A step whose summary after it has `k = s.b - b0 > 0`
new blocks, with `k ≤ s.t - t0` and `k ≤ s.addrs.size`, appends the pairs
`(s.t - k + j, address of new block j)` for `j < k`, in block order: block `j` is keyed to the
step's `j`-th of its last `k` internal draws. Otherwise the step is counted in `unmatched` and
appends nothing; a step with no new block appends nothing. In every case the open step moves to
`(s.t, s.b)`. That a placing step's `j`-th new block *is* placed on that draw is the semantics'
fact, not this bookkeeping's: R's place lemma supplies it, and `place_match` checks it
per run. -/
def close_spec_stmt : Prop :=
  ∀ (a : PlacedRun) (s : Snap),
    let k := s.b - a.pend.2
    (a.close s).pend = (s.t, s.b) ∧
    (k = 0 → (a.close s).out = a.out ∧ (a.close s).unmatched = a.unmatched) ∧
    (0 < k → k ≤ s.t - a.pend.1 ∧ k ≤ s.addrs.size →
      (a.close s).out.toList = a.out.toList ++ (List.range k).map (fun j =>
        (s.t - k + j, s.addrs.getD (s.addrs.size - k + j) 0)) ∧
      (a.close s).unmatched = a.unmatched) ∧
    (0 < k → ¬ (k ≤ s.t - a.pend.1 ∧ k ≤ s.addrs.size) →
      (a.close s).out = a.out ∧ (a.close s).unmatched = a.unmatched + 1)

end Equiv.Whole.StartLinkOrc

/-! ## Proofs -/

namespace Equiv.Whole.StartLinkOrc

theorem orcOf_int_cases : orcOf_int_cases_stmt := by
  intro o pl i
  cases h : pl i with
  | none => exact .inl ⟨rfl, by simp [orcOf, h]⟩
  | some x => exact .inr ⟨x, rfl, by simp [orcOf, h]⟩

theorem orcOf_int_ne_one : orcOf_int_ne_one_stmt := by
  intro o pl ho i
  simp only [orcOf]
  split
  · split <;> omega
  · exact ho i

theorem orcOf_env : orcOf_env_stmt := fun _ _ => rfl

theorem withStart_env_skip : withStart_env_skip_stmt := by
  intro st o i
  simp only [withStart]
  by_cases h : i < st.skip
  · simp [h]
  · simp only [h, if_false]
    rw [if_neg (by omega), if_neg (by omega)]
    congr 1; omega

theorem libOk_orcOf : libOk_orcOf_stmt := fun _ _ _ pl h =>
  ⟨orcOf_int_ne_one _ pl h.1, h.2⟩

theorem admissible_mono : admissible_mono_stmt := by
  intro occ occ' size align x hsub h
  exact ⟨h.toStatic, fun r hr => h.disjoint r (hsub r hr)⟩

theorem place_self : place_self_stmt := by
  intro m live size align x hs h
  unfold Mem.place
  rw [if_pos hs]
  by_cases hh : m.hwm ≤ x
  · rw [if_pos hh]
  · rw [if_neg hh]
    have ha := h.resolve_left hh
    unfold Layout.decode; rw [if_pos ha]

theorem place_zero_align1 : place_zero_align1_stmt := by
  intro m live size f hf hfa h1
  have h0 : ¬ Layout.Static Mem.layout size 1 0 := fun h => h.nonnull rfl
  unfold Mem.place
  rw [if_neg h0]
  simp only
  rw [if_neg hf]
  unfold Layout.decode
  rw [if_neg (fun h => h0 h.toStatic)]
  have hfa' : ¬ Layout.Admissible Mem.layout (m.rivals live) size 1
      (Layout.alignUp Mem.layout.maxAlign m.floor) := by simpa [f] using hfa
  simp [Layout.candidates, List.find?, hfa', h1]

theorem addr1_witness : addr1_witness_stmt := by
  unfold addr1_witness_stmt; decide +kernel

/-! ### Fuel independence and the matching rule -/

theorem foldl_push_eq {β : Type} (g : β → Nat × Nat) :
    ∀ (r : List β) (o : Array (Nat × Nat)),
      (r.foldl (fun o i => o.push (g i)) o).toList = o.toList ++ r.map g
  | [], o => by simp
  | j :: r, o => by rw [List.foldl_cons, foldl_push_eq g r]; simp

theorem close_matched (a : PlacedRun) (s : Snap) (hk : 0 < s.b - a.pend.2)
    (hm : s.b - a.pend.2 ≤ s.t - a.pend.1 ∧ s.b - a.pend.2 ≤ s.addrs.size) :
    (a.close s).out.toList = a.out.toList ++ (List.range (s.b - a.pend.2)).map (fun j =>
        (s.t - (s.b - a.pend.2) + j, s.addrs.getD (s.addrs.size - (s.b - a.pend.2) + j) 0)) ∧
      (a.close s).unmatched = a.unmatched ∧ (a.close s).pend = (s.t, s.b) := by
  unfold PlacedRun.close
  simp only [Nat.pos_iff_ne_zero.mp hk, hm, ↓reduceIte, and_self, and_true]
  exact foldl_push_eq _ _ _

theorem close_unmatched (a : PlacedRun) (s : Snap) (hk : 0 < s.b - a.pend.2)
    (hm : ¬ (s.b - a.pend.2 ≤ s.t - a.pend.1 ∧ s.b - a.pend.2 ≤ s.addrs.size)) :
    (a.close s).out = a.out ∧ (a.close s).unmatched = a.unmatched + 1 ∧ (a.close s).pend = (s.t, s.b) := by
  unfold PlacedRun.close
  simp only [Nat.pos_iff_ne_zero.mp hk, hm, ↓reduceIte, and_self]

theorem close_none (a : PlacedRun) (s : Snap) (hk : s.b - a.pend.2 = 0) :
    (a.close s).out = a.out ∧ (a.close s).unmatched = a.unmatched ∧ (a.close s).pend = (s.t, s.b) := by
  unfold PlacedRun.close
  simp only [hk, ↓reduceIte, and_self]

theorem foldl_push_out {β : Type} (g : β → Nat × Nat) :
    ∀ (r : List β) (o : Array (Nat × Nat)),
      ∃ t, (r.foldl (fun o i => o.push (g i)) o).toList = o.toList ++ t
  | [], o => ⟨[], by simp⟩
  | j :: r, o => by
    obtain ⟨t, ht⟩ := foldl_push_out g r (o.push (g j))
    exact ⟨g j :: t, by rw [List.foldl_cons, ht]; simp⟩

theorem close_out (a : PlacedRun) (s : Snap) : ∃ t, (a.close s).out.toList = a.out.toList ++ t := by
  unfold PlacedRun.close
  simp only
  split
  · exact ⟨[], by simp⟩
  · split
    · exact foldl_push_out _ _ _
    · exact ⟨[], by simp⟩

/-- The end of `placedRun`'s loop, closed as `placedRun` closes it. -/
def finA {E X Y : Type} (πx : X → Snap) (πy : Y → Snap) : FVM.Exec.Halt E X Y × PlacedRun → PlacedRun
  | (.done _ y, a) => a.close (πy y)
  | (.outOfFuel _ x, a) => a.close (πx x)
  | (.stuck _, a) => a

theorem finA_loop_succ {E X Y : Type} (step : X → T E (X ⊕ Y)) (hs : StepNoDiv step)
    (πx : X → Snap) (πy : Y → Snap) :
    ∀ (n : Nat) (acc : Array E) (a : PlacedRun) (x : X),
      ∃ t, (finA πx πy (FVM.Exec.loop step πx (fun a sn _ => a.close sn) (n + 1) acc a x)).out.toList
        = (finA πx πy (FVM.Exec.loop step πx (fun a sn _ => a.close sn) n acc a x)).out.toList ++ t
  | 0, acc, a, x => by
    obtain ⟨l, r, h⟩ := hs x
    simp only [FVM.Exec.loop, h]
    cases r with
    | inl x' => simpa [finA] using close_out _ _
    | inr y => simpa [finA] using close_out _ _
  | n + 1, acc, a, x => by
    obtain ⟨l, r, h⟩ := hs x
    rw [FVM.Exec.loop.eq_2, FVM.Exec.loop.eq_2]
    simp only [h]
    cases r with
    | inl x' => exact finA_loop_succ step hs πx πy n _ _ x'
    | inr y => exact ⟨[], by simp⟩


theorem finA_loop_mono {E X Y : Type} (step : X → T E (X ⊕ Y)) (hs : StepNoDiv step)
    (πx : X → Snap) (πy : Y → Snap) (acc : Array E) (a : PlacedRun) (x : X) {n n' : Nat}
    (h : n ≤ n') :
    ∃ t, (finA πx πy (FVM.Exec.loop step πx (fun a sn _ => a.close sn) n' acc a x)).out.toList
        = (finA πx πy (FVM.Exec.loop step πx (fun a sn _ => a.close sn) n acc a x)).out.toList ++ t := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | step _ ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := finA_loop_succ step hs πx πy _ acc a x
    exact ⟨t ++ u, by rw [hu, ht, List.append_assoc]⟩

theorem placedRun_out_mono_aux {fuel fuel' : Nat} (hf : fuel ≤ fuel') (m lm : Module) (file : String)
    (o : Orc) : ∃ t, (placedRun fuel' m lm file o).out.toList = (placedRun fuel m lm file o).out.toList ++ t := by
  unfold placedRun
  dsimp only
  split
  · rename_i c s _
    obtain ⟨t, ht⟩ := finA_loop_mono _ (machineT_total {} lm (withStart (startOf m lm file) o))
      (fun x : MCfg => snapSt window x.2) (fun y : MEnd => snapSt window y.2) #[]
      (({ pend := (0, St.init.mem.blocks.size) } : PlacedRun).close (snapSt s.mem.blocks.size s))
      (.call c rootStack, s) hf
    revert ht
    generalize FVM.Exec.loop _ _ _ fuel' _ _ _ = r'
    generalize FVM.Exec.loop _ _ _ fuel _ _ _ = r
    obtain ⟨h, a⟩ := r; obtain ⟨h', a'⟩ := r'
    intro ht
    exact ⟨t, by cases h <;> cases h' <;> exact ht⟩
  · exact ⟨[], by simp⟩


theorem foldl_insertIfNew_keep :
    ∀ (t : List (Nat × Nat)) (h : Std.HashMap Nat Nat) (i x : Nat), h[i]? = some x →
      (t.foldl (fun h (p : Nat × Nat) => h.insertIfNew p.1 p.2) h)[i]? = some x
  | [], _, _, _, hx => hx
  | (k, v) :: t, h, i, x, hx => by
    refine foldl_insertIfNew_keep t _ i x ?_
    rw [Std.HashMap.getElem?_insertIfNew]
    split
    · rename_i hk
      obtain ⟨hki, hn⟩ := hk
      have : k = i := by simpa using hki
      subst this
      exact absurd (Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hx])) hn
    · exact hx

theorem placedFuel_mono {fuel fuel' : Nat} (hf : fuel ≤ fuel') (m lm : Module) (file : String)
    (o : Orc) : ∃ t, (placedFuel fuel' m lm file o).toList = (placedFuel fuel m lm file o).toList ++ t := by
  obtain ⟨t, ht⟩ := placedRun_out_mono_aux hf m lm file o
  refine ⟨t.filterMap fun (q, x) => (unlinkIdx (startOf m lm file).own q).map (·, x), ?_⟩
  simp only [placedFuel, Array.toList_filterMap, ht, List.filterMap_append]

theorem placedMapFuel_mono_aux {fuel fuel' : Nat} (hf : fuel ≤ fuel') (m lm : Module) (file : String)
    (o : Orc) (i x : Nat) (h : (placedMapFuel fuel m lm file o)[i]? = some x) :
    (placedMapFuel fuel' m lm file o)[i]? = some x := by
  obtain ⟨t, ht⟩ := placedFuel_mono hf m lm file o
  simp only [placedMapFuel, ← Array.foldl_toList] at h ⊢
  rw [ht, List.foldl_append]
  exact foldl_insertIfNew_keep t _ i x h

theorem placed_iff_aux (m lm : Module) (file : String) (o : Orc) (i x : Nat) :
    placed m lm file o i = some x ↔ ∃ fuel, (placedMapFuel fuel m lm file o)[i]? = some x := by
  unfold placed
  split
  · rename_i h
    have hs := Classical.choose_spec (Classical.choose_spec h)
    constructor
    · intro e; cases e; exact ⟨_, hs⟩
    · rintro ⟨fuel, hx⟩
      have h1 := placedMapFuel_mono_aux (Nat.le_max_left (Classical.choose h) fuel) m lm file o i _ hs
      have h2 := placedMapFuel_mono_aux (Nat.le_max_right (Classical.choose h) fuel) m lm file o i _ hx
      rw [h1] at h2; exact h2
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    rintro ⟨fuel, hx⟩; exact h ⟨fuel, x, hx⟩

theorem placedRun_out_mono : placedRun_out_mono_stmt :=
  fun _ _ hf m lm file o => placedRun_out_mono_aux hf m lm file o

theorem placedMapFuel_mono : placedMapFuel_mono_stmt :=
  fun _ _ hf m lm file o i x h => placedMapFuel_mono_aux hf m lm file o i x h

theorem placed_iff : placed_iff_stmt := placed_iff_aux

theorem close_spec : close_spec_stmt := by
  intro a s
  refine ⟨?_, fun hk => ?_, fun hk hm => ?_, fun hk hm => ?_⟩
  · by_cases hk : s.b - a.pend.2 = 0
    · exact (close_none a s hk).2.2
    · by_cases hm : s.b - a.pend.2 ≤ s.t - a.pend.1 ∧ s.b - a.pend.2 ≤ s.addrs.size
      · exact (close_matched a s (Nat.pos_of_ne_zero hk) hm).2.2
      · exact (close_unmatched a s (Nat.pos_of_ne_zero hk) hm).2.2
  · exact ⟨(close_none a s hk).1, (close_none a s hk).2.1⟩
  · exact ⟨(close_matched a s hk hm).1, (close_matched a s hk hm).2.1⟩
  · exact ⟨(close_unmatched a s hk hm).1, (close_unmatched a s hk hm).2.1⟩

end Equiv.Whole.StartLinkOrc
