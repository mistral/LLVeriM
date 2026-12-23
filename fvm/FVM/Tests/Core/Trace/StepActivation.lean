import FVM.Core.Trace.StepActivation

/-!
# Tests for `FVM.Core.Trace.StepActivation`

Four toy steps with depths (the number of frames), read per activation without the trace base:

* `Toy`: three callers at depth 1, all owing progress, and their callees at depth 2, both exempt.
  `a` waits on a callee that spins: excused, under both readings, though the step sequence
  reaches a silent divergence (`ReachesSilentDiv`, which reads no depths). `b` spins itself, and
  `c` loops through a callee that returns at once: both diverge silently with no excuse
  (`actSilentDiv_of_cycle`), since a callee that returns excuses nothing. The detector finds `b`
  and `c` and reports nothing from `a`.
* `Chain`: `f` calls `g`, which calls `h`; `f` and `g` owe progress, `h` is exempt and spins.
  Under the direct reading exactly `f` diverges silently; under the transitive reading no
  activation does, which the per-activation rule proves (`activation_ok_nat` with `callee_exempt`
  for `g`, `callee_frameOK_transitive` for `f`). The detector misses `f`: it is sound, not
  complete.
* `Loop`: `f n` calls `g` `n` times, then ends the run. The per-activation rule with the measure
  `n` proves that no activation diverges silently (`activation_ok_nat`, `frameOK_compose`,
  `callee_not_silentAbove` with `g`'s `MakesProgress`), and every activation comes back (`Returns`,
  `not_actNoReturn_of_returns`, `not_actNoReturn_of_halts`); ending the run with a `bad` result
  is not coming back (`ActNoReturn`).
* `Nest`: two nested silent loops in one activation; `activation_ok` with a lexicographic measure
  proves that it does not diverge silently.
* `Toy.stB`, `Toy`'s step except that `b` ends the run, agrees with `Toy.st` on the states that `a`
  and `c` reach (`AgreeOn`), so `c`'s silent divergence and `a`'s failure to return transfer to it
  (`AgreeOn.actSilentDiv`, `AgreeOn.actNoReturn`).

`FVM.Tests.Core.Trace.Activation` reads `Toy`'s runs in `T`.
-/

namespace FVM.Tests.Core.Trace.StepActivation

open FVM FVM.TStep

/-! ## Silent divergence, with and without an excuse -/

/-- Callers at depth 1 and callees at depth 2. -/
inductive Toy where
  /-- `call @w()` -/
  | a
  /-- `L: br L`, exempt -/
  | w
  /-- `L: br L` -/
  | b
  /-- `L: call @r(); br L` -/
  | c
  /-- `ret`, exempt -/
  | r
  deriving DecidableEq, Repr

/-- The number of frames. -/
def Toy.dep : Toy → Nat
  | .a | .b | .c => 1
  | .w | .r => 2

/-- The state after the step. -/
def Toy.next : Toy → Toy
  | .a => .w
  | .w => .w
  | .b => .b
  | .c => .r
  | .r => .c

/-- Every step is silent and continues. -/
def Toy.st : TStep Nat Toy Unit := fun x => ([], .inl x.next)

/-- The activation at depth 1 owes progress. -/
abbrev Toy.owes : Nat → Toy → Prop := fun k _ => k = 1

/-- The activation at depth 2 is exempt. -/
abbrev Toy.exempt : Nat → Toy → Prop := fun k _ => k = 2

/-- `Toy.owes`, as the detector takes it. -/
def Toy.owesB : Nat → Toy → Bool := fun k _ => k == 1

#guard Toy.st .c == ([], .inl .r)
-- silent iteration above a depth: `r` returns, so the depth falls under 2; `c` comes back after
-- two steps
#guard silentAbove? Toy.st Toy.dep 1 2 .c == some .c
#guard silentAbove? Toy.st Toy.dep 2 1 .r == none
#guard silentAbove? Toy.st Toy.dep 2 5 .a == some .w
-- the detector: `b` and `c` are found with a certificate `(lead, n)`, `a` is not
#guard detect Toy.st Toy.dep Toy.owesB .b 10 == some (0, 1)
#guard detect Toy.st Toy.dep Toy.owesB .c 10 == some (2, 2)
#guard detect Toy.st Toy.dep Toy.owesB .a 10 == none
#guard brent Toy.st .a 10 == some (1, 1)
-- the re-check alone: `c` recurs after 2 silent steps above its depth, `r` owes nothing
#guard cycleOK Toy.st Toy.dep Toy.owesB .c 0 2
#guard !cycleOK Toy.st Toy.dep Toy.owesB .c 1 2

theorem Toy.w_silent : SilentAbove Toy.st Toy.dep 2 .w :=
  silentAbove_of_cycle (n := 1) (by decide) rfl

theorem Toy.a_silent : SilentAbove Toy.st Toy.dep 1 .a :=
  silentAbove_of_lasso (i := 1) (n := 1) (y := .w) rfl (by decide) rfl

/-- `b` spins in an activation that owes progress: a silent cycle of length 1. -/
theorem Toy.b_actSilentDiv (rd : Excuse) : ActSilentDiv Toy.st Toy.dep Toy.owes Toy.exempt rd .b :=
  actSilentDiv_of_cycle (.refl _) rfl (n := 1) (by decide) rfl

/-- `c`'s cycle goes through the exempt `r`, which returns: no excuse. -/
theorem Toy.c_actSilentDiv (rd : Excuse) : ActSilentDiv Toy.st Toy.dep Toy.owes Toy.exempt rd .c :=
  actSilentDiv_of_cycle (.refl _) rfl (n := 2) (by decide) rfl

/-- The same from the detector's certificate, and from any state that reaches `c`. -/
example (rd : Excuse) :
    ActSilentDiv Toy.st Toy.dep (Toy.owesB · · = true) Toy.exempt rd .r :=
  detect_sound (x := .c) (fuel := 10) (w := (2, 2)) (.single rfl) rfl

/-- A silent divergence under the transitive reading is one under the direct reading. -/
example : ActSilentDiv Toy.st Toy.dep Toy.owes Toy.exempt .direct .c :=
  (Toy.c_actSilentDiv .transitive).of_transitive

/-- `a` waits on `w`, which is exempt and never returns: excused, under both readings. -/
theorem Toy.a_not_actSilentDiv (rd : Excuse) :
    ¬ ActSilentDiv Toy.st Toy.dep Toy.owes Toy.exempt rd .a := by
  rw [not_actSilentDiv_iff]
  intro t x k hs _ hk _
  obtain rfl : k = 1 := hk
  have hx : x = .a ∨ x = .w :=
    Star.inv (Inv := fun x : Toy => x = .a ∨ x = .w)
      (by rintro x x' es (rfl | rfl) h <;> cases h <;> simp [Toy.next]) hs (.inl rfl)
  have hw : Star Toy.st x [] .w := by
    rcases hx with rfl | rfl
    · exact .single rfl
    · exact .refl _
  exact ⟨[], .w, 2, hw, rd.covers_succ 1, Nat.le_refl _, rfl, Toy.w_silent.divAbove⟩

/-- `ReachesSilentDiv`, which reads no depths, does not see the excuse: from `a` the step sequence
reaches a silent divergence. -/
example : ReachesSilentDiv Toy.st .a := ⟨[], .w, .single rfl, Toy.w_silent.silentForever⟩

example : ReachesSilentDiv Toy.st .c :=
  ActSilentDiv.reachesSilentDiv (Toy.c_actSilentDiv .direct)

/-! ## Direct and transitive readings: a chain of three activations -/

/-- `f` at depth 1 calls `g` at depth 2, which calls `h` at depth 3. -/
inductive Chain where
  /-- `call @g()` -/
  | f
  /-- `call @h()` -/
  | g
  /-- `L: br L`, exempt -/
  | h
  deriving DecidableEq, Repr

/-- The number of frames. -/
def Chain.dep : Chain → Nat
  | .f => 1
  | .g => 2
  | .h => 3

/-- The state after the step. -/
def Chain.next : Chain → Chain
  | .f => .g
  | .g => .h
  | .h => .h

/-- Every step is silent and continues. -/
def Chain.st : TStep Nat Chain Unit := fun x => ([], .inl x.next)

/-- `f`'s and `g`'s activations owe progress. -/
abbrev Chain.owes : Nat → Chain → Prop := fun k _ => k = 1 ∨ k = 2

/-- `h`'s activation is exempt. -/
abbrev Chain.exempt : Nat → Chain → Prop := fun k _ => k = 3

theorem Chain.dep_le_next (x : Chain) : x.dep ≤ x.next.dep := by cases x <;> decide

theorem Chain.upByOne : UpByOne Chain.st Chain.dep := fun x _ _ hs => by
  cases hs; cases x <;> decide

/-- No step goes down, so every run stays above the depth it starts at. -/
theorem Chain.silent {k : Nat} (x : Chain) (hk : k ≤ x.dep) : SilentAbove Chain.st Chain.dep k x :=
  SilentAbove.coinduct Chain.st Chain.dep k (fun x => k ≤ x.dep)
    (fun x hx => ⟨x.next, rfl, Nat.le_trans hx x.dep_le_next, Nat.le_trans hx x.dep_le_next⟩) x hk

/-- `g` is excused under both readings, from any of its states: its direct callee `h` is exempt
and never returns. -/
theorem Chain.g_excused (rd : Excuse) {x : Chain} (hx : 2 ≤ x.dep) :
    Excused Chain.st Chain.dep Chain.exempt rd 2 x := by
  have hh : Star Chain.st x [] .h := by
    cases x with
    | f => simp [Chain.dep] at hx
    | g => exact .single rfl
    | h => exact .refl _
  exact ⟨[], .h, 3, hh, rd.covers_succ 2, by decide, rfl,
    (Chain.silent (k := 3) .h (by decide)).divAbove⟩

/-- Under the direct reading nothing excuses `f`: the activation at depth 2 is not exempt. -/
theorem Chain.f_not_excused {x : Chain} :
    ¬ Excused Chain.st Chain.dep Chain.exempt .direct 1 x := by
  rintro ⟨_, y, d, _, hd, _, he, _⟩
  have : d = 3 := he
  simp only [Excuse.covers_direct] at hd
  omega

/-- **Direct reading**: exactly the activation of `f` (depth 1) diverges silently. -/
theorem Chain.actSilentDivAt_direct_iff (k : Nat) :
    ActSilentDivAt Chain.st Chain.dep Chain.owes Chain.exempt .direct k .f ↔ k = 1 := by
  constructor
  · rintro ⟨_, x, _, hk, hm, _, hb⟩
    rcases hm with rfl | rfl
    · rfl
    · exact absurd (Chain.g_excused .direct hk) hb
  · rintro rfl
    exact ⟨[], .f, .refl _, Nat.le_refl _, .inl rfl, Chain.silent .f (Nat.le_refl _),
      Chain.f_not_excused⟩

example : ActSilentDiv Chain.st Chain.dep Chain.owes Chain.exempt .direct .f :=
  actSilentDiv_iff_at.mpr ⟨1, (Chain.actSilentDivAt_direct_iff 1).mpr rfl⟩

/-- `f`'s call premise fails under the direct reading: `g` hangs silently above depth 2, and
the call is not excused. -/
example : SilentAbove Chain.st Chain.dep 2 .g ∧
    ¬ Excused Chain.st Chain.dep Chain.exempt .direct 1 .g :=
  ⟨Chain.silent .g (by decide), Chain.f_not_excused⟩

/-- **The per-activation rule for `g`**, under both readings: its one call is to the exempt `h`. -/
theorem Chain.g_ok (rd : Excuse) :
    ∀ t u, StarAbove Chain.st Chain.dep 2 .g t u → FrameOK Chain.st Chain.dep Chain.exempt rd 2 u :=
  activation_ok_nat (k := 2) (Inv := (· = Chain.g)) (μ := fun _ => 0) Chain.upByOne
    { inv := fun _ _ _ hx _ hs hd => by cases hx; cases hs; simp [Chain.next, Chain.dep] at hd
      dec := fun _ _ hx _ hs hd => by cases hx; cases hs; simp [Chain.next, Chain.dep] at hd
      call := fun _ _ _ _ _ _ _ _ hy hst hsil =>
        callee_exempt rfl (hst.le_dep (Nat.le_of_eq hy.symm)) hsil
      invCall := fun _ _ _ _ z _ _ _ _ _ hy hst hs hd => by
        cases hs; have := hst.le_dep (Nat.le_of_eq hy.symm); have := z.dep_le_next; omega
      decCall := fun _ _ z _ _ _ _ hy hst hs hd => by
        cases hs; have := hst.le_dep (Nat.le_of_eq hy.symm); have := z.dep_le_next; omega }
    rfl rfl

/-- **The per-activation rule for `f`**, transitive reading: `g`'s own `FrameOK` (`Chain.g_ok`)
excuses the call (`callee_frameOK_transitive`). -/
theorem Chain.f_ok :
    ∀ t u, StarAbove Chain.st Chain.dep 1 .f t u →
      FrameOK Chain.st Chain.dep Chain.exempt .transitive 1 u :=
  activation_ok_nat (k := 1) (Inv := (· = Chain.f)) (μ := fun _ => 0) Chain.upByOne
    { inv := fun _ _ _ hx _ hs hd => by cases hx; cases hs; simp [Chain.next, Chain.dep] at hd
      dec := fun _ _ hx _ hs hd => by cases hx; cases hs; simp [Chain.next, Chain.dep] at hd
      call := fun x _ _ t z hx _ hs _ hst hsil => by
        cases hx; cases hs
        exact callee_frameOK_transitive (Chain.g_ok .transitive t z hst) hsil
      invCall := fun _ _ _ _ z _ _ _ _ _ hy hst hs hd => by
        cases hs; have := hst.le_dep (Nat.le_of_eq hy.symm); have := z.dep_le_next; omega
      decCall := fun _ _ z _ _ _ _ hy hst hs hd => by
        cases hs; have := hst.le_dep (Nat.le_of_eq hy.symm); have := z.dep_le_next; omega }
    rfl rfl

theorem Chain.starAbove_g {x : Chain} (hx : 2 ≤ x.dep) :
    StarAbove Chain.st Chain.dep 2 .g [] x := by
  cases x with
  | f => simp [Chain.dep] at hx
  | g => exact .refl _
  | h =>
    exact StarAbove.cons (st := Chain.st) (dep := Chain.dep) (x := .g) (es := []) (t := []) rfl
      (by decide) (.refl _)

/-- **Transitive reading**: no activation diverges silently. The per-activation results glue
into the whole run (`not_actSilentDiv_iff`). -/
theorem Chain.ok_transitive :
    ¬ ActSilentDiv Chain.st Chain.dep Chain.owes Chain.exempt .transitive .f := by
  rw [not_actSilentDiv_iff]
  rintro t x k hs hk (rfl | rfl)
  · exact Chain.f_ok t x (hs.starAbove (Inv := fun _ => True) (fun _ _ _ _ _ => trivial)
      (fun x _ => by cases x <;> decide) trivial)
  · exact Chain.g_ok .transitive [] x (Chain.starAbove_g hk)

-- The detector is sound, not complete: the silent cycle is `h`'s, which owes nothing, so it
-- misses `f`'s silent divergence under the direct reading.
#guard detect Chain.st Chain.dep (fun k _ => k == 1 || k == 2) .f 100 == none

/-! ## The per-activation rule with a measure, and the return requirement -/

/-- `f n` at depth 1: `while (n > 0) { call @g(); n-- }; exit(true)`; `g` at depth 2 returns. -/
inductive Loop where
  /-- The caller, `n` calls to go. -/
  | f (n : Nat)
  /-- The callee, which returns to `f n`. -/
  | g (n : Nat)
  deriving DecidableEq, Repr

/-- The number of frames. -/
def Loop.dep : Loop → Nat
  | .f _ => 1
  | .g _ => 2

/-- Every step is silent: `f 0` ends the run with `true`. -/
def Loop.st : TStep Nat Loop Bool
  | .f 0 => ([], .inr true)
  | .f (n + 1) => ([], .inl (.g n))
  | .g n => ([], .inl (.f n))

/-- Calls to go. -/
def Loop.measure : Loop → Nat
  | .f n => n
  | .g n => n

/-- Every activation owes progress (and a return); none is exempt. -/
abbrev Loop.owes : Nat → Loop → Prop := fun k _ => 1 ≤ k

#guard Loop.st (.f 2) == ([], .inl (.g 1))
#guard Loop.st (.f 0) == ([], .inr true)

theorem Loop.upByOne : UpByOne Loop.st Loop.dep := fun x _ _ hs => by
  cases x with
  | f n =>
    cases n with
    | zero => cases hs
    | succ m => cases hs; simp [Loop.dep]
  | g m => cases hs; simp [Loop.dep]

/-- `g` returns at once: its progress (`MakesProgress`) is one silent pop. -/
theorem Loop.g_makesProgress (m : Nat) : MakesProgress Loop.st Loop.dep 2 (.g m) :=
  .pop _ (.f m) rfl (by simp [Loop.dep])

theorem Loop.g_not_silent (m : Nat) : ¬ SilentAbove Loop.st Loop.dep 2 (.g m) :=
  (Loop.g_makesProgress m).not_silentAbove

/-- Inside `g`'s activation nothing moves: its first step returns. -/
theorem Loop.starAbove_g {m : Nat} {t : List Nat} {z : Loop}
    (h : StarAbove Loop.st Loop.dep 2 (.g m) t z) : z = .g m := by
  induction h with
  | refl => rfl
  | snoc y z t es _ hs hk ih => subst ih; cases hs; simp [Loop.dep] at hk

/-- The premises of the per-activation rule for `f`: silent call and return segments decrease
`n`, and a callee that hangs is impossible (`callee_not_silentAbove`). -/
theorem Loop.premises (rd : Excuse) :
    ActivationPremises Loop.st Loop.dep (· < ·) (fun _ _ => False) rd 1 (fun _ => True)
      Loop.measure where
  inv := fun _ _ _ _ _ _ _ => trivial
  dec := fun x _ _ hk hs hd => by
    cases x with
    | f n =>
      cases n with
      | zero => cases hs
      | succ m => cases hs; simp [Loop.dep] at hd
    | g m => simp [Loop.dep] at hk
  call := fun x _ _ _ _ _ hk hs _ hst hsil => by
    cases x with
    | f n =>
      cases n with
      | zero => cases hs
      | succ m =>
        cases hs; cases Loop.starAbove_g hst
        exact callee_not_silentAbove (Loop.g_not_silent m) hsil
    | g m => simp [Loop.dep] at hk
  invCall := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  decCall := fun x _ _ _ _ hk hs _ hst hs' _ => by
    cases x with
    | f n =>
      cases n with
      | zero => cases hs
      | succ m =>
        cases hs; cases Loop.starAbove_g hst; cases hs'
        simp [Loop.measure]
    | g m => simp [Loop.dep] at hk

theorem Loop.f_ok (rd : Excuse) (n : Nat) :
    ∀ t u, StarAbove Loop.st Loop.dep 1 (.f n) t u →
      FrameOK Loop.st Loop.dep (fun _ _ => False) rd 1 u :=
  activation_ok_nat Loop.upByOne (Loop.premises rd) trivial rfl

/-- The measure half of the rule alone, on silent steps only. -/
example (rd : Excuse) (n : Nat) : FrameOK Loop.st Loop.dep (fun _ _ => False) rd 1 (.f n) :=
  frameOK_compose Nat.lt_wfRel.wf 1 (fun _ => True) Loop.measure Loop.upByOne
    (fun x x' hI hk hs hd => ⟨trivial, (Loop.premises rd).dec x x' hI hk hs hd⟩)
    (fun x y hI hk hs hd hsil => (Loop.premises rd).call x y [] [] y hI hk hs hd (.refl y) hsil)
    (fun x y z z' hI hk hs hd hz hs' hdz =>
      ⟨trivial, (Loop.premises rd).decCall x y z z' hI hk hs hd hz hs' hdz⟩)
    (.f n) trivial rfl

/-- **No activation diverges silently**, under both readings. -/
theorem Loop.not_actSilentDiv (rd : Excuse) (n : Nat) :
    ¬ ActSilentDiv Loop.st Loop.dep Loop.owes (fun _ _ => False) rd (.f n) := by
  rw [not_actSilentDiv_iff]
  intro t x k hs hk hm
  have hm : 1 ≤ k := hm
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    exact Loop.f_ok rd n t x (hs.starAbove (Inv := fun _ => True) (fun _ _ _ _ _ => trivial)
      (fun x _ => by cases x <;> simp [Loop.dep]) trivial)
  · cases x with
    | f m => simp [Loop.dep] at hk; omega
    | g m =>
      obtain rfl : k = 2 := by simp [Loop.dep] at hk; omega
      exact fun hsil => absurd hsil (Loop.g_not_silent m)

/-- With no exempt activation, `FrameOK` gives `¬ SilentAbove`: the premise of
`callee_not_silentAbove` for a caller of `f`. -/
example (n : Nat) : ¬ SilentAbove Loop.st Loop.dep 1 (.f n) :=
  not_silentAbove_of_frameOK_no_exempt (Loop.f_ok .direct n [] (.f n) (.refl _))

/-- `f n` comes back: after `n` calls to `g` it ends the run with `true`. -/
theorem Loop.returns_f (n : Nat) : Returns Loop.st Loop.dep (· = false) 1 (.f n) := by
  induction n with
  | zero => exact .stop _ [] true rfl (by decide)
  | succ m ih =>
    exact .next _ (.g m) [] rfl (by simp [Loop.dep]) (.next _ (.f m) [] rfl (by simp [Loop.dep]) ih)

theorem Loop.returns (x : Loop) (k : Nat) (h1 : 1 ≤ k) (hk : k ≤ x.dep) :
    Returns Loop.st Loop.dep (· = false) k x := by
  cases x with
  | f n =>
    obtain rfl : k = 1 := by simp [Loop.dep] at hk; omega
    exact Loop.returns_f n
  | g n =>
    rcases (by simp [Loop.dep] at hk; omega : k = 1 ∨ k = 2) with rfl | rfl
    · exact .next _ (.f n) [] rfl (by simp [Loop.dep]) (Loop.returns_f n)
    · exact .pop _ (.f n) [] rfl (by simp [Loop.dep])

/-- **The return requirement, per activation**: every activation comes back. -/
example (n : Nat) : ¬ ActNoReturn Loop.st Loop.dep Loop.owes (· = false) (.f n) :=
  not_actNoReturn_of_returns fun _ x k _ hk h1 => Loop.returns x k h1 hk

/-- Coming back implies progress. -/
example (n : Nat) : ¬ SilentAbove Loop.st Loop.dep 1 (.f n) :=
  Returns.not_silentAbove_of_starAbove (Loop.returns_f n) [] (.f n) (.refl _)

theorem Loop.halts (n : Nat) : Halts Loop.st (.f n) [] true := by
  induction n with
  | zero => exact .ret _ [] true rfl
  | succ m ih => exact .next _ (.g m) [] [] true rfl (.next _ (.f m) [] [] true rfl ih)

/-- **The return requirement, from `Halts`**: whichever activations owe a return. -/
example (n : Nat) (owesReturn : Nat → Loop → Prop) :
    ¬ ActNoReturn Loop.st Loop.dep owesReturn (· = false) (.f n) :=
  not_actNoReturn_of_halts (Loop.halts n) (by decide)

/-- Ending the run with a `bad` result (an exit) while `f` is live is not coming back. -/
example : ActNoReturn Loop.st Loop.dep Loop.owes (· = true) (.f 0) :=
  ⟨1, [], .f 0, .refl _, Nat.le_refl _, Nat.le_refl _, .inr ⟨[], .f 0, [], true, .refl _, rfl, rfl⟩⟩

/-- `Toy`'s `a` waits forever on `w`: it does not come back. -/
example : ActNoReturn Toy.st Toy.dep Toy.owes (fun _ => False) .a :=
  ⟨1, [], .a, .refl _, Nat.le_refl _, rfl, .inl Toy.a_silent.divAbove⟩

/-! ## A lexicographic measure -/

/-- `for (; i > 0; i--) for (j = n; j > 0; j--) {}`, one activation at depth 1, silent. -/
def Nest.st (n : Nat) : TStep Nat (Nat × Nat) Unit := fun x =>
  if x.2 = 0 then (if x.1 = 0 then ([], .inr ()) else ([], .inl (x.1 - 1, n)))
  else ([], .inl (x.1, x.2 - 1))

/-- The general rule takes a measure into any well-founded relation: here `(i, j)`, ordered
lexicographically, decreases on every step. -/
theorem Nest.ok (n : Nat) (rd : Excuse) (x₀ : Nat × Nat) :
    ∀ t u, StarAbove (Nest.st n) (fun _ => 1) 1 x₀ t u →
      FrameOK (Nest.st n) (fun _ => 1) (fun _ _ => False) rd 1 u :=
  activation_ok (r := Prod.Lex (· < ·) (· < ·)) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
    (Inv := fun _ => True) (μ := id) (fun _ _ _ _ => Nat.le_succ 1)
    { inv := fun _ _ _ _ _ _ _ => trivial
      dec := fun x _ _ _ hs _ => by
        unfold Nest.st at hs
        by_cases hj : x.2 = 0 <;> by_cases hi : x.1 = 0 <;> simp [hj, hi] at hs <;> subst hs <;>
          simp only [Prod.lex_def, id, true_and] <;> omega
      call := fun _ _ _ _ _ _ _ _ hy _ _ => by simp at hy
      invCall := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
      decCall := fun _ _ _ _ _ _ _ hy _ _ _ => by simp at hy }
    trivial rfl

example (n : Nat) (rd : Excuse) (x₀ : Nat × Nat) :
    ¬ ActSilentDiv (Nest.st n) (fun _ => 1) (fun k _ => k = 1) (fun _ _ => False) rd x₀ := by
  rw [not_actSilentDiv_iff]
  rintro t x k hs - rfl
  exact Nest.ok n rd x₀ t x (hs.starAbove (Inv := fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun _ _ => Nat.le_refl 1) trivial)

/-! ## Two event steps that agree -/

/-- `Toy`'s step, except that `b` ends the run. -/
def Toy.stB : TStep Nat Toy Unit := fun x => if x = .b then ([], .inr ()) else Toy.st x

/-- The two steps agree on the states that `c` reaches, and on those that `a` reaches. -/
theorem Toy.agreeOn_c : Toy.st.AgreeOn Toy.stB (fun x => x = .c ∨ x = .r) := by
  rintro x (rfl | rfl) <;> refine ⟨by simp [Toy.stB], ?_⟩ <;> rintro es x' h <;> cases h <;>
    simp [Toy.next]

theorem Toy.agreeOn_a : Toy.st.AgreeOn Toy.stB (fun x => x = .a ∨ x = .w) := by
  rintro x (rfl | rfl) <;> refine ⟨by simp [Toy.stB], ?_⟩ <;> rintro es x' h <;> cases h <;>
    simp [Toy.next]

/-- `c`'s silent divergence transfers to the other step, which agrees with `Toy.st` where `c`
runs. -/
example (rd : Excuse) : ActSilentDiv Toy.stB Toy.dep Toy.owes Toy.exempt rd .c :=
  Toy.agreeOn_c.actSilentDiv (Toy.c_actSilentDiv rd) (.inl rfl)

/-- So does `a`'s failure to return. -/
example : ActNoReturn Toy.stB Toy.dep Toy.owes (fun _ => False) .a :=
  Toy.agreeOn_a.actNoReturn
    ⟨1, [], .a, .refl _, Nat.le_refl _, rfl, .inl Toy.a_silent.divAbove⟩ (.inl rfl)

end FVM.Tests.Core.Trace.StepActivation
