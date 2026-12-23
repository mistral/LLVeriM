import FVM.Core.Effects.SafeRun

/-!
# Tests for `FVM.Core.Effects.SafeRun`

A small frame semantics whose call `c` ends in its `init` with the outcome `"oom"` (`c = 0`, an
exhaustion the language allows) or `"ub"` (`c = 1`, the bad outcome), and otherwise returns `c` at
its first frame step. Every activation owes progress and a return; no end leaves a live activation.

* **Total correctness** (`SafeRun.of_wp_total`): the call that ends in `"oom"` is safe, from a
  `wp` whose outcome postcondition allows `"oom"` only;
* **no silent divergence** (`SafeRun.of_wp`): the call that returns is safe, its return requirement
  from its halting run (`TStep.not_actNoReturn_of_halts`);
* the call that ends in `"ub"` is not safe: the claim is not vacuous.

The `wp` of each call is read off its halting step sequence through the bridges to fixed oracles
(`SemM.run_eq_semB`, `callBig_run_reader`, `SemT.callBig_ret_iff`). The routes hold whichever steps
count as progress (`prog`).

**A step that counts as progress though it emits nothing.** A second frame semantics spins
silently: its frame alternates between `0` and `1` forever, and its activation owes progress but no
return. With the step from the frame `1` counting as progress (an access through which another
thread may synchronise with this one, say), every state the run reaches comes back to that step, so
no activation diverges quietly and the run is safe; counting more steps keeps it safe
(`SafeRun.mono_prog`). Under the default, where no step without an event counts, the cycle is a
silent divergence (`TStep.actSilentDiv_of_cycle`), and the run is not safe
(`safeRun_prog_default_iff`).

**A requirement on one loop.** Read the spin as two loops, `while (1) { for (…) ; }`: the frame `0`
is the inner loop, which ends after one step, and the frame `1` the outer loop around it, which
runs forever. Let the inner loop owe progress, and its requirement bind only while the activation
stays in it (`stay`). Each execution of the inner loop ends, so the run is safe, though it leaves
the loop and comes back forever, silently. With the same requirement on the whole activation, the
default, the run is not safe: the requirement owed in the inner loop binds the activation until
it returns, and the outer loop never does. A program stuck in the inner loop is not safe under the
requirement on the loop (`TStep.actQuietDivIn_of_cycle`): the claim is not vacuous.

**An exemption the language chooses.** A caller that owes progress waits forever on a callee that
spins silently and owes none. By default the callee is exempt, since it owes no progress, so its
never returning excuses its caller and the run is safe. Under an exemption that holds of no
activation, the claim of a language in which no callee excuses its caller, the caller's wait is a
quiet divergence and the run is not safe.
-/

open Std.WP

namespace FVM.Tests.Core.Effects.SafeRun

open FVM

/-- Computations with string outcomes, no state and number events. -/
abbrev SM := SemM String Unit Nat

/-- A call ends in `init` with `"oom"` (`0`) or `"ub"` (`1`), or returns its argument at its first
step. -/
def F : FrameSem SM Nat Nat Nat where
  init c := if c = 0 then throw "oom" else if c = 1 then throw "ub" else pure c
  fstep fr := pure (.inr (.inl fr))
  resume _ r := pure (.inr r)

/-- The primitives never diverge, at every oracle. -/
theorem F_primsNoDivAll : F.PrimsNoDivAll where
  init c o := by
    show (if c = 0 then throw "oom" else if c = 1 then throw "ub" else pure c : SM Nat).NoDiv o
    split
    · exact SemM.noDiv_throw _ o
    · split
      · exact SemM.noDiv_throw _ o
      · exact SemM.noDiv_pure _ o
  fstep _ o := SemM.noDiv_pure _ o
  resume _ _ o := SemM.noDiv_pure _ o

/-- The bad outcome. -/
abbrev bad (e : String) : Prop := e = "ub"

/-- Every activation owes progress and a return. -/
abbrev owes (_ : Nat) (_ : MState Nat Nat Nat × Unit) : Bool := true

/-- No end leaves a live activation: the language has no exit. -/
abbrev leaves (_ : Except String Nat × Unit) : Prop := False

/-- The outcome postcondition: the only outcome is `"oom"`. -/
abbrev EU (e : String) (_ : Unit) (_ : List Nat) : Prop := e = "oom"

/-- Call `0` halts at its first step, with `"oom"`. -/
theorem halts_oom (o : Orc) :
    (SemM.machineStep F o).Halts (.call 0 [], ()) [] (.error "oom", ()) :=
  .ret _ _ _ rfl

/-- Call `2` halts after three steps (set up, return, end), with `2`. -/
theorem halts_two (o : Orc) : (SemM.machineStep F o).Halts (.call 2 [], ()) [] (.ok 2, ()) :=
  .next _ (.exec 2 [], ()) [] [] _ rfl (.next _ (.ret 2 [], ()) [] [] _ rfl (.ret _ _ _ rfl))

/-- The `wp` of a call that halts silently, with no outcome other than `"oom"`, under any
divergence postcondition. -/
theorem wp_of_halts {c : Nat} {r : Except String Nat × Unit} {D : DivPost Nat} (o : Orc)
    (hh : (SemM.machineStep F o).Halts (.call c [], ()) [] r)
    (hr : ∀ e s, r = (.error e, s) → e = "oom") :
    wp (callBig F c) (fun _ _ _ _ => True) (EU, D) o () [] := by
  have hrun : (callBig F c).run o () = .ret [] r := by
    rw [SemM.run_eq_semB, callBig_run_reader]
    exact (SemT.callBig_ret_iff (F_primsNoDivAll.at o) c () [] r).mpr hh
  rw [SemM.wp_eq, hrun]
  obtain ⟨e | a, s⟩ := r
  · exact hr e s rfl
  · exact trivial

/-- **Total correctness**: the call that ends in `"oom"` is safe. -/
example : SafeRun F bad owes owes leaves (.call 0 [], ()) :=
  SafeRun.of_wp_total F_primsNoDivAll (fun e _ _ he => ⟨by subst he; decide, id⟩) (fun _ _ => id)
    fun o => wp_of_halts o (halts_oom o) fun _ _ h => by cases h; rfl

/-- **No silent divergence**: the call that returns is safe; its return requirement is met by its
halting run. -/
example : SafeRun F bad owes owes leaves (.call 2 [], ()) :=
  SafeRun.of_wp F_primsNoDivAll (EU := EU) (fun e _ _ he => by subst he; decide)
    (fun o => wp_of_halts o (halts_two o) fun _ _ h => by cases h)
    fun o => TStep.not_actNoReturn_of_halts (halts_two o) id

/-- **The call that ends in `"ub"` is not safe.** -/
example : ¬ SafeRun F bad owes owes leaves (.call 1 [], ()) :=
  fun h => (h Orc.zero).1 ⟨[], "ub", (), .ret _ _ _ rfl, rfl⟩

/-- **The routes hold whichever steps count as progress**: the call that ends in `"oom"` is safe
for every `prog`. -/
example (prog : MState Nat Nat Nat × Unit → Prop) :
    SafeRun F bad owes owes leaves (.call 0 [], ()) prog :=
  SafeRun.of_wp_total F_primsNoDivAll (fun e _ _ he => ⟨by subst he; decide, id⟩) (fun _ _ => id)
    fun o => wp_of_halts o (halts_oom o) fun _ _ h => by cases h; rfl

/-! ## A step that counts as progress though it emits nothing -/

/-- `L: fr := 1 - fr; br L`, from the frame `0`: a silent spin. -/
def spinF : FrameSem SM Nat Nat Nat where
  init _ := pure 0
  fstep fr := pure (.inl (1 - fr))
  resume fr _ := pure (.inl fr)

/-- No activation owes a return: the spin is meant to run forever. -/
abbrev noReturn (_ : Nat) (_ : MState Nat Nat Nat × Unit) : Bool := false

/-- The step from the frame `1` counts as progress. -/
def progOne (x : MState Nat Nat Nat × Unit) : Prop := x.1 = .exec 1 []

/-- The states of the spin: its call and its two frames. -/
def SpinState (x : MState Nat Nat Nat × Unit) : Prop :=
  x = (.call 0 [], ()) ∨ x = (.exec 0 [], ()) ∨ x = (.exec 1 [], ())

/-- The run stays among the states of the spin. -/
theorem spin_closed (o : Orc) {x y : MState Nat Nat Nat × Unit} {t : List Nat}
    (h : (SemM.machineStep spinF o).Star x t y) (hx : SpinState x) : SpinState y := by
  induction h with
  | refl => exact hx
  | next s s' s'' es t hst _ ih =>
    apply ih
    rcases hx with rfl | rfl | rfl
    · have h1 : SemM.machineStep spinF o (.call 0 [], ()) = ([], .inl (.exec 0 [], ())) := rfl
      rw [h1] at hst; cases hst; exact .inr (.inl rfl)
    · have h1 : SemM.machineStep spinF o (.exec 0 [], ()) = ([], .inl (.exec 1 [], ())) := rfl
      rw [h1] at hst; cases hst; exact .inr (.inr rfl)
    · have h1 : SemM.machineStep spinF o (.exec 1 [], ()) = ([], .inl (.exec 0 [], ())) := rfl
      rw [h1] at hst; cases hst; exact .inr (.inl rfl)

/-- From every state of the spin, the run reaches the step from the frame `1`. -/
theorem spin_reaches_one (o : Orc) {x : MState Nat Nat Nat × Unit} (hx : SpinState x) :
    ∃ t, (SemM.machineStep spinF o).Star x t (.exec 1 [], ()) := by
  rcases hx with rfl | rfl | rfl
  · exact ⟨_, (TStep.Star.single rfl).trans (TStep.Star.single rfl)⟩
  · exact ⟨_, TStep.Star.single rfl⟩
  · exact ⟨_, .refl _⟩

/-- The two frames are a silent cycle in the activation at depth `1`. -/
theorem spin_cycle (o : Orc) :
    TStep.silentAbove? (SemM.machineStep spinF o) (·.1.depth) 1 2 (.exec 0 [], ()) =
      some (.exec 0 [], ()) := rfl

/-- **With the step from the frame `1` counting as progress, the spin is a safe run**: it never
halts, every state it reaches comes back to that step, and no activation owes a return. -/
theorem spin_safe : SafeRun spinF bad owes noReturn leaves (.call 0 [], ()) progOne := by
  intro o
  refine ⟨fun ⟨t, e, s, hh, _⟩ => ?_, fun ⟨k, t, x, hs, _, _, hq, _⟩ => ?_,
    TStep.not_actNoReturn_of_not_owesReturn fun _ _ _ _ _ h => Bool.false_ne_true h⟩
  · obtain ⟨u, hu⟩ := TStep.Halts.of_star (TStep.Star.single rfl) hh
    exact (TStep.silentAbove_of_cycle (by decide) (spin_cycle o)).divAbove.not_halts hu
  · obtain ⟨u, hu⟩ := spin_reaches_one o (spin_closed o hs (.inl rfl))
    exact hq.1.2 u _ hu rfl

/-- Counting more steps keeps it safe. -/
example : SafeRun spinF bad owes noReturn leaves (.call 0 [], ())
    (fun x => progOne x ∨ x.1 = .exec 0 []) :=
  spin_safe.mono_prog fun _ => .inl

/-- **With the default, where no step without an event counts, the spin is not safe**: its cycle
is a silent divergence of the activation, which owes progress. -/
example : ¬ SafeRun spinF bad owes noReturn leaves (.call 0 [], ()) := fun h =>
  (safeRun_prog_default_iff.mp h Orc.zero).2.1
    (TStep.actSilentDiv_of_cycle (y := (.exec 0 [], ())) (TStep.Star.single rfl) rfl
      (by decide) (spin_cycle Orc.zero))

/-! ## A requirement on one loop -/

/-- The activation runs the inner loop: its frame is `0`. -/
abbrev inInner (_ : Nat) (_ : MState Nat Nat Nat × Unit) (y : MState Nat Nat Nat × Unit) : Prop :=
  y.1 = .exec 0 []

/-- The inner loop owes progress. -/
def owesInner (_ : Nat) (x : MState Nat Nat Nat × Unit) : Bool := decide (x.1 = .exec 0 [])

/-- **With the requirement on the inner loop, the spin is a safe run**: every state it reaches comes
back to the outer loop, which ends the inner loop's execution. -/
theorem loop_safe :
    SafeRun spinF bad owesInner noReturn leaves (.call 0 [], ()) (stay := inInner) := by
  intro o
  refine ⟨fun ⟨t, e, s, hh, _⟩ => ?_, fun ⟨k, t, x, hs, _, _, hq, _⟩ => ?_,
    TStep.not_actNoReturn_of_not_owesReturn fun _ _ _ _ _ h => Bool.false_ne_true h⟩
  · obtain ⟨u, hu⟩ := TStep.Halts.of_star (TStep.Star.single rfl) hh
    exact (TStep.silentAbove_of_cycle (by decide) (spin_cycle o)).divAbove.not_halts hu
  · obtain ⟨u, hu⟩ := spin_reaches_one o (spin_closed o hs (.inl rfl))
    exact absurd (MState.exec.inj (hq.2 u _ hu)).1 (by decide)

/-- **With the same requirement on the whole activation, the default, the spin is not safe**: the
requirement owed in the inner loop binds until the activation returns. -/
example : ¬ SafeRun spinF bad owesInner noReturn leaves (.call 0 [], ()) := fun h =>
  (safeRun_prog_default_iff.mp h Orc.zero).2.1
    (TStep.actSilentDiv_of_cycle (y := (.exec 0 [], ())) (TStep.Star.single rfl) rfl
      (by decide) (spin_cycle Orc.zero))

/-- `L: br L`, from the frame `0`: an inner loop that never ends. -/
def stuckF : FrameSem SM Nat Nat Nat where
  init _ := pure 0
  fstep fr := pure (.inl fr)
  resume fr _ := pure (.inl fr)

/-- **A program stuck in the inner loop is not safe** under the requirement on the loop: its
one-state cycle stays in the loop. -/
example : ¬ SafeRun stuckF bad owesInner noReturn leaves (.call 0 [], ()) (stay := inInner) :=
  fun h => (h Orc.zero).2.1 <|
    (TStep.actQuietDivIn_of_cycle (prog := fun _ => false) (y := (.exec 0 [], ())) (n := 1)
      (TStep.Star.single rfl) rfl (by decide) rfl rfl fun j z hj hz => by
        obtain rfl : j = 0 := by omega
        cases hz
        rfl).anti fun _ h => h.elim

/-! ## An exemption the language chooses -/

/-- `f: call g` and `g: L: br L`: the call `0` calls `1`, whose frame spins silently. -/
def waitF : FrameSem SM Nat Nat Nat where
  init c := pure c
  fstep fr := pure (if fr = 0 then .inr (.inr (1, 0)) else .inl fr)
  resume fr _ := pure (.inl fr)

/-- The caller, at depth `1`, owes progress; its callee owes none. -/
def owesCaller (k : Nat) (_ : MState Nat Nat Nat × Unit) : Bool := k == 1

/-- The states of the wait: the two calls and the two frames. -/
def WaitState (x : MState Nat Nat Nat × Unit) : Prop :=
  x = (.call 0 [], ()) ∨ x = (.exec 0 [], ()) ∨ x = (.call 1 [0], ()) ∨ x = (.exec 1 [0], ())

/-- From every state of the wait, the run stays among them and reaches the callee's spin. -/
theorem wait_reaches (o : Orc) {x y : MState Nat Nat Nat × Unit} {t : List Nat}
    (h : (SemM.machineStep waitF o).Star x t y) (hx : WaitState x) :
    WaitState y ∧ ∃ u, (SemM.machineStep waitF o).Star y u (.exec 1 [0], ()) := by
  have h0 : SemM.machineStep waitF o (.call 0 [], ()) = ([], .inl (.exec 0 [], ())) := rfl
  have h1 : SemM.machineStep waitF o (.exec 0 [], ()) = ([], .inl (.call 1 [0], ())) := rfl
  have h2 : SemM.machineStep waitF o (.call 1 [0], ()) = ([], .inl (.exec 1 [0], ())) := rfl
  have h3 : SemM.machineStep waitF o (.exec 1 [0], ()) = ([], .inl (.exec 1 [0], ())) := rfl
  induction h with
  | refl =>
    refine ⟨hx, ?_⟩
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨_, ((TStep.Star.single h0).trans (TStep.Star.single h1)).trans (TStep.Star.single h2)⟩
    · exact ⟨_, (TStep.Star.single h1).trans (TStep.Star.single h2)⟩
    · exact ⟨_, TStep.Star.single h2⟩
    · exact ⟨_, .refl _⟩
  | next s s' s'' es t hst _ ih =>
    apply ih
    rcases hx with rfl | rfl | rfl | rfl
    · rw [h0] at hst; cases hst; exact .inr (.inl rfl)
    · rw [h1] at hst; cases hst; exact .inr (.inr (.inl rfl))
    · rw [h2] at hst; cases hst; exact .inr (.inr (.inr rfl))
    · rw [h3] at hst; cases hst; exact .inr (.inr (.inr rfl))

/-- The callee's frame is a one-state silent cycle above its depth, `2`. -/
theorem wait_cycle (o : Orc) :
    TStep.silentAbove? (SemM.machineStep waitF o) (·.1.depth) 2 1 (.exec 1 [0], ()) =
      some (.exec 1 [0], ()) := rfl

/-- **By default the callee is exempt, so the wait is a safe run**: the callee owes no progress,
and its never returning excuses its caller. -/
theorem wait_safe : SafeRun waitF bad owesCaller noReturn leaves (.call 0 [], ()) := by
  intro o
  have hdiv := (TStep.silentAbove_of_cycle (by decide) (wait_cycle o)).divAbove
  refine ⟨fun ⟨t, e, s, hh, _⟩ => ?_, fun ⟨k, t, x, hs, _, ho, _, hb⟩ => ?_,
    TStep.not_actNoReturn_of_not_owesReturn fun _ _ _ _ _ h => Bool.false_ne_true h⟩
  · obtain ⟨u, hu⟩ := (wait_reaches o (.refl _) (.inl rfl)).2
    obtain ⟨u', hu'⟩ := TStep.Halts.of_star hu hh
    exact hdiv.not_halts hu'
  · obtain rfl : k = 1 := by simpa [owesCaller] using ho
    obtain ⟨u, hu⟩ := (wait_reaches o hs (.inl rfl)).2
    exact hb ⟨u, _, 2, hu, rfl, Nat.le_refl _, rfl, hdiv⟩

/-- **Under an exemption that holds of no activation, the wait is not safe**: nothing excuses the
caller, which owes progress and waits forever, silently. -/
example :
    ¬ SafeRun waitF bad owesCaller noReturn leaves (.call 0 [], ()) (exempt := fun _ _ => False) :=
  fun h => by
    obtain ⟨u, hu⟩ := (wait_reaches Orc.zero (.refl _) (.inl rfl)).2
    exact (h Orc.zero).2.1 ⟨1, u, _, hu, by decide, rfl,
      ⟨⟨TStep.silentAbove_of_cycle (k := 1) (n := 1) (by decide) rfl, fun _ _ _ h => h⟩,
        fun _ _ _ => trivial⟩,
      fun ⟨_, _, _, _, _, _, he, _⟩ => he⟩

/-! ## The named defaults -/

/-- **The parameter defaults are the named ones.** -/
example : SafeRun F bad owes owes leaves (.call 0 [], ()) =
    SafeRun F bad owes owes leaves (.call 0 [], ()) SafeRun.defaultProg SafeRun.defaultStay
      (SafeRun.defaultExempt owes) :=
  rfl

/-- **By default no step counts as progress, and an activation that owes no progress is
exempt.** -/
example (k : Nat) (x : MState Nat Nat Nat × Unit) :
    SafeRun.defaultProg x = False ∧ SafeRun.defaultExempt owes k x = (owes k x = false) :=
  ⟨rfl, rfl⟩

end FVM.Tests.Core.Effects.SafeRun
