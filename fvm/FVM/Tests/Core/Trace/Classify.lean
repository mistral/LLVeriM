import FVM.Core.Trace.Classify
import FVM.Tests.Core.Trace.Step
import Std.Tactic.Do

/-!
# Tests for `FVM.Core.Trace.Classify`

The toy steps of `FVM.Tests.Core.Trace.Step`, one of each kind, read off their runs in `T`: a
countdown halts, a server diverges eventfully (no silent divergence, by the measure rule), a spin
diverges silently. The two counting loops of `FVM.Tests.Core.Trace.Step` have the same run where
they agree (`TStep.AgreeOn.run_eq`), and the checked one stops after a prefix of the other's events
(`TStep.run_eq_or_stops`).
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Trace.Classify

open FVM FVM.Tests.Core.Trace.Step

#guard (countdownSt.run 3).toOption == some ([.tick, .tick, .tick], ())

example : countdownSt.Halts 2 [.tick, .tick] () := by
  refine (TStep.run_eq_ret_iff countdownSt 2 _ ()).mp ?_
  rw [TStep.run_of_step_inl _ (s' := 1) (es := [.tick]) rfl,
    TStep.run_of_step_inl _ (s' := 0) (es := [.tick]) rfl,
    TStep.run_of_step_inr _ (es := []) rfl]
  rfl

/-- The server never diverges silently: every step emits, so a constant measure works. -/
theorem server_eventful (h : List Ev) :
    wp (serverSt.run ()) (fun _ _ => True) DivPost.eventful h :=
  TStep.wp_eventful_of_measure serverSt (fun _ => True) (fun _ => 0) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ h => by simp [serverSt] at h) () trivial h

/-- So its run is a divergence with an infinite trace. -/
theorem server_infinite : ∃ u, serverSt.run () = .div u ∧ ∀ n, u n ≠ none := by
  rcases TStep.classify serverSt () with ⟨_, r, _⟩ | ⟨_, _, hsd⟩ | h
  · exact r.elim
  · exact absurd hsd ((TStep.not_reachesSilentDiv_iff_wp serverSt () []).mpr (server_eventful []))
  · obtain ⟨u, h, hinf, _⟩ := h; exact ⟨u, h, hinf⟩

/-- The spin diverges silently (`spin_silentForever`): its run is the bottom. -/
example : spinSt.run () = .div Str.empty := (TStep.run_eq_bot_iff spinSt ()).mpr spin_silentForever

/-! ## `puts; spin`: silent divergence after an event -/

/-- Its silent divergence (`putsSpin_reachesSilentDiv`) is divergence with a finite trace: here,
exactly `[puts]`. -/
example : ∃ t, putsSpinSt.run false = .div (Str.ofList t) :=
  (TStep.reachesSilentDiv_iff_finite putsSpinSt false).mp putsSpin_reachesSilentDiv

theorem putsSpin_run : putsSpinSt.run false = .div (Str.ofList [.puts]) := by
  have hspin : putsSpinSt.run true = .div Str.empty :=
    (TStep.run_eq_bot_iff _ _).mpr putsSpin_silentForever
  rw [TStep.run_of_step_inl _ (s' := true) (es := [.puts]) rfl, hspin]; rfl

/-- The eventful postcondition `DivPost.eventful` fails on it, from any history. -/
example (h : List Ev) : ¬ wp (putsSpinSt.run false) (fun _ _ => True) DivPost.eventful h :=
  fun hw => (TStep.not_reachesSilentDiv_iff_wp putsSpinSt false h).mpr hw putsSpin_reachesSilentDiv

/-! ## A non-constant measure: a server with silent stretches -/

/-- The pulse reaches no silent divergence (`FVM.Tests.Core.Trace.Step`), by the `vcgen`-shaped
rule: one triple per step, proved by `vcgen` through `T.ret_spec`. -/
example : wp (pulseSt.run 2) (fun _ _ => True) DivPost.eventful [] := by
  refine TStep.wp_eventful_of_measure_vc pulseSt (fun _ => True) (fun n => n) (fun n _ => ?_) 2
    trivial []
  unfold TStep.toT pulseSt
  vcgen
  rename_i h hh
  subst hh
  split <;> simp [TStep.EventfulPost] <;> omega

/-! ## Fixpoint traces without gaps, with steps that can themselves diverge -/

/-- Fixpoint traces have no gap. -/
example (n : Nat) : (countdownSt.run n).GapFree := TStep.run_gapFree countdownSt n

/-- So a known index of the trace has every earlier one known. -/
example {u : Str Ev} (h : serverSt.run () = .div u) (hu : u 5 = some .puts) :
    ∃ e, u 2 = some e := by
  have : (serverSt.run ()).GapFree := TStep.run_gapFree serverSt ()
  rw [h] at this
  exact Str.GapFree.known_lt this (by omega) hu

/-- A loop whose step diverges at `0` (after emitting `puts`) and ticks otherwise. -/
def stepD (n : Nat) : T Ev (Nat ⊕ Nat) :=
  if n = 0 then .div (Str.ofList [.puts]) else .ret [.tick] (.inl (n - 1))

theorem stepD_gapFree (n : Nat) : (stepD n).GapFree := by
  unfold stepD; split
  · exact Str.gapFree_ofList _
  · exact T.gapFree_ret _ _

example (n : Nat) : (iter stepD n).GapFree := T.iter_gapFree stepD stepD_gapFree n

theorem iterD_two : iter stepD 2 = .div (Str.ofList [.tick, .tick, .puts]) := by
  rw [iter_unfold]; simp only [stepD]; simp
  rw [iter_unfold]; simp only [stepD]; simp
  rw [iter_unfold]; simp only [stepD]; simp [Str.ofList]

/-- `T.classify` puts it in the middle kind: divergence with a finite trace. -/
example : ∃ l, iter stepD 2 = .div (Str.ofList l) := by
  rcases T.classify (T.iter_gapFree stepD stepD_gapFree 2) with ⟨l, a, h⟩ | h | ⟨u, h, hinf⟩
  · rw [iterD_two] at h; cases h
  · exact h
  · rw [iterD_two] at h; cases h; exact absurd hinf (DivPost.not_eventful_ofList _)

/-! ## Two event steps that agree -/

#guard (upSt.run 0).toOption == some ([.tick, .tick, .tick, .tick], some ())
-- Under a check at `2`, the step from `3` emits its own `tick` and stops with `none`.
#guard ((upCapSt 2).run 0).toOption == some ([.tick, .tick, .tick, .tick], none)

/-- Two halting step sequences from one state end alike (`TStep.halts_unique`). -/
example {t : List Ev} {r : Option Unit} (h : upSt.Halts 2 t r) : r = some () :=
  TStep.halts_unique _ h up_halts

/-- Where they agree, the two runs are equal (`TStep.AgreeOn.run_eq`). -/
example : (upCapSt 4).run 2 = upSt.run 2 := upCap_agreeOn.run_eq (by decide)

/-- The checked step agrees with `upSt` except where it stops with `none`, so its run is `upSt`'s
or it stopped after a prefix of `upSt`'s events (`TStep.run_eq_or_stops`). -/
example (k n : Nat) :
    (upCapSt k).run n = upSt.run n ∨
      ∃ l x l' r, upSt.Star n l x ∧ upCapSt k x = (l', .inr r) ∧ r = none ∧
        (upCapSt k).run n = .ret (l ++ l') r ∧ upSt.run n = T.prepend l (upSt.run x) :=
  TStep.run_eq_or_stops (fun x => by
    by_cases h : k < x
    · exact .inr ⟨[.tick], none, by simp [upCapSt, h], rfl⟩
    · exact .inl (by simp [upCapSt, h])) n

end FVM.Tests.Core.Trace.Classify
