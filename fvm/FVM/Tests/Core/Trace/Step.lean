import FVM.Core.Trace.Step

/-!
# Tests for `FVM.Core.Trace.Step`

Five toy steps, read as step sequences without the trace base: a countdown halts and does not
diverge; a server emits forever, so it diverges eventfully, and a constant measure shows that it
reaches no silent divergence; a spin and `puts; spin` reach one (`ReachesSilentDiv`); a server with
silent stretches needs a non-constant measure. Two counting loops, one with a check that stops it
beyond a bound, agree up to the bound (`TStep.AgreeOn`). `FVM.Tests.Core.Trace.Classify` reads the
runs of the same steps in `T`.
-/

namespace FVM.Tests.Core.Trace.Step

open FVM

inductive Ev where
  | puts
  | tick
  deriving DecidableEq, Repr

/-- `while (n > 0) { call @tick(); n-- }` -/
def countdownSt : TStep Ev Nat Unit := fun n =>
  if n = 0 then ([], .inr ()) else ([.tick], .inl (n - 1))

/-- `L0: call @puts(); br L0` -/
def serverSt : TStep Ev Unit Empty := fun _ => ([.puts], .inl ())

/-- `L0: br L0` -/
def spinSt : TStep Ev Unit Empty := fun _ => ([], .inl ())

/-- `call @puts(); L0: br L0`, the flag records whether `puts` was emitted. -/
def putsSpinSt : TStep Ev Bool Empty := fun b => if b then ([], .inl true) else ([.puts], .inl true)

/-- `L0: call @puts(); n = 3; L1: if n > 0 { n--; br L1 } else br L0`: three silent steps between
two events. -/
def pulseSt : TStep Ev Nat Empty := fun n => if n = 0 then ([.puts], .inl 3) else ([], .inl (n - 1))

#guard countdownSt 2 == ([.tick], .inl 1)
#guard countdownSt 0 == ([], .inr ())
#guard pulseSt 0 == ([.puts], .inl 3)

/-! ## Finite and halting step sequences -/

example : countdownSt.Star 3 [.tick, .tick] 1 :=
  TStep.Star.trans (t := [Ev.tick]) (t' := [Ev.tick]) (s' := 2) (.single rfl) (.single rfl)

theorem countdown_halts : countdownSt.Halts 2 [.tick, .tick] () :=
  .next 2 1 [Ev.tick] [Ev.tick] () rfl (.next 1 0 [Ev.tick] [] () rfl (.ret 0 [] () rfl))

/-- A halting run does not diverge: the step is a function. -/
example : ¬ countdownSt.Diverges 2 := TStep.not_diverges_of_halts countdownSt countdown_halts

/-- The event at index `1` of the trace is emitted within two steps. -/
example : countdownSt.EmitsIndex 3 1 := ⟨[.tick], 2, .single rfl, [.tick], .inl 1, rfl, by decide⟩

/-! ## Divergence, silent or not -/

/-- The server's step sequence is infinite. -/
example : serverSt.Diverges () :=
  TStep.Diverges.coinduct serverSt (fun _ => True) (fun _ _ => ⟨(), [.puts], rfl, trivial⟩) ()
    trivial

/-- A total step that never halts diverges: the server has no result at all. -/
example : serverSt.Diverges () := TStep.diverges_of_not_halts serverSt fun ⟨_, r, _⟩ => r.elim

/-- Every step of the server emits, so a constant measure rules out a silent divergence. -/
example : ¬ serverSt.ReachesSilentDiv () :=
  TStep.not_reachesSilentDiv_of_measure serverSt (fun _ => True) (fun _ => 0)
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ h => by simp [serverSt] at h) () trivial

theorem spin_silentForever : spinSt.SilentForever () :=
  TStep.SilentForever.coinduct spinSt (fun _ => True) (fun _ _ => ⟨(), rfl, trivial⟩) () trivial

example : spinSt.ReachesSilentDiv () := ⟨[], (), .refl _, spin_silentForever⟩

/-- After its event, `puts; spin` is silent forever. -/
theorem putsSpin_silentForever : putsSpinSt.SilentForever true :=
  TStep.SilentForever.coinduct putsSpinSt (· = true) (fun _ h => ⟨true, by subst h; rfl, rfl⟩) _ rfl

theorem putsSpin_reachesSilentDiv : putsSpinSt.ReachesSilentDiv false :=
  ⟨[.puts], true, .single rfl, putsSpin_silentForever⟩

/-- The silent steps of the pulse decrease `n`: no silent divergence. -/
example : ¬ pulseSt.ReachesSilentDiv 2 :=
  TStep.not_reachesSilentDiv_of_measure pulseSt (fun _ => True) (fun n => n)
    (fun _ _ _ _ _ => trivial)
    (fun n n' _ h => by unfold pulseSt at h; split at h <;> simp_all <;> omega) 2 trivial

/-! ## Two event steps that agree -/

/-- `n = 0; L0: if n = 4 { ret } else { call @tick(); n++; br L0 }`, which ends with `some ()`. -/
def upSt : TStep Ev Nat (Option Unit) := fun n =>
  if n = 4 then ([], .inr (some ())) else ([.tick], .inl (n + 1))

/-- The same loop with a check: beyond `k`, the step emits `tick` and stops with `none`. -/
def upCapSt (k : Nat) : TStep Ev Nat (Option Unit) := fun n =>
  if k < n then ([.tick], .inr none) else upSt n

/-- Up to `4` the checked step is `upSt`, and its steps that continue stay up to `4`. -/
theorem upCap_agreeOn : (upCapSt 4).AgreeOn upSt (· ≤ 4) := fun n hn =>
  ⟨by simp [upCapSt, Nat.not_lt.2 hn], fun es n' h => by
    unfold upCapSt upSt at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; omega⟩

theorem up_halts : upSt.Halts 2 [.tick, .tick] (some ()) :=
  .next 2 3 [Ev.tick] [Ev.tick] _ rfl (.next 3 4 [Ev.tick] [] _ rfl (.ret 4 [] _ rfl))

/-- A step sequence of `upSt` from a state where they agree is one of the checked step. -/
example : (upCapSt 4).Halts 2 [.tick, .tick] (some ()) :=
  upCap_agreeOn.symm.halts up_halts (by decide)

/-- A finite sequence to `4`, then the step that leaves from `4`, halts. -/
example : upSt.Halts 2 [.tick, .tick] (some ()) :=
  TStep.halts_of_star (.next 2 3 4 [Ev.tick] [Ev.tick] rfl (.single rfl)) rfl

end FVM.Tests.Core.Trace.Step
