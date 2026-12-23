import FVM.Core.Effects.Erase
import FVM.Tests.Core.Effects.Adequacy
import Std.Tactic.Do

/-!
# Tests for `FVM.Core.Effects.Erase`

The erasure of the semantic monad to `LogM`, over the log base: it commutes with `iter`, computes
the events into the log, and erases the commands a block uses, `tryCatch` and the state commands
to their `LogM` forms (`simp`). Triples through the erasure: `simp` shows that a block written over
the log base is the erasure of the block over `SemM` (`erase_blk`), so its triple, proved by
`vcgen` over the log base, holds over `SemM` (`SemM.triple_erase_iff`, `SemM.triple_of_erase`,
`SemM.wp_erase`).

The machine and the big step of a frame semantics over `SemM` erase to the machine and the big step
of the erased frame semantics over the log base (`SemM.runM_erase`, `SemM.callBig_erase`):
* on the toy language over `SemM String Unit Nat` (`FVM.Tests.Core.Effects.Toy`), whose primitives
  emit events and abort: the erased runs compute the same events and the same result or outcome
  (`#guard`), with the events in the log the base keeps in a state;
* on a recursive frame semantics that reads the internal oracle at each call but the last: the
  erased runs read it at the same indices;
* a call that never ends erases to `none` (`SemM.erase_eq_none_iff`), here `spin`, whose run
  `FVM.Tests.Core.Effects.Adequacy` shows to diverge (`spin_finite`).
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Effects.Erase

open FVM

inductive Ev where
  | tick
  deriving DecidableEq, Repr

abbrev M := SemM Unit Ticks Ev

/-- Counts down from `n`, emitting `tick` at each step: an `iter` over `SemM`. -/
def step (n : Nat) : M (Nat ⊕ Nat) :=
  if n = 0 then pure (.inr 0) else do SemM.emit .tick; pure (.inl (n - 1))

example (n : Nat) : SemM.erase (iter step n) = iter (fun s => SemM.erase (step s)) n :=
  SemM.erase_iter step n

#guard ((SemM.erase (iter step 2) Orc.zero {} [] : Option _).map fun ((_, _), h) => h) ==
  some [Ev.tick, Ev.tick]

/-! ## Triples through the erasure

A triple proved by `vcgen` over the log base holds over `SemM`. -/

/-- A block over `SemM`: an internal choice, an outcome when it answers `0`, an event. -/
def blk : M Nat := do
  let v ← chooseInt
  if v = 0 then throw ()
  SemM.emit .tick
  pure (100 / v)

/-- The same block written over the log base, which appends its events to the log it keeps in a
state. -/
def blkLog : LogM Unit Ticks Ev Nat := do
  let v ← chooseInt
  if v = 0 then throw ()
  LogM.emit .tick
  pure (100 / v)

/-- `simp` computes the erasure of `blk` from the commands' erasure lemmas. -/
theorem erase_blk : SemM.erase blk = blkLog := by
  simp [blk, blkLog]

/-- `vcgen` on the block over the log base, which appends its event to the log. -/
theorem blkLog_spec :
    ⦃ fun o (s : Ticks) (h : List Ev) => s.int = 0 ∧ o.int 0 ≠ 0 ∧ h = [] ⦄ blkLog
    ⦃ fun r o _ h => r = 100 / o.int 0 ∧ h = [.tick]; ((fun _ _ _ => False), fun _ => False) ⦄ := by
  vcgen [blkLog, LogM.emit]
  all_goals simp_all

/-- The same triple over `SemM`, with the constant divergence postcondition. -/
example : ⦃ fun o (s : Ticks) (h : List Ev) => s.int = 0 ∧ o.int 0 ≠ 0 ∧ h = [] ⦄ blk
    ⦃ fun r o _ h => r = 100 / o.int 0 ∧ h = [.tick]; ((fun _ _ _ => False), fun _ => False) ⦄ :=
  (SemM.triple_erase_iff blk _ _ _ _).mp (erase_blk ▸ blkLog_spec)

/-- ... by the one-way form `SemM.triple_of_erase`. -/
example : ⦃ fun o (s : Ticks) (h : List Ev) => s.int = 0 ∧ o.int 0 ≠ 0 ∧ h = [] ⦄ blk
    ⦃ fun r o _ h => r = 100 / o.int 0 ∧ h = [.tick]; ((fun _ _ _ => False), fun _ => False) ⦄ :=
  SemM.triple_of_erase (erase_blk ▸ blkLog_spec)

/-- `SemM.wp_erase` at fixed oracles and state: the `wp` of the erasure is the `wp` of the run with
a constant divergence postcondition, here read on the zero oracles, where the block ends with the
outcome `()`. -/
example : wp (SemM.erase blk) (fun _ _ _ _ => False) ((fun _ _ h => h = []), fun _ => False)
    Orc.zero {} [] := by
  rw [SemM.wp_erase, SemM.wp_eq]
  rfl

/-- `tryCatch` and the state commands erase to their `LogM` forms. -/
example (x : M Nat) (k : Unit → M Nat) :
    SemM.erase (tryCatch x k) = tryCatch (SemM.erase x) (fun e => SemM.erase (k e)) := by simp

example : SemM.erase (do let s ← get; set (s.bump .int); modify id : M PUnit) =
    (do let s ← get; set (s.bump .int); modify id : LogM Unit Ticks Ev PUnit) := by simp

example (x : M Nat) (o : Orc) (s : Ticks) :
    SemM.erase x o s [] = none ↔ ∃ t, x.run o s = .div t := SemM.erase_eq_none_iff x o s []

end FVM.Tests.Core.Effects.Erase

namespace FVM.Tests.Core.Effects.EraseFrameSem

open FVM FVM.SemM FVM.Tests.Core.Machine.Toy FVM.Tests.Core.Effects.Toy
  FVM.Tests.Core.Effects.Adequacy

/-! ## The erasure of a frame semantics

The machine and the big step of a frame semantics over `SemM` erase to the machine and the big
step of the erased frame semantics over the log base (`SemM.runM_erase`, `SemM.callBig_erase`). -/

/-! ### The toy language -/

/-- The toy language over `SemM`. -/
abbrev F : FrameSem TM Call Frame Nat := sem prog

example (s : MState Call Frame Nat) : SemM.erase (runM F s) = runM F.erase s := runM_erase F s

example (c : Call) : SemM.erase (callBig F c) = callBig F.erase c := callBig_erase F c

/-- A run over the log base from the empty log, observed: the log, and the result or outcome. -/
def obsLog (x : LogM String Unit Nat Nat) : Option (List Nat × (String ⊕ Nat)) :=
  (x Orc.zero () []).map fun ((r, _), l) => (l, match r with | .ok v => .inr v | .error e => .inl e)

-- The erased machine and big step compute the events of the runs over `SemM`.
#guard obsLog (runM F.erase (.call (0, [3]) [])) == some ([1, 1, 2], .inr 6)
#guard obsLog (callBig F.erase (3, [3])) == some ([1, 1, 2, 6, 2, 6], .inr 14)
#guard obsLog (callBig F.erase (5, [])) == some ([], .inl "no block")
#guard (List.range 6).all fun n =>
  obsLog (callBig F.erase (3, [n])) == obsTM (callBig F (3, [n])) &&
    obsLog (runM F.erase (.call (3, [n]) [])) == obsTM (callBig F (3, [n]))

-- The erasure appends to the log it starts from.
#guard ((callBig F.erase (0, [3]) : LogM _ _ _ _) Orc.zero () [9]).map (·.2) == some [9, 1, 1, 2]

/-- `spin` never ends: its erased call is `none`, from every log and at every oracle. -/
example (o : Orc) (l : List Nat) : callBig F.erase (4, []) o () l = none := by
  rw [← callBig_erase]
  obtain ⟨t, ht⟩ := spin_finite o
  exact (SemM.erase_eq_none_iff _ o () l).mpr ⟨_, ht⟩

/-! ### A frame semantics that reads the internal oracle -/

abbrev M := SemM Unit Ticks Nat

/-- The call `n + 1` reads an internal choice and emits the answer, calls `n`, and returns `n + 1`
plus the callee's result; the call `0` returns `0`. -/
def G : FrameSem M Nat Nat Nat where
  init n := pure n
  fstep
    | 0 => pure (.inr (.inl 0))
    | f + 1 => chooseInt >>= fun x => SemM.emit x >>= fun _ => pure (.inr (.inr (f, f + 1)))
  resume f r := pure (.inr (f + r))

/-- The oracles that answer ten times the index to every internal choice. -/
def tens : Orc := ⟨fun j => 10 * j, fun _ => 0⟩

/-- A run over `SemM`, observed: the events, the result, and the final internal counter. -/
def obsRun (x : M Nat) : Option (List Nat × Option Nat × Nat) :=
  (x.run tens {}).toOption.map fun (l, r, s) => (l, r.toOption, s.int)

/-- A run over the log base from the empty log, observed the same way. -/
def obsRunLog (x : LogM Unit Ticks Nat Nat) : Option (List Nat × Option Nat × Nat) :=
  (x tens {} []).map fun ((r, s), l) => (l, r.toOption, s.int)

#guard obsRun (callBig G 3) == some ([0, 10, 20], some 6, 3)
#guard obsRunLog (callBig G.erase 3) == some ([0, 10, 20], some 6, 3)
#guard obsRunLog (runM G.erase (.call 3 [])) == some ([0, 10, 20], some 6, 3)
#guard (List.range 5).all fun n => obsRunLog (callBig G.erase n) == obsRun (callBig G n)

example (n : Nat) : SemM.erase (callBig G n) = callBig G.erase n := callBig_erase G n

end FVM.Tests.Core.Effects.EraseFrameSem
