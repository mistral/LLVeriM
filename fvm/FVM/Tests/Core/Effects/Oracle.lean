import FVM.Core.Effects.Monad
import Std.Tactic.Do

/-!
# Tests for `FVM.Core.Effects.Oracle`

Choice by index: each kind reads its own oracle at its own counter, and advances only that
counter. Checked by execution and by `vcgen` on a state that holds the counters through `HasTicks`
next to a field of its own. An internal choice and an environment answer commute: in either order
they leave the same state (`HasTicks.bump_comm`), and they give the same run, whatever follows
them, at every oracle and from every state. Oracles that answer from lists (`Orc.ofList`) are read
one entry per choice of their kind (`chooseInt_ofList`, `chooseEnv_ofList`, `Orc.reads_ofList_env`),
and a run repeats at the replay of the answers at the indices less than its final counters
(`Orc.record`, `Orc.replay`, `Orc.reads_replay`). Compiled code reads those lists through arrays
(`Orc.ofList_eq_ofListArray`): a definition that calls `Orc.ofList` calls `Orc.ofListArray` once
compiled, and 100000 answers read from lists take time linear in their number.
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Effects.Oracle

open FVM

/-- A state with a field of its own besides the counters, which `HasTicks` reads and replaces. -/
structure St where
  data : Nat → Nat
  ticks : Ticks

instance : HasTicks St where
  ticks s := s.ticks
  setTicks s t := { s with ticks := t }
  ticks_setTicks _ _ := rfl
  setTicks_ticks _ := rfl
  setTicks_setTicks _ _ _ := rfl

@[simp] theorem St.tick_eq (s : St) (k : ChoiceKind) : HasTicks.tick s k = s.ticks.get k := rfl
@[simp] theorem St.bump_data (s : St) (k : ChoiceKind) (a : Nat) :
    (HasTicks.bump s k).data a = s.data a := rfl
@[simp] theorem St.bump_ticks (s : St) (k : ChoiceKind) :
    (HasTicks.bump s k).ticks = s.ticks.bump k := rfl

abbrev M := SemM Unit St Unit

/-- Two internal choices and one environment answer. -/
def three : M (Nat × Nat × Nat) := do
  let a ← chooseInt
  let e ← chooseEnv
  let b ← chooseInt
  pure (a, e, b)

def orc : Orc := ⟨fun i => 10 + i, fun i => 20 + i⟩

def obs : Option ((Nat × Nat × Nat) × Ticks) :=
  match (three.run orc ⟨fun _ => 0, {}⟩).toOption with
  | some (_, .ok r, s) => some (r, s.ticks)
  | _ => none

#guard obs == some ((10, 20, 11), { int := 2, env := 1 })
#guard Orc.zero.get .env 5 == 0
#guard (Ticks.bump {} .env) == { int := 0, env := 1 }

/-- Reading by index: the answers are the oracles at the counters, which advance per kind. -/
theorem three_spec :
    ⦃ fun _ (s : St) _ => s.ticks = {} ⦄ three
    ⦃ fun r o s _ => r = (o.int 0, o.env 0, o.int 1) ∧ s.ticks = { int := 2, env := 1 };
      (((fun _ _ _ => False), DivPost.total) : SemM.EPost Unit St Unit) ⦄ := by
  vcgen [three]
  simp_all

/-- `simp` alone reaches the normal form of counters, a literal `⟨int, env⟩`. -/
example : ((({} : Ticks).bump .int).bump .env).bump .int = { int := 2, env := 1 } := by simp

example (t : Ticks) : (t.bump .int).get .env = t.get .env := by simp

/-- An internal choice and an environment answer commute on the state. -/
example (s : St) : HasTicks.bump (HasTicks.bump s .int) .env =
    HasTicks.bump (HasTicks.bump s .env) .int := HasTicks.bump_comm s .int .env

/-- Hence `chooseInt` and `chooseEnv`, taken in either order, reach the same state, at every
oracle. -/
example (o : Orc) (s : St) :
    (do let _ ← chooseInt; chooseEnv : SemM Unit St Unit Nat).run o s =
      .ret [] (.ok (o.env (s.ticks.env)), HasTicks.bump (HasTicks.bump s .int) .env) ∧
    (do let _ ← chooseEnv; chooseInt : SemM Unit St Unit Nat).run o s =
      .ret [] (.ok (o.int (s.ticks.int)), HasTicks.bump (HasTicks.bump s .int) .env) := by
  rw [HasTicks.bump_comm s .int .env]
  exact ⟨rfl, rfl⟩

/-- The run of a choice, by definition. -/
theorem run_choose {ε σ E : Type} [HasTicks σ] (k : ChoiceKind) (o : Orc) (s : σ) :
    SemM.run (choose k : SemM ε σ E Nat) o s =
      .ret [] (.ok (o.get k (HasTicks.tick s k)), HasTicks.bump s k) :=
  rfl

/-- An internal choice and an environment answer give the same program in either order, at every
oracle and from every state. -/
example {ε σ E α : Type} [HasTicks σ] (f : Nat → Nat → SemM ε σ E α) (o : Orc) (s : σ) :
    SemM.run (do let a ← (chooseInt : SemM ε σ E Nat); let b ← chooseEnv; f a b) o s =
      SemM.run (do let b ← (chooseEnv : SemM ε σ E Nat); let a ← chooseInt; f a b) o s := by
  rw [SemM.run_bind, SemM.run_bind, run_choose, run_choose]
  simp only [T.ret_bind, T.prepend_nil]
  rw [SemM.run_bind, SemM.run_bind, run_choose, run_choose]
  simp only [T.ret_bind, T.prepend_nil]
  rw [HasTicks.tick_bump_of_ne s (by decide : ChoiceKind.int ≠ .env),
    HasTicks.tick_bump_of_ne s (by decide : ChoiceKind.env ≠ .int), HasTicks.bump_comm s .int .env]

/-! ## Oracles from lists, and replay -/

#guard (Orc.ofList [3, 1, 4] [9]).int 1 == 1
#guard (Orc.ofList [3, 1, 4] [9]).int 7 == 0
#guard (Orc.ofList [3, 1, 4] [9]).env 0 == 9

-- At `ofList`, the run of `three` reads the internal list one entry per internal choice, and the
-- environment list apart: `(5, 7, 6)`.
#guard match (three.run (Orc.ofList [5, 6] [7]) ⟨fun _ => 0, {}⟩).toOption with
  | some (_, .ok r, s) => r == (5, 7, 6) && s.ticks == { int := 2, env := 1 }
  | _ => false

-- Replay: `three` at `orc` ends at counters `⟨2, 1⟩`; the record of `orc` at the indices less than
-- them is `[10, 11]` and `[20]`, and `three` runs at the replay as at `orc`.
#guard orc.record ⟨2, 1⟩ == ([10, 11], [20])
#guard match (three.run (orc.replay ⟨2, 1⟩) ⟨fun _ => 0, {}⟩).toOption with
  | some (_, .ok r, _) => r == (10, 20, 11)
  | _ => false

/-- At the indices less than the counters, the replay answers as the oracle; from them on, zero. -/
example : (orc.replay ⟨2, 1⟩).get .int 1 = orc.get .int 1 := Orc.replay_get_lt (by decide)

#guard (orc.replay ⟨2, 1⟩).int 2 == 0

/-- A sequence of choices reads at the replay of its oracles what it read at them. -/
example : (orc.replay (Ticks.bumps {} [.int, .env, .int])).reads {} [.int, .env, .int] =
    orc.reads {} [.int, .env, .int] :=
  Orc.reads_replay orc {} _

#guard orc.reads {} [.int, .env, .int] == [10, 20, 11]

/-- From zero counters, environment answers at `ofList` read the environment list. -/
example : (Orc.ofList [5, 6] [7, 8]).reads {} (List.replicate 2 .env) = [7, 8] :=
  Orc.reads_ofList_env [5, 6] [7, 8]

/-- Empty lists are the zero oracles. -/
example : Orc.ofList [] [] = Orc.zero := Orc.ofList_nil

/-- An internal choice at `ofList`, at internal counter `1`, reads the second entry. -/
example (s : St) (h : s.ticks.int = 1) :
    (chooseInt : SemM Unit St Unit Nat).run (Orc.ofList [5, 6] [7]) s =
      .ret [] (.ok 6, HasTicks.bump s .int) := by
  have := chooseInt_ofList (ε := Unit) (m := T Unit) [5, 6] [7] s
  simp only [St.tick_eq, Ticks.get_int, h] at this
  exact this

/-- An environment answer at `ofList`, at environment counter `0`, reads the first entry. -/
example (s : St) (h : s.ticks.env = 0) :
    (chooseEnv : SemM Unit St Unit Nat).run (Orc.ofList [5, 6] [7]) s =
      .ret [] (.ok 7, HasTicks.bump s .env) := by
  have := chooseEnv_ofList (ε := Unit) (m := T Unit) [5, 6] [7] s
  simp only [St.tick_eq, Ticks.get_env, h] at this
  exact this

/-! ## Oracles from lists in compiled code

Compiled code reads `Orc.ofList` through arrays (`Orc.ofList_eq_ofListArray`, `@[csimp]`): the
compiled form of a definition that calls `ofList` calls `ofListArray` (`#guard_msgs` on the
compiler's output), and a run that reads 100000 answers from lists of that length ends at once,
where `List.getD` would walk about 5·10⁹ entries. -/

/-- FVM.Orc.ofListArray x_1 x_3 -/
#guard_msgs (substring := true) in
set_option trace.compiler.ir.result true in
/-- An internal answer at the oracles of the list `int`. -/
def answerAt (int : List Nat) (n : Nat) : Nat := (Orc.ofList int []).int n

/-- The sum of the first `n` internal answers at the oracles of the list `0, …, n - 1`. -/
def sumAnswers (n : Nat) : Nat :=
  let o := Orc.ofList (List.range n) []
  (List.range n).foldl (fun s i => s + o.int i) 0

#guard sumAnswers 100000 == 100000 * 99999 / 2
#guard (List.range 6).map (answerAt [3, 1, 4]) == [3, 1, 4, 0, 0, 0]

end FVM.Tests.Core.Effects.Oracle
