import Std.WP

/-!
# The two oracles and choice by index

Every choice reads an oracle `Nat → Nat` at the index given by a counter in the state, then
advances the counter. There are two oracles (docs: effects layer, "Internal choices and environment
answers"):

* `Orc.int` resolves the **internal** choices: the points where the language lets a run go more
  than one way (the bits of a NaN result, for instance). The language leaves them open, so a
  refinement lets the source program pick them;
* `Orc.env` gives the **environment** answers: what a run receives from outside the program, such
  as an external call's result or a callback. They are the same for both programs of a refinement.

A triple quantifies over both oracles, so for a triple the split changes nothing. It matters where
the two are quantified apart: the any-behaviour reading (`SemM.behAny`) ranges over the internal
oracle with the environment oracle fixed, and the two programs of a refinement share the
environment oracle. With a single oracle, a target program that hard-codes an external call's
result would refine its source.

**Why fixed transformers and `HasTicks`, not a `MonadOracle` type class.** The oracles live in a
reader and the counters in the state of the monad `ReaderT Orc (ExceptT ε (StateT σ m))`. In the
reader, by typing, no command changes the oracles that the commands after it read; `withReader`
changes them only inside its argument (docs: effects layer, "Why the oracles are in a reader"). The
specifications, and refinement, must say *which index* of *which oracle* a choice reads, and a
`MonadOracle` type class would hide exactly that. So `choose` is a function over that monad, generic
in the outcome type `ε`, the base monad `m` (the trace base `T`, or the log base
`LogBase E` after erasure) and the state `σ`, which only has to expose its counters
through the type class `HasTicks`. `choose` advances the counters through the named helper
`HasTicks.bump`, whose `@[simp]` lemmas read every counter after a bump: `ticks_bump` all of them,
`tick_bump_self` the counter it advanced, and `tick_bump_int_env` and `tick_bump_env_int` the
other kind's (docs: effects layer, "Reading an oracle by index").

A sequence of choices reads each oracle at consecutive indices, from its counter (`Orc.reads`,
`Orc.reads_eq`). The answers at the indices less than given counters, one list per kind
(`Orc.record`), and the oracles that give them back, and zero from the counters on (`Orc.replay`,
an instance of `Orc.ofList`), let a run be repeated at the answers it read: oracles that agree at
the indices a sequence of choices reads give it the same answers (`Orc.reads_congr`), so the
replay gives it the answers it read (`Orc.reads_replay`). Compiled code reads the lists of
`Orc.ofList` through arrays (`Orc.ofListArray`, installed by the `@[csimp]` lemma
`Orc.ofList_eq_ofListArray`), so that a replay of `n` answers takes time linear in `n`; proofs keep
the lists (docs: effects layer, "Replaying a run").

**Credits.** Safety at every oracle comes from the oracle semantics of Hobor, Appel and Zappa
Nardelli (2008). An oracle for the answers of the environment is CompCert's deterministic `world`
(`Determinism.v`) and CakeML's FFI oracle; both use it for those answers only, where a proof may
assume something of the oracle. Here `Orc.int` also resolves the internal choices, where a triple
must hold at every internal oracle (docs: credits, "The effects layer"). Two oracles, each read by
index through a counter, are FVM's own (docs: credits, "Original to FVM").
-/

open Std.WP Lean.Order

namespace FVM

/-- An oracle: the answer at each index. -/
abbrev Oracle := Nat → Nat

/-- Which oracle a choice reads. -/
inductive ChoiceKind where
  /-- An internal choice: a point where a run may go more than one way. -/
  | int
  /-- An environment answer: a value that a run receives from outside the program. -/
  | env
  deriving DecidableEq, Repr, Inhabited

/-- The two oracles. A run is deterministic once they are fixed. -/
structure Orc where
  /-- Resolves the internal choices. -/
  int : Oracle
  /-- Gives the environment answers. -/
  env : Oracle

namespace Orc

/-- The oracle of a kind. -/
def get (o : Orc) : ChoiceKind → Oracle
  | .int => o.int
  | .env => o.env

@[simp] theorem get_int (o : Orc) : o.get .int = o.int := rfl
@[simp] theorem get_env (o : Orc) : o.get .env = o.env := rfl

/-- The all-zero oracles, for running a program deterministically. -/
def zero : Orc := ⟨fun _ => 0, fun _ => 0⟩

/-- **The oracles that answer from lists**: index `n` of each is its list's `n`-th entry, and zero
past the list's end, as `zero` answers. The replay of a run's answers is such a pair of lists
(`Orc.replay`). -/
def ofList (int env : List Nat) : Orc := ⟨fun n => int.getD n 0, fun n => env.getD n 0⟩

@[simp] theorem ofList_int (int env : List Nat) (n : Nat) :
    (ofList int env).int n = int.getD n 0 := rfl
@[simp] theorem ofList_env (int env : List Nat) (n : Nat) :
    (ofList int env).env n = env.getD n 0 := rfl

/-- Empty lists answer as `zero`. -/
theorem ofList_nil : ofList [] [] = zero := by
  simp only [ofList, zero, List.getD_nil]

/-- **`ofList` read through arrays** (compiled code only, `ofList_eq_ofListArray`): the lists
turned into arrays once, so that each answer takes constant time where `List.getD` walks the list,
and a run that reads `n` answers from the lists takes time linear in `n` rather than quadratic. -/
def ofListArray (int env : List Nat) : Orc :=
  let a := int.toArray
  let b := env.toArray
  ⟨fun n => a[n]?.getD 0, fun n => b[n]?.getD 0⟩

/-- **Compiled code reads `ofList` through arrays**: every definition compiled after this theorem
runs `ofListArray` where it calls `ofList`, `replay` included and in every module that imports this
one. Proofs, `decide` and the kernel keep `ofList`. -/
@[csimp] theorem ofList_eq_ofListArray : @ofList = @ofListArray := by
  funext int env
  simp only [ofList, ofListArray, List.getElem?_toArray, List.getD_eq_getElem?_getD]

end Orc

/-- The next index to read in each oracle. -/
@[ext] structure Ticks where
  /-- Next index in `Orc.int`. -/
  int : Nat := 0
  /-- Next index in `Orc.env`. -/
  env : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace Ticks

/-- The counter of a kind. -/
def get (t : Ticks) : ChoiceKind → Nat
  | .int => t.int
  | .env => t.env

/-- Advance the counter of one kind. -/
def bump (t : Ticks) : ChoiceKind → Ticks
  | .int => ⟨t.int + 1, t.env⟩
  | .env => ⟨t.int, t.env + 1⟩

/-! The simp normal form of counters is a literal `⟨int, env⟩`: `get` and `bump` at a known kind
unfold, so a sequence of choices from known counters simplifies to its final counters. -/

@[simp] theorem get_int (t : Ticks) : t.get .int = t.int := rfl
@[simp] theorem get_env (t : Ticks) : t.get .env = t.env := rfl
@[simp] theorem bump_int (t : Ticks) : t.bump .int = ⟨t.int + 1, t.env⟩ := rfl
@[simp] theorem bump_env (t : Ticks) : t.bump .env = ⟨t.int, t.env + 1⟩ := rfl

/-- Bumping a counter adds one to it and leaves the other kind's counter. -/
theorem get_bump (t : Ticks) (k k' : ChoiceKind) :
    (t.bump k).get k' = if k = k' then t.get k' + 1 else t.get k' := by
  cases k <;> cases k' <;> rfl

/-- Bumping a counter advances it by one. -/
theorem get_bump_self (t : Ticks) (k : ChoiceKind) : (t.bump k).get k = t.get k + 1 := by
  cases k <;> rfl

/-- Choices of different kinds commute on the counters. -/
theorem bump_comm (t : Ticks) (k k' : ChoiceKind) : (t.bump k).bump k' = (t.bump k').bump k := by
  cases k <;> cases k' <;> simp <;> omega

/-- The counters after choices of kinds `ks`, in order, from counters `t`. -/
def bumps (t : Ticks) : List ChoiceKind → Ticks
  | [] => t
  | k :: ks => (t.bump k).bumps ks

/-- Each choice advances its kind's counter by one. -/
theorem bumps_get (t : Ticks) (ks : List ChoiceKind) (k : ChoiceKind) :
    (t.bumps ks).get k = t.get k + ks.count k := by
  induction ks generalizing t with
  | nil => rfl
  | cons k' ks ih =>
    rw [bumps, ih, get_bump, List.count_cons]
    by_cases h : k' = k <;> simp [h] <;> omega

end Ticks

/-! ## Choices in order

A run reads each oracle at its counter and then advances it (`choose`), so its choices of one kind
read consecutive indices of that kind's oracle. `Orc.reads` is the answers of a sequence of choices
of given kinds; its run in the semantic monad is a sequence of `choose`
(`SemM.run_mapM_choose`, `FVM.Core.Effects.Replay`). -/

namespace Orc

/-- **The answers of a sequence of choices** of kinds `ks` from counters `t`: each reads its
kind's oracle at its kind's counter, then advances that counter (`choose`). -/
def reads (o : Orc) : Ticks → List ChoiceKind → List Nat
  | _, [] => []
  | t, k :: ks => o.get k (t.get k) :: o.reads (t.bump k) ks

/-- **Choices read in order**: the `i`-th choice, of kind `k`, reads oracle `k` at its counter
plus the number of earlier choices of kind `k`. -/
theorem reads_eq (o : Orc) (t : Ticks) (ks : List ChoiceKind) :
    o.reads t ks = ks.mapIdx fun i k => o.get k (t.get k + (ks.take i).count k) := by
  induction ks generalizing t with
  | nil => rfl
  | cons k' ks ih =>
    rw [reads, ih, List.mapIdx_cons]
    congr 1
    congr 1
    funext i k
    rw [List.take_succ_cons, List.count_cons, Ticks.get_bump]
    congr 1
    by_cases h : k' = k <;> simp [h] <;> omega

/-- Choices of one kind read consecutive indices of its oracle, from its counter. -/
theorem reads_replicate (o : Orc) (t : Ticks) (k : ChoiceKind) (n : Nat) :
    o.reads t (List.replicate n k) = (List.range' (t.get k) n).map (o.get k) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, reads, ih, List.range'_succ, List.map_cons, Ticks.get_bump_self]

/-- **A run at `ofList` reads the lists in order**: from zero counters, as many internal choices as
`int` has entries read `int`. -/
theorem reads_ofList_int (int env : List Nat) :
    (ofList int env).reads {} (List.replicate int.length .int) = int := by
  rw [reads_replicate]
  refine List.ext_getElem (by simp) fun i _ h => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- From zero counters, as many environment answers as `env` has entries read `env`. -/
theorem reads_ofList_env (int env : List Nat) :
    (ofList int env).reads {} (List.replicate env.length .env) = env := by
  rw [reads_replicate]
  refine List.ext_getElem (by simp) fun i _ h => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

end Orc

/-! ## Recording and replaying answers

A run from zero counters that reads the oracles only through `choose`, and changes the counters
only through it, reads each oracle at the indices less than its final counter and nowhere else.
`Orc.record` keeps the answers at the indices less than given counters, one list per kind, and
`Orc.replay` answers them back, and zero from the counters on: it agrees with the oracle at those
indices (`Orc.replay_get_lt`), which is what a proof that a run repeats at its replay needs. A
language's differential test can so run a program at some oracles, record what it read, and run it
again at the replay. -/

namespace Orc

/-- **The answers `o` gives at the indices less than counters `t`**, one list per kind, in index
order. -/
def record (o : Orc) (t : Ticks) : List Nat × List Nat :=
  ((List.range t.int).map o.int, (List.range t.env).map o.env)

/-- **The replay of `o` up to counters `t`**: `o`'s answers at the indices less than them
(`record`), and zero from them on. -/
def replay (o : Orc) (t : Ticks) : Orc := ofList (o.record t).1 (o.record t).2

/-- At the indices less than the counters, the replay answers as the oracle. -/
theorem replay_get_lt {o : Orc} {t : Ticks} {k : ChoiceKind} {n : Nat} (h : n < t.get k) :
    (o.replay t).get k n = o.get k n := by
  cases k
  · show ((List.range t.int).map o.int).getD n 0 = o.int n
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (n := t.int) h]; rfl
  · show ((List.range t.env).map o.env).getD n 0 = o.env n
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (n := t.env) h]; rfl

/-- Oracles that agree from counters `t` up to the counters after `ks` give the choices of kinds
`ks` the same answers. -/
theorem reads_congr {o o' : Orc} {t : Ticks} {ks : List ChoiceKind}
    (h : ∀ k n, t.get k ≤ n → n < (t.bumps ks).get k → o.get k n = o'.get k n) :
    o.reads t ks = o'.reads t ks := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih =>
    simp only [Ticks.bumps_get, List.count_cons] at h
    simp only [reads]
    congr 1
    · exact h k _ (Nat.le_refl _) (by simp <;> omega)
    · refine ih fun k' n h₁ h₂ => h k' n ?_ ?_
      · rw [Ticks.get_bump] at h₁; split at h₁ <;> omega
      · rw [Ticks.bumps_get, Ticks.get_bump] at h₂
        by_cases hk : k = k' <;> simp [hk] at h₂ ⊢ <;> omega

/-- **A sequence of choices is replayed** at the answers it read: at the replay of its oracles up to
its final counters, it reads the same answers. -/
theorem reads_replay (o : Orc) (t : Ticks) (ks : List ChoiceKind) :
    (o.replay (t.bumps ks)).reads t ks = o.reads t ks :=
  reads_congr fun _ _ _ h => replay_get_lt h

end Orc

/-- A state that holds the oracle counters, read and replaced through `ticks` and `setTicks` with
three laws; the rest of the state is the language's own, and generic code uses only these. -/
class HasTicks (σ : Type) where
  /-- The counters. -/
  ticks : σ → Ticks
  /-- Replace the counters. -/
  setTicks : σ → Ticks → σ
  /-- Reading after writing gives what was written. -/
  ticks_setTicks : ∀ s t, ticks (setTicks s t) = t
  /-- Writing what was read changes nothing. -/
  setTicks_ticks : ∀ s, setTicks s (ticks s) = s
  /-- The last write wins. -/
  setTicks_setTicks : ∀ s t t', setTicks (setTicks s t) t' = setTicks s t'

attribute [simp] HasTicks.ticks_setTicks HasTicks.setTicks_ticks HasTicks.setTicks_setTicks

namespace HasTicks

variable {σ : Type} [HasTicks σ]

/-- The next index of the oracle of kind `k`. -/
def tick (s : σ) (k : ChoiceKind) : Nat := (ticks s).get k

/-- Advance the counter of kind `k` by one: the named helper through which `choose` changes the
counters. -/
def bump (s : σ) (k : ChoiceKind) : σ := setTicks s ((ticks s).bump k)

@[simp] theorem ticks_bump (s : σ) (k : ChoiceKind) : ticks (bump s k) = (ticks s).bump k := by
  simp [bump]

@[simp] theorem tick_bump_self (s : σ) (k : ChoiceKind) : tick (bump s k) k = tick s k + 1 := by
  cases k <;> simp [tick]

theorem tick_bump_of_ne (s : σ) {k k' : ChoiceKind} (h : k ≠ k') :
    tick (bump s k) k' = tick s k' := by
  simp [tick, Ticks.get_bump, h]

/-- An internal choice leaves the environment counter as it was. -/
@[simp] theorem tick_bump_int_env (s : σ) : tick (bump s .int) .env = tick s .env :=
  tick_bump_of_ne s (by decide)

/-- An environment answer leaves the internal counter as it was. -/
@[simp] theorem tick_bump_env_int (s : σ) : tick (bump s .env) .int = tick s .int :=
  tick_bump_of_ne s (by decide)

/-- Choices of different kinds commute on the state (`Ticks.bump_comm`). -/
theorem bump_comm (s : σ) (k k' : ChoiceKind) : bump (bump s k) k' = bump (bump s k') k := by
  simp only [bump, ticks_setTicks, setTicks_setTicks, Ticks.bump_comm]

end HasTicks

/-- `Ticks` is its own counters: the smallest state with counters. -/
instance instHasTicksTicks : HasTicks Ticks where
  ticks t := t
  setTicks _ t := t
  ticks_setTicks _ _ := rfl
  setTicks_ticks _ := rfl
  setTicks_setTicks _ _ _ := rfl

@[simp] theorem Ticks.tick_eq (t : Ticks) (k : ChoiceKind) : HasTicks.tick t k = t.get k := rfl
@[simp] theorem Ticks.bump_eq (t : Ticks) (k : ChoiceKind) : HasTicks.bump t k = t.bump k := rfl

section Choose

open HasTicks

variable {ε σ : Type} {m : Type → Type} [Monad m] [HasTicks σ]

/-- **Choice by index**: read oracle `k` at its counter, then advance the counter. A semantics is
meant to read the oracles only this way and to change the counters only through it, so that it
reads each oracle in order, one index per choice. The types do not forbid others: `read` and
`withReader` can reach other indices, and so can a `set` or `modify` that rewrites the counters.
Defined as a function on the transformers, so that its run is `pure` of the answer and the advanced
state, by definition (`choose_run`). -/
def choose (k : ChoiceKind) : ReaderT Orc (ExceptT ε (StateT σ m)) Nat :=
  fun o => ExceptT.mk fun s => pure (.ok (o.get k (tick s k)), bump s k)

/-- An internal choice. -/
abbrev chooseInt : ReaderT Orc (ExceptT ε (StateT σ m)) Nat := choose .int

/-- An environment answer, such as an external call's result. -/
abbrev chooseEnv : ReaderT Orc (ExceptT ε (StateT σ m)) Nat := choose .env

/-- The run of `choose` at fixed oracles and state: one `pure` in the base. -/
theorem choose_run (k : ChoiceKind) (o : Orc) (s : σ) :
    ((choose k : ReaderT Orc (ExceptT ε (StateT σ m)) Nat) o).run s =
      pure (.ok (o.get k (tick s k)), bump s k) := rfl

/-- **An internal choice at `Orc.ofList` reads its list at the counter**: the entry at the
internal counter (zero past the list's end), and the counter advances, so that the next internal
choice reads the next entry. -/
theorem chooseInt_ofList (int env : List Nat) (s : σ) :
    ((chooseInt : ReaderT Orc (ExceptT ε (StateT σ m)) Nat) (Orc.ofList int env)).run s =
      pure (.ok (int.getD (tick s .int) 0), bump s .int) := rfl

/-- An environment answer at `Orc.ofList` reads its list at the environment counter. -/
theorem chooseEnv_ofList (int env : List Nat) (s : σ) :
    ((chooseEnv : ReaderT Orc (ExceptT ε (StateT σ m)) Nat) (Orc.ofList int env)).run s =
      pure (.ok (env.getD (tick s .env) 0), bump s .env) := rfl

variable {Pred EPred : Type} [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]

/-- Provisional: the `vcgen` specification of a choice: the result is the oracle's answer at the
counter, and the counter advances. -/
@[spec] theorem choose_spec (k : ChoiceKind) (post : Nat → Orc → σ → Pred)
    (epost : (ε → σ → Pred) × EPred) :
    Triple (choose k : ReaderT Orc (ExceptT ε (StateT σ m)) Nat)
      (fun o s => post (o.get k (tick s k)) o (bump s k)) post epost :=
  ⟨fun o s => WPMonad.pure_le_wp_pure (m := m)
    ((.ok (o.get k (tick s k)), bump s k) : Except ε Nat × σ)
    (fun p => pushExcept (fun a => post a o) epost.1 p.1 p.2) epost.2⟩

end Choose

end FVM
