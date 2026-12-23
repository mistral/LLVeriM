import FVM.Tests.Memory.WeakModels.Support

/-!
# Litmus outcomes for the generated litmus suites

Support for the files that `scripts/litmus/c11_to_lean.py` generates from C11 litmus tests.

A C11 litmus test has registers, branches and data dependencies; the decision procedure of
`FVM.Tests.Concurrency.Model.Check` takes threads whose labels fix the values read. The
translator runs each thread on every choice of values for its reads (from the values the program
can write, its initial values and the constants of the final condition), keeps the combinations
that satisfy the final condition, and emits each one as a `Way`: the threads, and the coherence
pairs that make the condition's final memory values coherence-last. The outcome is reachable when
some way is allowed (`outcome_true`), unreachable when every way is forbidden (`outcome_false`).
The ways cover the executions whose reads return values of the translator's domain: every
execution of a porf-acyclic model, but not one that reads a value out of thin air, which the
coherence-only model allows (`scripts/litmus/c11_to_lean.py`,
`FVM.Validations.Memory.WeakModels.LitmusSuite` "What a verdict covers"). A test with no way is
`some false` under every model without consulting it, so the generated modules pin it by
`List.isEmpty` instead.

**The search.** The checker's `judge` evaluates each node of an axiom's expression once per
choice, with its closure check (`evS`). A subexpression that occurs several times, such as RC11's
happens-before, is evaluated at each occurrence by the interpreter, which runs `#guard`; the
kernel also shares identical terms. `verdictF` is `verdict` with a search that stops at the first
decisive judgement (`verdictF_eq`).

The initial state is the convention of `FVM.Tests.Concurrency.Model.Support` (docs: graphs and
models, "The initial state"): thread `0` writes each location's initial value with a release
write, then spawns the test's threads `1` to `k`.
-/

open FVM.Concurrency.Check (verdict Allowed allowed_of_verdict not_allowed_of_verdict)
open FVM.Concurrency.Check.Litmus (choose readsOf rfOpts rfChoices wpairs coChoices judge judgeAll verdictOf)

namespace FVM.Validations.Memory.WeakModels.LitmusSuite

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels

/-! ## A short-circuiting search -/

section Fast
variable {Md X V O : Type} [DecidableEq X] [DecidableEq V]

/-! The search. `verdict` lists every judgement before reading them (`judgeAll`); compiled code is
strict, so the interpreter would judge every choice even after an allowed one, and build the
`2 ^ n` coherence choices as a list. `verdictF` searches the same choices in the same order and
stops at the first decisive judgement (`searchChoose`, `searchChoose_eq`). -/

section Search
variable {α β : Type}

/-- a judgement, then the next one if the first is `some false` -/
def thenV : Option Bool → Option Bool → Option Bool
  | some false, k => k
  | r, _ => r

theorem thenV_assoc (r s t : Option Bool) : thenV (thenV r s) t = thenV r (thenV s t) := by
  rcases r with _ | _ | _ <;> rfl

theorem thenV_false (r : Option Bool) : thenV r (some false) = r := by
  rcases r with _ | _ | _ <;> rfl

/-- the first decisive judgement of `f` along `l` (`verdictOf (l.map f)`, `verdictL_eq`) -/
def verdictL (f : α → Option Bool) : List α → Option Bool
  | [] => some false
  | a :: l =>
    match f a with
    | some true => some true
    | some false => verdictL f l
    | none => none

theorem verdictL_cons (f : α → Option Bool) (a : α) (l : List α) :
    verdictL f (a :: l) = thenV (f a) (verdictL f l) := by
  simp only [verdictL]; rcases f a with _ | _ | _ <;> rfl

theorem verdictL_eq (f : α → Option Bool) : ∀ l, verdictL f l = verdictOf (l.map f)
  | [] => rfl
  | a :: l => by
    rw [verdictL_cons, List.map_cons, verdictL_eq f l]
    rcases f a with _ | _ | _ <;> rfl

theorem verdictL_append (f : α → Option Bool) (ys : List α) :
    ∀ xs, verdictL f (xs ++ ys) = thenV (verdictL f xs) (verdictL f ys)
  | [] => rfl
  | a :: xs => by
    rw [List.cons_append, verdictL_cons, verdictL_cons, verdictL_append f ys xs, thenV_assoc]

theorem verdictL_flatMap (f : β → Option Bool) (g : α → List β) :
    ∀ l, verdictL f (l.flatMap g) = verdictL (fun a => verdictL f (g a)) l
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, verdictL_append, verdictL_flatMap f g l, verdictL_cons]

theorem verdictL_map (f : β → Option Bool) (g : α → β) :
    ∀ l, verdictL f (l.map g) = verdictL (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by rw [List.map_cons, verdictL_cons, verdictL_cons, verdictL_map f g l]

/-- the first decisive judgement of `f` along `choose l opts`, without building the list -/
def searchChoose (opts : α → List β) : List α → (List β → Option Bool) → Option Bool
  | [], f => f []
  | a :: l, f => verdictL (fun b => searchChoose opts l fun bs => f (b :: bs)) (opts a)

theorem searchChoose_eq (opts : α → List β) :
    ∀ (l : List α) (f : List β → Option Bool), searchChoose opts l f = verdictL f (choose l opts)
  | [], f => by rw [searchChoose, choose, verdictL_cons, verdictL, thenV_false]
  | a :: l, f => by
    rw [searchChoose, choose, verdictL_flatMap]
    congr 1; funext b
    rw [searchChoose_eq opts l, verdictL_map]

end Search

/-- `verdict`, with the search -/
def verdictF (thr : List (List (Lab Md X V O))) (src : Sourceless) (c : Cat Md X V O)
    (coReq : List (Eid × Eid)) : Option Bool :=
  searchChoose (rfOpts thr src) (readsOf thr) fun o =>
    searchChoose (fun p => [p, (p.2, p.1)]) (wpairs thr) fun coL =>
      judge thr src c coReq (o.filterMap id) coL

theorem verdictF_eq (thr : List (List (Lab Md X V O))) (src : Sourceless) (c : Cat Md X V O)
    (coReq : List (Eid × Eid)) : verdictF thr src c coReq = verdict thr src c coReq := by
  have h := verdictL_eq (id : Option Bool → Option Bool) (judgeAll thr src c coReq)
  rw [List.map_id] at h
  rw [verdict, ← h, judgeAll, verdictL_flatMap, rfChoices, verdictL_map, verdictF,
    searchChoose_eq]
  congr 1; funext o
  rw [verdictL_map, coChoices, searchChoose_eq]
  rfl

end Fast

/-! ## Outcomes -/

/-- One way of reaching a litmus outcome: the threads (thread `0` initialises), whose labels fix
the values read, and the coherence pairs the outcome's final memory values require. -/
structure Way where
  thr : Thr
  co : List (Eid × Eid)

/-- The verdict on an outcome reached by any of `ws`: `some true` at the first allowed way,
`some false` when every way is forbidden (so when there is none), `none` when the checker is
inexact on a way first. -/
def outcome (c : Cat Mo Nat Nat Empty) : List Way → Option Bool
  | [] => some false
  | w :: ws =>
    match verdictF w.thr .forbidden c w.co with
    | some true => some true
    | some false => outcome c ws
    | none => none

/-- **A reachable outcome**: some way is allowed. -/
theorem outcome_true {c : Cat Mo Nat Nat Empty} :
    ∀ {ws : List Way}, outcome c ws = some true → ∃ w ∈ ws, Allowed .forbidden c w.thr w.co
  | [], h => by cases h
  | w :: ws, h => by
    unfold outcome at h
    split at h
    · next hv =>
      rw [verdictF_eq] at hv
      exact ⟨w, List.mem_cons_self, allowed_of_verdict hv⟩
    · obtain ⟨w', hw', ha⟩ := outcome_true h
      exact ⟨w', List.mem_cons_of_mem _ hw', ha⟩
    · cases h

/-- **An unreachable outcome**: every way is forbidden. -/
theorem outcome_false {c : Cat Mo Nat Nat Empty} :
    ∀ {ws : List Way}, outcome c ws = some false → ∀ w ∈ ws, ¬ Allowed .forbidden c w.thr w.co
  | [], _ => by simp
  | w :: ws, h => by
    unfold outcome at h
    split at h
    · cases h
    · next hv =>
      rw [verdictF_eq] at hv
      intro w' hw'
      rcases List.mem_cons.mp hw' with rfl | hw'
      · exact not_allowed_of_verdict hv
      · exact outcome_false h w' hw'
    · cases h

/-- the initial writes: location `x + i` gets `vs[i]`, with release writes -/
def initWrites : Nat → List Nat → List L
  | _, [] => []
  | x, v :: vs => .wr .rel x v :: initWrites (x + 1) vs

/-- the initialising thread: writes `vs[x]` to every location `x`, then spawns threads `1` to
`k` -/
def initT (vs : List Nat) (k : Nat) : List L :=
  initWrites 0 vs ++ (List.range k).map (.spawn ·.succ)

#guard initT [0, 0] 2 = init 2

/-! ## Instances: kernel-checked outcomes

Message passing (`x := 1; y := 1 ‖ y = 1; x = 0`) with the initial writes first in coherence, as
the translator emits it: relaxed it is reachable under RC11, with a release write and an acquire
read it is not. -/

/-- `MP`, relaxed: one way -/
def mpRlxWays : List Way :=
  [⟨[initT [0, 0] 2, [.wr .rlx 0 1, .wr .rlx 1 1], [.rd .rlx 1 1, .rd .rlx 0 0]],
    [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]⟩]

/-- `MP+rel+acq`: one way -/
def mpRAWays : List Way :=
  [⟨[initT [0, 0] 2, [.wr .rlx 0 1, .wr .rel 1 1], [.rd .acq 1 1, .rd .rlx 0 0]],
    [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]⟩]

example : ∃ w ∈ mpRlxWays, Allowed .forbidden rc11 w.thr w.co := outcome_true (by decide +kernel)
example : ∀ w ∈ mpRAWays, ¬ Allowed .forbidden rc11 w.thr w.co :=
  outcome_false (by decide +kernel)
example : verdictF mpRAWays[0].thr .forbidden coh mpRAWays[0].co = some false := by decide +kernel

end FVM.Validations.Memory.WeakModels.LitmusSuite
