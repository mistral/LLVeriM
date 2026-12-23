import FVM.Libraries.Concurrency.Pool.Basic

/-!
# A launched thread's barrier bookkeeping, the key of an arrival, and its end

A language's launch of a GPU kernel keeps, in each launched thread's control, beside its step, its
**bookkeeping** (`BarBook`): the barriers of its units, the iteration counts of the loops its
activations are in, and whether the barrier call it is about to run has been answered. With the
sites of the thread's frames, the counts name a barrier call's **dynamic instance**, the arrival key
of a strict barrier (`BKey`; docs: pool, "The barrier object"): for each frame of the thread,
innermost first, its site and the counts of the loops around it. The language builds that list from
its frames and these counts; `flatKey` makes it one key that reads back uniquely (`flatKey_inj`), so
two arrivals carry one key exactly when their instances are equal (docs: GPU kernel launches, "The
arrival key").

A launched thread's **end** leaves each of its barriers (`exitDrop`): one drop per barrier, of
the kind the language gives (`DropKind`: whether the end orders the thread's accesses before the
phase it completes), and quits each of its rendezvous (`exitQuit`), in the order the language
chooses. At a barrier without exit order a drop counts as the thread's arrival at the phase it
drops in and every later one (from the next one if it arrived in that phase without waiting), so
that the other members wait only for the threads that have not ended; at one with exit order it
is a fault while a thread has arrived in the phase, as is any arrival after it (docs: GPU kernel
launches, "The host's skeleton").

**Credits.** A barrier's dynamic instance as its site and the iteration counts of the loops around
it follows the barrier variables of P. Collingbourne, A. F. Donaldson, J. Ketema and S. Qadeer,
"Interleaving and Lock-Step Semantics for Analysis and Verification of GPU Kernels", ESOP 2013,
§3.2 (docs: credits, "GPU kernel launches").
-/

namespace FVM.GpuKit

open FVM.Concurrency

/-- **A launched thread's barrier bookkeeping**: the pool ids of its barriers, the iteration counts
of the loops its activations are in, and whether the barrier call it is about to run has been
answered. -/
structure BarBook where
  /-- The pool ids of the thread's barriers (`Bar`), which the launch creates before the threads:
  each barrier of each unit of the launch's geometry the thread belongs to, outermost level first
  (`Geometry.barsOf`); several when a unit has several barriers, none when the launch creates none
  (a kernel that calls no barrier). The thread's end leaves them in this order (`exitDrop`). -/
  bars : List Tid := []
  /-- The pool ids of the thread's rendezvous (`Rdv`), which the launch creates after its barriers:
  each rendezvous of each unit of the launch's geometry the thread belongs to, outermost level first
  (`Geometry.rdvsOf`), none when the launch declares none. The thread's end quits them in this
  order (`exitQuit`), before or after it leaves its barriers, as the language orders its end. -/
  rdvs : List Tid := []
  /-- **The iteration counts of the loops the thread's activations are in**: per entry the depth
  of the activation (its frame's place in the stack, from `1`), a loop header (a label of its
  function), and the number of iterations the activation has completed in its current run of that
  loop, the edges back to the header it has taken since it last entered the loop. A missing entry
  counts `0`. -/
  iters : List (Nat × Nat × Nat) := []
  /-- The barrier call the thread is about to run has been answered: its arrival's phase has
  completed, so the call's step runs it, once, as a no-op; cleared after that step. -/
  passed : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace BarBook


/-- **The iteration count of the loop of header `h` in the activation at depth `d`**: the edges
back to `h` it has taken since it last entered the loop, as `edge` and `enter` keep them; the count
of the first entry for `d` and `h`, `0` if none. -/
def iter (c : BarBook) (d h : Nat) : Nat :=
  ((c.iters.find? fun e => e.1 == d && e.2.1 == h).map (·.2.2)).getD 0

/-- **The activation at depth `d` takes an edge into block `h`**: a back edge (`back`, which the
language sets when `h` dominates the edge's source) completes an iteration of `h`'s loop, one more;
any other edge into `h` enters the loop afresh, back to `0` (and changes nothing when the counts
hold no entry for `d` and `h`, as when `h` heads no loop). -/
def edge (c : BarBook) (d h : Nat) (back : Bool) : BarBook :=
  let rest := c.iters.filter fun e => !(e.1 == d && e.2.1 == h)
  { c with iters := if back then (d, h, c.iter d h + 1) :: rest else rest }

/-- **A new activation takes depth `d`**: the counts of the activations at depth `d` or deeper,
which have ended, are forgotten, so the new one counts its own. -/
def enter (c : BarBook) (d : Nat) : BarBook := { c with iters := c.iters.filter (·.1 < d) }

/-- **The barrier call the thread is about to run is answered**: its arrival's phase has completed
(the launch's barrier step), so the call runs, once, as a no-op. -/
def pass (c : BarBook) : BarBook := { c with passed := true }

/-- The answered barrier call has run: the mark is cleared. -/
def unpass (c : BarBook) : BarBook := { c with passed := false }

/-- **A back edge counts one more iteration.** -/
theorem iter_back (c : BarBook) (d h : Nat) : (c.edge d h true).iter d h = c.iter d h + 1 := by
  simp [edge, iter]

/-- **An entry into a loop counts from `0`.** -/
theorem iter_entry (c : BarBook) (d h : Nat) : (c.edge d h false).iter d h = 0 := by
  simp only [edge, iter, Bool.false_eq_true, ↓reduceIte]
  rw [List.find?_eq_none.mpr]
  · rfl
  · intro e he
    have h2 := (List.mem_filter.mp he).2
    revert h2
    cases (e.1 == d && e.2.1 == h) <;> simp

/-- Filtering by `q` does not change the first match of `p` when `p` implies `q`. -/
private theorem find?_filter_of {α : Type} (p q : α → Bool) (h : ∀ a, p a = true → q a = true) :
    ∀ l : List α, (l.filter q).find? p = l.find? p
  | [] => rfl
  | a :: l => by
    rw [List.filter_cons, List.find?_cons]
    cases hp : p a
    · cases hq : q a
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact find?_filter_of p q h l
      · simp only [↓reduceIte, List.find?_cons, hp]; exact find?_filter_of p q h l
    · simp only [h a hp, ↓reduceIte, List.find?_cons, hp]

/-- **An edge into `h` leaves the other loops' counts alone.** -/
theorem iter_edge_ne (c : BarBook) {d h d' h' : Nat} (b : Bool) (hne : (d', h') ≠ (d, h)) :
    (c.edge d h b).iter d' h' = c.iter d' h' := by
  have hp : ∀ e : Nat × Nat × Nat, (e.1 == d' && e.2.1 == h') = true →
      (!(e.1 == d && e.2.1 == h)) = true := by
    intro e he
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    by_cases h1 : e.1 = d
    · exact .inr fun h2 => hne (by rw [← he.1, ← he.2, h1, h2])
    · exact .inl h1
  have hf := find?_filter_of _ _ hp
  have hd : ((d, h, c.iter d h + 1).1 == d' && (d, h, c.iter d h + 1).2.1 == h') = false := by
    cases hq : ((d, h, c.iter d h + 1).1 == d' && (d, h, c.iter d h + 1).2.1 == h')
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at hq
      exact absurd (by rw [hq.1, hq.2]) hne
  cases b
  · simp only [edge, iter, Bool.false_eq_true, ↓reduceIte, hf]
  · simp only [edge, iter, ↓reduceIte, List.find?_cons, hd, hf]

/-- **A new activation at depth `d` counts its loops from `0`.** -/
theorem iter_enter (c : BarBook) (d h : Nat) : (c.enter d).iter d h = 0 := by
  simp only [iter, enter]
  rw [List.find?_eq_none.mpr]
  · rfl
  · intro e he
    simp only [List.mem_filter, decide_eq_true_eq] at he
    simp [Nat.ne_of_lt he.2]

end BarBook

/-- **A launched thread's end at its barriers**: a drop of kind `kd` from each of its barriers in
turn (`BarBook.bars`), then on at `finish`, the control whose step ends the thread. With no
barrier, on at `finish` at once; with one, its drop resumes at `finish`; with more, the first one's
drop resumes at `dropping` of the bookkeeping without it, whose step is the rest of the end,
`exitDrop` again. The kind is the language's, by what its thread's end orders (`DropKind`):
`.sync` orders the thread's accesses before the drop before the leaves of the phase the drop
completes, `.unsync` orders nothing, so a race verdict over the end's accesses is the kind's. What
a drop does depends on its barrier's exit order, which the language chose (`hostCreate`,
`Level.exitOrd`): without it, the drop counts as the thread's arrival at every phase from the one
it drops in (from the next one if it arrived in that phase without waiting), and the members
waiting at that phase are released when the others have arrived; with it, the drop is a fault
(`BarFail.exit`) if a thread has arrived in the phase, and every arrival after it is one. -/
def exitDrop {σ μ C R : Type} (bk : BarBook) (kd : DropKind) (dropping : BarBook → C) (finish : C) :
    Next σ μ C R :=
  match bk.bars with
  | [] => .cont finish
  | [b] => .block (.bar (.drop b kd finish))
  | b :: bs => .block (.bar (.drop b kd (dropping { bk with bars := bs })))

/-- **A launched thread's end at its rendezvous**: a quit of kind `kd` from each of its rendezvous
in turn (`BarBook.rdvs`), then on at `next`, the control of the rest of the end. With no
rendezvous, on at `next` at once; with one, its quit resumes at `next`; with more, the first one's
quit resumes at `quitting` of the bookkeeping without it, whose step is the rest of the quits,
`exitQuit` again. The order of a thread's quits and drops is the language's: `next` may be the
control whose step leaves the thread's barriers (`exitDrop`), or `exitDrop`'s `finish` the control
whose step quits its rendezvous. At a rendezvous without exit order (`Level.rdvExitOrd`), the
quit counts the thread as arrived at every meeting it is a member of, and completes those it was
the last missing member of, so that the others do not wait for a thread that has ended; with exit
order, which a rendezvous keeps per meeting, a quit while an arrival pends at a meeting that lists
the thread is a fault, as is every later arrival whose member list names it (`Rdv.quit`,
`Rdv.meet`). -/
def exitQuit {σ μ C R : Type} (bk : BarBook) (kd : DropKind) (quitting : BarBook → C)
    (next : C) : Next σ μ C R :=
  match bk.rdvs with
  | [] => .cont next
  | [r] => .block (.bar (.rdv (.quit r kd next)))
  | r :: rs => .block (.bar (.rdv (.quit r kd (quitting { bk with rdvs := rs }))))

/-- Lists of naturals as one, each preceded by its length, so that it reads back uniquely
(`flatKey_inj`). -/
def flatKey (l : List (List Nat)) : BKey := l.flatMap fun x => x.length :: x

/-- `flatKey` reads back uniquely. -/
theorem flatKey_inj : ∀ {a b : List (List Nat)}, flatKey a = flatKey b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [flatKey] at h
  | _ :: _, [], h => by simp [flatKey] at h
  | x :: a, y :: b, h => by
    simp only [flatKey, List.flatMap_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨hl, h⟩ := h
    obtain ⟨hxy, hab⟩ := List.append_inj h hl
    rw [hxy, flatKey_inj (a := a) (b := b) hab]

end FVM.GpuKit
