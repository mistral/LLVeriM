import FVM.Tests.Core.Memory.Prog
import FVM.Core.Memory.VCGen

/-!
# Tests for `FVM.Core.Memory.ProgTotal` and `FVM.Core.Memory.Pres`

The total rules of the local triple and the lift of plain triples, by hand and through `lvcgen`,
on the toy language of `FVM.Tests.Core.Memory.ProgUnknown` (the toy memory behind the lens `memL`),
with the programs of `FVM.Tests.Core.Memory.Prog`:

* **a counted loop that writes owned memory, proved total** (`DivPost.total`): the countdown
  stores its counter into the cell `l` and goes round with one less; the counter is the measure
  (`loop_total`, `LTriple.iter_total`); the same through `lvcgen` with its invariant and measure
  (`loop_total_lvcgen`), and followed by a store, the invariant's exit part its precondition
  (`loop_then_store`); a second cell the loop leaves alone, carried beside the invariant
  (`loop_frame`, `loop_frame_then_store`, `vc_iter_total_fr`); a two-block control-flow graph,
  total, by the rule (`cfg2_total`, `LTriple.runBM_total`), through `lvcgen`
  (`cfg2_total_lvcgen`), from its blocks proved apart with the postcondition `blockPost`
  (`cfg2_block`, `cfg2_total_of`, `LTriple.runBM_total_of`), from its returning block alone
  (`cfg2_one`, `LTriple.runBM_one`), and with a cell beside the cut map (`cfg2_frame_then_store`,
  `vc_runBM_total_fr`);
* **invariants keyed by loop**: a loop after a two-sided branch, met once per branch, positional
  (`branch_then_loop`) and keyed (`branch_then_loop_keyed`); a loop in each branch then a third
  one, keyed, with the control that a missing entry stops `lvcgen` (`loops_in_branches`);
* **a recursive function, proved total**: the countdown as a recursive function, the contract
  assumed at the call of smaller measure (`countdownRec_total`, `LTriple.rec_total`); the same
  through `lvcgen`, the assumed contract given to it as a specification
  (`countdownRec_total_lvcgen`);
* **termination from a total local triple**: a frame semantics whose activation is the countdown,
  its big step the countdown's loop, terminates at every oracle from the loop's total local triple
  (`LTriple.terminates`);
* **helpers that leave the memory alone, and their plain triples**: `three`, `nine`, `tick3`, each
  registered for the walker as keeping the memory (`Fixes memL.get`); `MemPres` by `mem_pres`
  through the monad's structure (`mem_pres_closure`); their transformer-style specifications,
  tagged `@[lspec_pres]`, by the route `lvcgen` takes for each: a deterministic step generic in the
  error assertion, as the `wp` of `pure` (`three_then_store`, `vc_det_wp`); one stated at a fixed
  error assertion and divergence predicate, which only the lift takes, the state and the history
  unchanged (`nine_then_store`, `vc_pres_bind`, `solveSp`); the lift at the end of a program
  (`tick3_lift`) and before more program, the history grown (`tick3_then_store`); the lift by hand
  (`LTriple.ofPresWP`, `tick3_ofPresWP`); a write-back of the state read (`MemPres.get_set`);
* **a guarded deterministic step** (`gated`, its specification asking a fact `Small s` of the
  state): the guard entailed from the precondition, before more program (`gated_then_store`,
  `LTriple.ofWPGuard_bind`, `vc_guard_det`) and at the end, the precondition's facts on the state
  kept (`gated_end`, `LTriple.ofWPGuard`), and the control that a precondition without the guard
  leaves its entailment; with a specification given to `lvcgen` and stated for the step that does
  not apply, its failure reported instead of the guard left (`fails_with`), before more program
  and at the end; one stated for the step at another argument (`gatedAt`) not reported, the guard
  left, and of two stated for the step the first reported; with a second plain triple after the
  guarded one (`gated2`), the guarded route backtracked and the next plain triple taken
  (`gated2_then_store`);
* **the step's tag on what each route of a plain triple leaves** (`Config.stepTag`): a hypothesis
  of a `wp`-style, a deterministic and a lifted specification, and a guard, each tagged by the
  step, the tags met twice numbered (`routes_tagged`, `uniqueTags`);
* **a specification given to `lvcgen` with a leading implicit**, at two arguments
  (`gstore_twice`);
* **a step that changes the state, then a request guarded by the memory at the new state**
  (`tickUp_then_guarded_store`, `vc_pres_bind_sp`), and the control that a guard on the counters
  the step changes is not kept;
* **a `wp`-style specification** (`Triple x (wp y Q E) Q E`): a step that leaves the memory alone,
  with an exit, followed by a store (`checkPos_then_store`) and alone (`checkPos_end`);
* **a program that ends by raising** (`store_then_throw`, `vc_throw`), with the control that a
  wrong error assertion is left unproved.

`three`, `nine`, `gated`, `checkPos`, `tickUp` and `gstore` are irreducible, so the walk cannot
unfold them. A test of a route of plain triples checks that its proof uses that route's rule and
none of the other routes' (`checkRoute`), and each route has a negative control (its specification
removed, `attribute [-lspec_pres] … in`, or a wrong assertion).
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Memory.ProgTotal

open FVM FVM.SemM FVM.Memory FVM.Tests.Core.Memory.Toy FVM.Tests.Core.Memory.Bridge
  FVM.Tests.Core.Memory.ProgUnknown FVM.Tests.Core.Memory.Prog MemModel MProp

abbrev QA := SEAssn Nat (Nat × Nat) Nat Nat LErr TS Unit

open Lean Meta in
/-- **The route a proof took**: fails unless the proof of `thm` uses every rule of `uses` and none
of `avoids` (the constants of its proof term). -/
def checkRoute (thm : Name) (uses avoids : List Name) : MetaM Unit := do
  let some info := (← getEnv).find? thm | throwError "{thm}: unknown"
  let some v := info.value? (allowOpaque := true) | throwError "{thm}: no proof term"
  let cs := v.getUsedConstantsAsSet
  for c in uses do
    unless cs.contains c do throwError "{thm}: its proof does not use {c}"
  for c in avoids do
    if cs.contains c then throwError "{thm}: its proof uses {c}"

/-! ## A counted loop, total -/

/-- One round of the countdown: the cell `l` owned at some value before and after, and the
counter decreases on the back edge. -/
theorem countdown_total (l : Nat × Nat) (k : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple memL (countdown l k) (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun r => match r with
        | .inl k' => fun _ _ _ res => k' < k ∧ ∃ v, cellPt l Perm.full v res
        | .inr _ => fun _ _ _ res => ∃ v, cellPt l Perm.full v res) QE D := by
  unfold countdown
  split
  · exact LTriple.ret fun _ _ _ _ h => h
  · rename_i hk
    exact LTriple.bind (store_any l k QE D) fun _ =>
      LTriple.ret fun _ _ _ _ h => And.intro (by omega) ⟨k, h⟩

/-- **A counted loop that writes owned memory, total** (`LTriple.iter_total`, the counter as the
measure): no divergence (`DivPost.total`). -/
theorem loop_total (l : Nat × Nat) (k : Nat) (QE : QA) :
    LTriple memL (iter (countdown l) k) (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) QE DivPost.total :=
  LTriple.iter_total (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) (fun k => k)
    (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r)
    (fun k => (countdown_total l k QE _).post fun r _ _ _ _ h => by cases r <;> exact h) k

/-- A store into a cell owned in full, at any value, with an assertion `F` beside it. -/
@[lspec] theorem store_fr (l : Nat × Nat) (w : Nat) (F : MProp Nat (Nat × Nat) Nat Nat)
    (QE : QA) (D : DivPost Unit) :
    LTriple memL (memOp memL LErr.mem (.store l w) : SemM LErr TS Unit Unit)
      (fun _ _ _ r => ∃ x, (cellPt l Perm.full x ∗ F) r)
      (fun _ _ _ _ r => (cellPt l Perm.full w ∗ F) r) QE D := by
  refine LTriple.exists fun x => ?_
  have h := (LTriple.memOp (L := memL) (ι := LErr.mem) (E := Unit) (D := D)
    (QE := fun _ _ _ _ => False) (store_localG l x w) (fun _ _ _ => True) (fun _ _ _ _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (fun _ h => h.elim)).frame F
  refine h.conseq ?_ ?_ (fun _ _ _ _ h => ?_)
  · intro _ _ _ r h
    rw [sep_comm] at h
    exact sep_mono (fun _ hc => ⟨trivial, hc⟩) r h
  · intro _ _ _ _ r h
    have := sep_mono (fun _ (hc : True ∧ _) => hc.2) r h
    rwa [sep_comm] at this
  · obtain ⟨_, _, _, _, h⟩ := h; exact h.elim

/-- **The counted loop through `lvcgen`** (`vc_iter_total`): the invariant on loop states and
exits, and the counter as the measure; the step is walked, its store through `store_fr`, and the
decrease `k - 1 < k` is closed with the branch's condition. -/
theorem loop_total_lvcgen (l : Nat × Nat) (k : Nat) (QE : QA) :
    LTriple memL (iter (countdown l) k) (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) QE DivPost.total := by
  lvcgen invariants [fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r, fun k => k]

/-- **The loop followed by a store**: the loop's exit part of the invariant is the rest's
precondition. -/
theorem loop_then_store (l : Nat × Nat) (k : Nat) (QE : QA) :
    LTriple memL (iter (countdown l) k >>= fun _ => memOp memL LErr.mem (.store l 7))
      (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => cellPt l Perm.full 7 r) QE DivPost.total := by
  lvcgen invariants [fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r, fun k => k]

/-- **A loop with an assertion beside it** (`vc_iter_total_fr`): the precondition owns a second
cell `b` that the loop leaves alone and the invariant does not name; it passes the loop beside the
invariant, fixed at the entry, and the store after the loop writes it. -/
theorem loop_frame_then_store (a b : Nat × Nat) (k : Nat) (QE : QA) :
    LTriple memL (iter (countdown a) k >>= fun _ => memOp memL LErr.mem (.store b 7))
      (fun _ _ _ r => (cellPt a Perm.full 0 ∗ cellPt b Perm.full 5) r)
      (fun _ _ _ _ r => ∃ v, (cellPt a Perm.full v ∗ cellPt b Perm.full 7) r) QE DivPost.total := by
  lvcgen invariants [fun _ _ _ _ r => ∃ v, cellPt a Perm.full v r, fun k => k]

/-- The cell beside the loop at the end of the program: it is in the loop's postcondition. -/
theorem loop_frame (a b : Nat × Nat) (k : Nat) (QE : QA) :
    LTriple memL (iter (countdown a) k)
      (fun _ _ _ r => (cellPt a Perm.full 0 ∗ cellPt b Perm.full 5) r)
      (fun _ _ _ _ r => ∃ v, (cellPt a Perm.full v ∗ cellPt b Perm.full 5) r) QE DivPost.total := by
  lvcgen invariants [fun _ _ _ _ r => ∃ v, cellPt a Perm.full v r, fun k => k]

/-! ## Invariants keyed by loop -/

/-- **A loop after a two-sided branch**, positional: the walk meets the loop once per branch (the
rest of the program is copied into both), and the loop takes the same pair both times. -/
theorem branch_then_loop (l : Nat × Nat) (c : Prop) [Decidable c] (k : Nat) (QE : QA) :
    LTriple memL ((if c then memOp memL LErr.mem (.store l 0)
        else memOp memL LErr.mem (.store l 1)) >>= fun _ => iter (countdown l) k)
      (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) QE DivPost.total := by
  lvcgen invariants [fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r, fun k => k]

/-- The same, keyed by the loop's step. -/
theorem branch_then_loop_keyed (l : Nat × Nat) (c : Prop) [Decidable c] (k : Nat) (QE : QA) :
    LTriple memL ((if c then memOp memL LErr.mem (.store l 0)
        else memOp memL LErr.mem (.store l 1)) >>= fun _ => iter (countdown l) k)
      (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) QE DivPost.total := by
  lvcgen invariants [countdown l => (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r, fun k => k)]

/-- **A loop in each branch, then a third loop**, keyed: each loop takes its own entry, whatever
the order the walk meets them, and the cells the loop leaves alone pass it beside the invariant.
Without the
entry of the else-branch's loop, `lvcgen` stops at that loop. -/
theorem loops_in_branches (a b d : Nat × Nat) (c : Prop) [Decidable c] (k : Nat) (QE : QA) :
    LTriple memL ((if c then iter (countdown a) k else iter (countdown b) k)
        >>= fun _ => iter (countdown d) k)
      (fun _ _ _ r => (cellPt a Perm.full 0 ∗ cellPt b Perm.full 0 ∗ cellPt d Perm.full 0) r)
      (fun _ _ _ _ r => ∃ x y z,
        (cellPt a Perm.full x ∗ cellPt b Perm.full y ∗ cellPt d Perm.full z) r)
      QE DivPost.total := by
  fail_if_success
    lvcgen invariants [
      countdown a => (fun _ _ _ _ r => ∃ v, cellPt a Perm.full v r, fun k => k),
      countdown d => (fun _ _ _ _ r => ∃ v, cellPt d Perm.full v r, fun k => k)]
  lvcgen invariants [
    countdown d => (fun _ _ _ _ r => ∃ v, cellPt d Perm.full v r, fun k => k),
    countdown b => (fun _ _ _ _ r => ∃ v, cellPt b Perm.full v r, fun k => k),
    countdown a => (fun _ _ _ _ r => ∃ v, cellPt a Perm.full v r, fun k => k)]

/-- **A control-flow graph, total** (`LTriple.runBM_total`): the two-block graph `cfg2`, the
measure `1` at the storing block and `0` at the returning one, so that its one jump decreases it. -/
theorem cfg2_total (l : Nat × Nat) (QE : QA) (j : Bool × Unit) :
    LTriple memL (runBM (cfg2 l) j) (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) QE DivPost.total :=
  LTriple.runBM_total (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r)
    (fun j => if j.1 then 0 else 1) (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r)
    (fun ⟨b, ()⟩ => by
      cases b
      · show LTriple memL (memOp memL LErr.mem (.store l 1) >>= fun _ =>
          Pure.pure (Except.error (true, ()) : Except (Bool × Unit) Unit)) _ _ _ _
        exact LTriple.bind_ret (f := fun _ => (.error (true, ()) : Except (Bool × Unit) Unit))
          (store_any l 1 QE _) fun _ _ _ _ _ h => And.intro (by decide) ⟨1, h⟩
      · show LTriple memL (Pure.pure (Except.ok () : Except (Bool × Unit) Unit)) _ _ _ _
        exact LTriple.ret fun _ _ _ _ h => h) j

/-- **The control-flow graph through `lvcgen`** (`vc_runBM_total`): the cut map on jumps and
returns, the measure on jumps; each block's run is walked, the store through `store_fr`. -/
theorem cfg2_total_lvcgen (l : Nat × Nat) (QE : QA) (j : Bool × Unit) :
    LTriple memL (runBM (cfg2 l) j) (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) QE DivPost.total := by
  lvcgen invariants [fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r, fun j => if j.1 then 0 else 1]

/-- **A block stated on its own**, its postcondition `blockPost` (seen through by `lvcgen`). -/
theorem cfg2_block (l : Nat × Nat) (QE : QA) (j : Bool × Unit) :
    LTriple memL (cfg2 l j).run (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (blockPost (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) (fun j => if j.1 then 0 else 1)
        (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) j) QE DivPost.total := by
  obtain ⟨b, ⟨⟩⟩ := j
  cases b <;> lvcgen

/-- **The control-flow graph from its blocks proved apart** (`LTriple.runBM_total_of`): no bridge
between the blocks' postcondition and the rule's. -/
theorem cfg2_total_of (l : Nat × Nat) (QE : QA) (j : Bool × Unit) :
    LTriple memL (runBM (cfg2 l) j) (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) QE DivPost.total :=
  LTriple.runBM_total_of _ _ _ (cfg2_block l QE) j

/-- **A graph from an entry block that never jumps** (`LTriple.runBM_one`): `cfg2` entered at its
returning block, from that block alone, with no cut map and no measure. -/
theorem cfg2_one (l : Nat × Nat) (QE : QA) :
    LTriple memL (runBM (cfg2 l) (true, ())) (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) QE DivPost.total :=
  LTriple.runBM_one (by lvcgen)

/-- **The control-flow graph with an assertion beside it** (`vc_runBM_total_fr`): a second cell,
untouched by the graph, passes it beside the cut map and is stored into after. -/
theorem cfg2_frame_then_store (a b : Nat × Nat) (QE : QA) (j : Bool × Unit) :
    LTriple memL (runBM (cfg2 a) j >>= fun _ => memOp memL LErr.mem (.store b 7))
      (fun _ _ _ r => (cellPt a Perm.full 0 ∗ cellPt b Perm.full 5) r)
      (fun _ _ _ _ r => ∃ v, (cellPt a Perm.full v ∗ cellPt b Perm.full 7) r) QE DivPost.total := by
  lvcgen invariants [fun _ _ _ _ r => ∃ v, cellPt a Perm.full v r, fun j => if j.1 then 0 else 1]

/-! ## A recursive function, total -/

/-- **A recursive function, total** (`LTriple.rec_total`): the countdown as a recursive
function, with the counter as the measure; the call at `n - 1` uses the contract assumed for
smaller measures. -/
theorem countdownRec_total (l : Nat × Nat) (QE : QA) :
    ∀ n, LTriple memL (countdownRec l n) (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) QE DivPost.total :=
  LTriple.rec_total (F := fun g n => if n = 0 then pure ()
      else memOp memL LErr.mem (.store l n) >>= fun _ => g (n - 1))
    (fun n => countdownRec.eq_1 l n) (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r)
    (fun _ _ _ _ _ r => ∃ v, cellPt l Perm.full v r) (fun n => n) fun n ih => by
      split
      · exact LTriple.ret fun _ _ _ _ h => h
      · rename_i hn
        exact LTriple.bind (store_any l n QE _) fun _ =>
          (ih (n - 1)).pre fun _ _ _ _ h => And.intro (by show n - 1 < n; omega) ⟨n, h⟩

/-- **The recursive function through `lvcgen`**: the assumed contract is a specification given to
`lvcgen` (`specs [ih]`), used at the call; the decrease is closed with the branch's condition. -/
theorem countdownRec_total_lvcgen (l : Nat × Nat) (QE : QA) :
    ∀ n, LTriple memL (countdownRec l n) (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) QE DivPost.total :=
  LTriple.rec_total (F := fun g n => if n = 0 then pure ()
      else memOp memL LErr.mem (.store l n) >>= fun _ => g (n - 1))
    (fun n => countdownRec.eq_1 l n) (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r)
    (fun _ _ _ _ _ r => ∃ v, cellPt l Perm.full v r) (fun n => n) fun n ih => by
      lvcgen specs [ih]

/-! ## Helpers that leave the memory alone, lifted -/

/-- A helper that answers `3` and touches nothing. Irreducible, so that the walk cannot unfold it:
only its specification's lift proves a program that runs it. -/
@[irreducible] def three : SemM LErr TS Unit Nat := pure 3

/-- A helper that emits an event and answers `3`: it leaves the memory alone, not the history. -/
def tick3 : SemM LErr TS Unit Nat := do
  SemM.emit ()
  pure 3

/-- The helpers keep the memory, registered for the walker (the leaves a language registers for
its definitions that leave the memory alone). -/
@[semwalk] theorem fixes_three : Fixes memL.get three := by
  unfold three; exact Fixes.pure' 3

@[semwalk] theorem fixes_tick3 : Fixes memL.get tick3 := by
  unfold tick3; semwalk

/-- **`MemPres` through the monad's structure**: a bind, a conditional and the helpers, by the
walk. -/
theorem mem_pres_closure :
    MemPres memL (tick3 >>= fun v => if v = 3 then SemM.emit () else three >>= fun _ => pure () :
      SemM LErr TS Unit Unit) := by
  mem_pres

/-- The closure rules by hand. -/
example : MemPres memL (three >>= fun v => (SemM.emit () >>= fun _ => pure v) :
    SemM LErr TS Unit Nat) :=
  MemPres.bind (MemPres.of_fixes fixes_three) fun _ =>
    MemPres.bind (MemPres.emit ()) fun _ => MemPres.pure _

/-- The plain triples of the helpers, in transformer style, tagged for the lift. -/
@[lspec_pres] theorem three_spec (Q : Nat → Assn TS Unit) (EP : EPost LErr TS Unit) :
    Triple three (Q 3) Q EP := by
  unfold three; exact Triple.pure 3 PartialOrder.rel_refl

@[lspec_pres] theorem tick3_spec (Q : Nat → Assn TS Unit) (EP : EPost LErr TS Unit) :
    Triple tick3 (fun o s h => Q 3 o s (h ++ [()])) Q EP :=
  Triple.bind _ _ _ (emit_spec () (fun _ => Q 3) EP) fun _ => Triple.pure 3 PartialOrder.rel_refl

/-- **The lift at the end of a program**: the owned cell passes the helper, whose answer is `3`. -/
theorem tick3_lift (l : Nat × Nat) (x : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple memL tick3 (fun _ _ _ r => cellPt l Perm.full x r)
      (fun v _ _ _ r => v = 3 ∧ cellPt l Perm.full x r) QE D := by
  lvcgen

/-- **A deterministic step that keeps the state, before more program**: `three_spec` holds at
every postcondition and error assertion, so `lvcgen` replaces `three` by `pure 3` (`vc_det_wp`,
`LTriple.ofWP_bind`), with no `MemPres`; the rest stores the answer. -/
theorem three_then_store (l : Nat × Nat) (x : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple memL (three >>= fun v => memOp memL LErr.mem (.store l v))
      (fun _ _ _ r => cellPt l Perm.full x r) (fun _ _ _ _ r => cellPt l Perm.full 3 r) QE D := by
  lvcgen

#eval checkRoute ``three_then_store [``vc_det_wp, ``LTriple.ofWP_bind]
  [``vc_pres_bind, ``vc_pres_bind_sp, ``vc_guard_det]

/-- A helper that answers `9` and touches nothing. Irreducible: the walk cannot unfold it. -/
@[irreducible] def nine : SemM LErr TS Unit Nat := pure 9

@[semwalk] theorem fixes_nine : Fixes memL.get nine := by
  unfold nine; exact Fixes.pure' 9

/-- Its plain triple, stated at one error assertion and divergence predicate (no
error, no divergence), not at every one: the `wp` and deterministic routes, which open a
specification at any error assertion, cannot use it. -/
@[lspec_pres] theorem nine_spec_total (Q : Nat → Assn TS Unit) :
    Triple nine (Q 9) Q (fun _ _ _ => False, DivPost.total) := by
  unfold nine; exact Triple.pure 9 PartialOrder.rel_refl

/-- **The lift before more program, a step that keeps the state and the history**
(`vc_pres_bind`, the first case of `solveSp`): at the specification's error assertion and
divergence predicate, the rest runs from `v = 9` and the owned cell, and stores the answer. -/
theorem nine_then_store (l : Nat × Nat) (x : Nat) :
    LTriple memL (nine >>= fun v => memOp memL LErr.mem (.store l v))
      (fun _ _ _ r => cellPt l Perm.full x r) (fun _ _ _ _ r => cellPt l Perm.full 9 r)
      (fun _ _ _ _ => False) DivPost.total := by
  lvcgen

#eval checkRoute ``nine_then_store [``vc_pres_bind]
  [``vc_det_wp, ``vc_pres_bind_sp, ``vc_guard_det, ``LTriple.ofWP_bind]

/-- **The lift before more program, a step that grows the history**: the rest runs from the
strongest postcondition (the history before the event, existentially). -/
theorem tick3_then_store (l : Nat × Nat) (x : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple memL (tick3 >>= fun v => memOp memL LErr.mem (.store l v))
      (fun _ _ _ r => cellPt l Perm.full x r) (fun _ _ _ _ r => cellPt l Perm.full 3 r) QE D := by
  lvcgen

/-- A setter of the counters, irreducible: nothing sees through it that it keeps the memory. -/
@[irreducible] def tickT (s : TS) : TS := { s with ticks := s.ticks.bump .int }

/-- A step that sets the counters: it changes the state, not the memory. -/
@[irreducible] def tickUp : SemM LErr TS Unit Unit := modify tickT

@[semwalk] theorem fixes_tickUp : Fixes memL.get tickUp := by
  unfold tickUp; exact Fixes.modify' fun s => by unfold tickT; rfl

/-- **Writing back the state read, the counters changed** (`MemPres.get_set`): the walk leaves it
(`MemPres.set` would need every state to share the written one's memory), the rule proves it. -/
example : MemPres memL (get >>= fun s => set (tickT s) : SemM LErr TS Unit PUnit) := by
  fail_if_success (mem_pres; done)
  exact MemPres.get_set fun s => by unfold tickT; rfl

/-- Its plain triple, transformer style: the postcondition at the new state. -/
@[lspec_pres] theorem tickUp_spec (Q : Unit → Assn TS Unit) (EP : EPost LErr TS Unit) :
    Triple tickUp (fun o s h => Q () o (tickT s) h) Q EP := by
  obtain ⟨EU, D⟩ := EP
  refine ⟨fun o s h hq => ?_⟩
  unfold tickUp
  rw [wp_eq, FVM.SemM.run_modify]
  simpa using hq

/-- A store behind a name the walk cannot unfold: only a specification given to `lvcgen` runs
it. -/
@[irreducible] def gstore (l : Nat × Nat) (w : Nat) : SemM LErr TS Unit Unit :=
  memOp memL LErr.mem (.store l w)

/-- **A specification given to `lvcgen` with a leading implicit, used at two arguments**:
`specs [hs]` is
elaborated once, its implicit `w` abstracted and opened afresh at each use, so the second store
does not meet the first one's `w`. -/
theorem gstore_twice (l : Nat × Nat) (x : Nat) (QE : QA) (D : DivPost Unit)
    (hs : ∀ {w : Nat} (F : MProp Nat (Nat × Nat) Nat Nat),
      LTriple memL (gstore l w) (fun _ _ _ r => ∃ v, (cellPt l Perm.full v ∗ F) r)
        (fun _ _ _ _ r => (cellPt l Perm.full w ∗ F) r) QE D) :
    LTriple memL (gstore l 1 >>= fun _ => gstore l 2)
      (fun _ _ _ r => cellPt l Perm.full x r) (fun _ _ _ _ r => cellPt l Perm.full 2 r) QE D := by
  lvcgen specs [hs]

/-- **The lift before more program, a step that changes the state** (`vc_pres_bind_sp`): the store
after it, through its `@[lspec]` specification only, needs a fact `G` of the memory at the new
state, which the precondition gives at the old one; the lift keeps
`memL.get (tickT s₀) = memL.get s₀`. -/
theorem tickUp_then_guarded_store (l : Nat × Nat) (x : Nat) (G : TM → Prop) (QE : QA)
    (D : DivPost Unit)
    (hs : ∀ (w : Nat) (F : MProp Nat (Nat × Nat) Nat Nat),
      LTriple memL (gstore l w)
        (fun _ s _ r => G (memL.get s) ∧ ∃ v, (cellPt l Perm.full v ∗ F) r)
        (fun _ _ _ _ r => (cellPt l Perm.full w ∗ F) r) QE D) :
    LTriple memL (tickUp >>= fun _ => gstore l 5)
      (fun _ s _ r => G (memL.get s) ∧ cellPt l Perm.full x r)
      (fun _ _ _ _ r => cellPt l Perm.full 5 r) QE D := by
  lvcgen specs [hs]

/-- Its negative control: a guard on the counters, which the step does change, is not kept. -/
example : True := by
  fail_if_success
    have : ∀ (l : Nat × Nat) (x : Nat) (G : Ticks → Prop) (QE : QA) (D : DivPost Unit)
        (hs : ∀ (w : Nat) (F : MProp Nat (Nat × Nat) Nat Nat),
          LTriple memL (gstore l w)
            (fun _ s _ r => G s.ticks ∧ ∃ v, (cellPt l Perm.full v ∗ F) r)
            (fun _ _ _ _ r => (cellPt l Perm.full w ∗ F) r) QE D),
        LTriple memL (tickUp >>= fun _ => gstore l 5)
          (fun _ s _ r => G s.ticks ∧ cellPt l Perm.full x r)
          (fun _ _ _ _ r => cellPt l Perm.full 5 r) QE D := by
      intro l x G QE D hs; lvcgen specs [hs]; done
  trivial

/-! ## A guarded deterministic step -/

/-- A fact on the state outside the memory: the counter is small. -/
def Small (s : TS) : Prop := s.ticks.int ≤ 9

/-- A step whose specification asks `Small s` of the state it starts from and answers `7` there
(a step that fails elsewhere has the same specification). Irreducible, so that only its
specification takes the walk through it. -/
@[irreducible] def gated : SemM LErr TS Unit Nat := pure 7

/-- Its plain triple, guarded: `Small s`, then the postcondition at `7`, at every
postcondition and error assertion. -/
@[lspec_pres] theorem gated_spec (Q : Nat → Assn TS Unit) (EP : EPost LErr TS Unit) :
    Triple gated ((fun _ s _ => Small s) ⊓ Q 7) Q EP := by
  have h : Triple gated (Q 7) Q EP := by
    unfold gated; exact Triple.pure 7 PartialOrder.rel_refl
  exact vc_triple_pre h fun o s hi hw => by rw [FVM.meet_apply_3] at hw; exact hw.2

/-- **A guarded step before more program** (`LTriple.ofWPGuard_bind`, `vc_guard_det`): the guard
is entailed from the precondition, `gated` replaced by `pure 7`, and the rest stores the answer. -/
theorem gated_then_store (l : Nat × Nat) (x : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple memL (gated >>= fun v => memOp memL LErr.mem (.store l v))
      (fun _ s _ r => Small s ∧ cellPt l Perm.full x r)
      (fun _ _ _ _ r => cellPt l Perm.full 7 r) QE D := by
  lvcgen

#eval checkRoute ``gated_then_store [``vc_guard_det, ``LTriple.ofWPGuard_bind]
  [``vc_det_wp, ``vc_pres_bind, ``vc_pres_bind_sp]

/-- **A guarded step at the end of the program** (`LTriple.ofWPGuard`): the precondition's facts
on the state stay, so the postcondition still has `Small s`. -/
theorem gated_end (l : Nat × Nat) (x : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple memL gated (fun _ s _ r => Small s ∧ cellPt l Perm.full x r)
      (fun v _ s _ r => v = 7 ∧ Small s ∧ cellPt l Perm.full x r) QE D := by
  lvcgen

#eval checkRoute ``gated_end [``vc_guard_det, ``LTriple.ofWPGuard] [``vc_det_wp, ``vc_pres]

/-- The control: without the guard in the precondition, the guard's entailment is left. -/
example : True := by
  fail_if_success
    have : ∀ (l : Nat × Nat) (x : Nat) (QE : QA) (D : DivPost Unit),
        LTriple memL (gated >>= fun v => memOp memL LErr.mem (.store l v))
          (fun _ _ _ r => cellPt l Perm.full x r) (fun _ _ _ _ r => cellPt l Perm.full 7 r)
          QE D := by
      intro l x QE D; lvcgen; done
  trivial

open Lean Elab Tactic in
/-- `fails_with s => t`: the tactic `t` raises an error whose message contains `s`; the goal is
left as it was. -/
elab "fails_with " s:str " => " t:tactic : tactic => do
  let st ← saveState
  let msg? ← try evalTactic t; pure none catch e => pure (some (← e.toMessageData.toString))
  st.restore
  match msg? with
  | none => throwError "fails_with: the tactic ended without an error"
  | some m =>
    unless (m.splitOn s.getString).length > 1 do throwError "fails_with: the error was: {m}"

set_option linter.unusedVariables false in
/-- **A specification given to `lvcgen` for the guarded step that does not apply is reported**:
`hcell` asks a cell the precondition does not own, so it fails; the guarded route's guard `Small s`
is not in the precondition either, so the walk stops with `hcell`'s failure (`tryPres`) instead of
leaving `Small s`, which would point away from it (without `hcell`, the walk leaves `Small s`: the
control above). The triple itself holds (`gated` unfolded). `hcell` is used only by the walk that
fails. -/
example (l l' : Nat × Nat) (x : Nat) (QE : QA) (D : DivPost Unit)
    (hcell : ∀ Q : Nat → SAssn Nat (Nat × Nat) Nat Nat TS Unit,
      LTriple memL gated (fun _ _ _ r => cellPt l' Perm.full 0 r) Q QE D) :
    LTriple memL (gated >>= fun v => memOp memL LErr.mem (.store l v))
      (fun _ _ _ r => cellPt l Perm.full x r) (fun _ _ _ _ r => cellPt l Perm.full 7 r) QE D := by
  fails_with "The specification given to lvcgen hcell" => lvcgen specs [hcell]
  unfold gated
  lvcgen

set_option linter.unusedVariables false in
/-- The same at the end of the program (`gated` alone): `hcell`'s failure is reported. -/
example (l l' : Nat × Nat) (x : Nat) (QE : QA) (D : DivPost Unit)
    (hcell : ∀ Q : Nat → SAssn Nat (Nat × Nat) Nat Nat TS Unit,
      LTriple memL gated (fun _ _ _ r => cellPt l' Perm.full 0 r) Q QE D) :
    LTriple memL gated (fun _ _ _ r => cellPt l Perm.full x r)
      (fun v _ _ _ r => v = 7 ∧ cellPt l Perm.full x r) QE D := by
  fails_with "The specification given to lvcgen hcell" => lvcgen specs [hcell]
  unfold gated
  lvcgen

/-- `Small`, irreducible: the walk cannot turn it into `Small`, the author can (`small_of`). -/
@[irreducible] def Small' (s : TS) : Prop := Small s

theorem small_of (s : TS) (h : Small' s) : Small s := by unfold Small' at h; exact h

/-- A guarded step at a cell: `gated` with an argument, its specification asking `Small s`.
Irreducible. -/
@[irreducible] def gatedAt (_l : Nat × Nat) : SemM LErr TS Unit Nat := pure 7

@[lspec_pres] theorem gatedAt_spec (l : Nat × Nat) (Q : Nat → Assn TS Unit)
    (EP : EPost LErr TS Unit) : Triple (gatedAt l) ((fun _ s _ => Small s) ⊓ Q 7) Q EP := by
  have h : Triple (gatedAt l) (Q 7) Q EP := by
    unfold gatedAt; exact Triple.pure 7 PartialOrder.rel_refl
  exact vc_triple_pre h fun o s hi hw => by rw [FVM.meet_apply_3] at hw; exact hw.2

set_option linter.unusedVariables false in
/-- **A failed specification given to `lvcgen` is reported only when it is stated for the step**:
`hother`, stated for the step at another cell (its program does not match the step's), fails and is
not reported: the guard `Small s` is left, as without it, and the author proves it from `Small' s`.
Of `hfirst` and `hsecond`, stated for the step and failing on their preconditions, the first is
reported. -/
example (l l' : Nat × Nat) (x : Nat) (QE : QA) (D : DivPost Unit)
    (hother : ∀ Q : Nat → SAssn Nat (Nat × Nat) Nat Nat TS Unit,
      LTriple memL (gatedAt l') (fun _ _ _ r => cellPt l' Perm.full 0 r) Q QE D)
    (hfirst : ∀ Q : Nat → SAssn Nat (Nat × Nat) Nat Nat TS Unit,
      LTriple memL (gatedAt l) (fun _ _ _ r => cellPt l' Perm.full 0 r) Q QE D)
    (hsecond : ∀ Q : Nat → SAssn Nat (Nat × Nat) Nat Nat TS Unit,
      LTriple memL (gatedAt l) (fun _ _ _ r => cellPt l' Perm.full 1 r) Q QE D) :
    LTriple memL (gatedAt l >>= fun v => memOp memL LErr.mem (.store l v))
      (fun _ s _ r => Small' s ∧ cellPt l Perm.full x r)
      (fun _ _ _ _ r => cellPt l Perm.full 7 r) QE D := by
  fails_with "The specification given to lvcgen hfirst" => lvcgen specs [hother, hfirst, hsecond]
  lvcgen specs [hother]
  exact small_of _ ‹_›

/-- A guarded step with a second specification, unguarded, after the guarded one in the table.
Irreducible. -/
@[irreducible] def gated2 : SemM LErr TS Unit Nat := pure 7

@[lspec_pres] theorem gated2_spec (Q : Nat → Assn TS Unit) (EP : EPost LErr TS Unit) :
    Triple gated2 ((fun _ s _ => Small s) ⊓ Q 7) Q EP := by
  have h : Triple gated2 (Q 7) Q EP := by
    unfold gated2; exact Triple.pure 7 PartialOrder.rel_refl
  exact vc_triple_pre h fun o s hi hw => by rw [FVM.meet_apply_3] at hw; exact hw.2

@[lspec_pres] theorem gated2_wp (Q : Nat → Assn TS Unit) (EP : EPost LErr TS Unit) :
    Triple gated2 (wp (pure 7 : SemM LErr TS Unit Nat) Q EP) Q EP := by
  unfold gated2; exact ⟨PartialOrder.rel_refl⟩

/-- The control: with no failed specification given to `lvcgen`, the first plain triple's guarded
route is taken and its guard left. -/
example : True := by
  fail_if_success
    have : ∀ (l : Nat × Nat) (x : Nat) (QE : QA) (D : DivPost Unit),
        LTriple memL (gated2 >>= fun v => memOp memL LErr.mem (.store l v))
          (fun _ _ _ r => cellPt l Perm.full x r) (fun _ _ _ _ r => cellPt l Perm.full 7 r)
          QE D := by
      intro l x QE D; lvcgen; done
  trivial

set_option linter.unusedVariables false in
/-- **A guarded route backtracked, the next specification taken**: with `hcell` (stated for the
step) failed, `gated2_spec`'s guarded route, whose guard the precondition does not give, is
backtracked, and the walk takes `gated2_wp`, the next specification, which needs no guard: nothing
reported, nothing left. -/
theorem gated2_then_store (l l' : Nat × Nat) (x : Nat) (QE : QA) (D : DivPost Unit)
    (hcell : ∀ Q : Nat → SAssn Nat (Nat × Nat) Nat Nat TS Unit,
      LTriple memL gated2 (fun _ _ _ r => cellPt l' Perm.full 0 r) Q QE D) :
    LTriple memL (gated2 >>= fun v => memOp memL LErr.mem (.store l v))
      (fun _ _ _ r => cellPt l Perm.full x r) (fun _ _ _ _ r => cellPt l Perm.full 7 r) QE D := by
  lvcgen specs [hcell]

#eval checkRoute ``gated2_then_store [``LTriple.ofWP_bind] [``vc_guard_det]

/-! ### The step's tag on what a plain triple leaves -/

/-- A fact the walk cannot prove (irreducible). -/
@[irreducible] def Ok (_n : Nat) : Prop := True

theorem ok (n : Nat) : Ok n := by unfold Ok; trivial

/-- Steps that leave the memory alone, answering `1`, whose specifications have a hypothesis `Ok 1`
the walk leaves: as the `wp` of `pure 1` (`okWp`), deterministic (`okDet`), and at one error
assertion and divergence predicate, which only the lift takes (`okLift`). Irreducible. -/
@[irreducible] def okWp : SemM LErr TS Unit Nat := pure 1
@[irreducible] def okDet : SemM LErr TS Unit Nat := pure 1
@[irreducible] def okLift : SemM LErr TS Unit Nat := pure 1

@[semwalk] theorem fixes_okLift : Fixes memL.get okLift := by
  unfold okLift; exact Fixes.pure' 1

@[lspec_pres] theorem okWp_spec (_h : Ok 1) (Q : Nat → Assn TS Unit) (EP : EPost LErr TS Unit) :
    Triple okWp (wp (pure 1 : SemM LErr TS Unit Nat) Q EP) Q EP := by
  unfold okWp; exact ⟨PartialOrder.rel_refl⟩

@[lspec_pres] theorem okDet_spec (_h : Ok 1) (Q : Nat → Assn TS Unit) (EP : EPost LErr TS Unit) :
    Triple okDet (Q 1) Q EP := by
  unfold okDet; exact Triple.pure 1 PartialOrder.rel_refl

@[lspec_pres] theorem okLift_spec (_h : Ok 1) (Q : Nat → Assn TS Unit) :
    Triple okLift (Q 1) Q (fun _ _ _ => False, DivPost.total) := by
  unfold okLift; exact Triple.pure 1 PartialOrder.rel_refl

open Lean Elab Tactic in
/-- `lvcgen` with a step tag (`Config.stepTag`): the goals a step's specification leaves are tagged
`at_step`, each goal's own tag after it, and the tags met twice numbered (`uniqueTags`). -/
elab "lvcgen_pres_tagged" : tactic => withMainContext do
  let cfg ← FVM.Memory.VCGen.Config.make (← labelled `lvcgen_unfold) #[] #[] #[] []
  let cfg := { cfg with stepTag := fun _ => pure (some `at_step) }
  let (_, g) ← (← getMainGoal).intros
  let left ← FVM.Memory.VCGen.extract cfg g
  FVM.Memory.VCGen.uniqueTags left
  setGoals left

open Lean Elab Tactic in
/-- `goals_tagged_under t n`: `n` goals, each tag under `t`, no two the same. -/
elab "goals_tagged_under " t:ident n:num : tactic => do
  let ts ← (← getGoals).mapM fun g => return (← g.getTag).eraseMacroScopes
  unless ts.length == n.getNat do throwError "goals_tagged_under: {ts.length} goals: {ts}"
  unless ts.all (t.getId.isPrefixOf ·) do
    throwError "goals_tagged_under: a tag not under {t.getId}: {ts}"
  unless ts.eraseDups.length == ts.length do throwError "goals_tagged_under: a tag twice: {ts}"

/-- **The step's tag on what each route leaves** (`tagStep` in `tryPres`): the hypothesis `Ok 1`
of `okWp_spec` (the `wp` route), of `okDet_spec` (the deterministic route, at two steps), of
`okLift_spec` (the lift), and the guard `Small s` of `gated_spec` (the guarded route), each tagged
`at_step`; the two deterministic steps' tags, the same, numbered (`uniqueTags`). -/
theorem routes_tagged (l : Nat × Nat) (x : Nat) :
    LTriple memL (okWp >>= fun _ => okDet >>= fun _ => okDet >>= fun _ => gated >>= fun _ =>
        okLift >>= fun v => memOp memL LErr.mem (.store l v))
      (fun _ s _ r => Small' s ∧ cellPt l Perm.full x r)
      (fun _ _ _ _ r => cellPt l Perm.full 1 r) (fun _ _ _ _ => False) DivPost.total := by
  lvcgen_pres_tagged
  goals_tagged_under at_step 5
  all_goals first | exact ok 1 | exact small_of _ ‹_›

/-- A helper with a check: an exit at `0`, the argument otherwise. Irreducible, so that only its
`wp`-style specification takes the walk through it. -/
@[irreducible] def checkPos (n : Nat) : SemM LErr TS Unit Nat :=
  if n = 0 then throw (LErr.exit 1) else pure n

/-- Its plain triple as the program it runs: the `wp` of a program made of `if`, `throw` and `pure`,
at any postcondition. -/
@[lspec_pres] theorem checkPos_spec (n : Nat) (Q : Nat → Assn TS Unit) (EP : EPost LErr TS Unit) :
    Triple (checkPos n)
      (wp (if n = 0 then throw (LErr.exit 1) else pure n : SemM LErr TS Unit Nat) Q EP) Q EP := by
  unfold checkPos; exact ⟨PartialOrder.rel_refl⟩

/-- **A `wp`-style specification of a step that leaves the memory alone, then a request**: `lvcgen`
replaces `checkPos n` by the program its specification names, takes the `if` apart, entails the exit
into the error assertion, and stores the answer through `store_fr`. -/
theorem checkPos_then_store (l : Nat × Nat) (x n : Nat) (D : DivPost Unit) :
    LTriple memL (checkPos n >>= fun v => memOp memL LErr.mem (.store l v))
      (fun _ _ _ r => cellPt l Perm.full x r) (fun _ _ _ _ r => cellPt l Perm.full n r)
      (fun e _ _ r => e = LErr.exit 1 ∧ cellPt l Perm.full x r) D := by
  lvcgen

/-- **The `wp`-style specification at the end of the program** (`LTriple.ofWP`): the exit ends
the program (`vc_throw`) and the answer is the postcondition's. -/
theorem checkPos_end (l : Nat × Nat) (x n : Nat) (D : DivPost Unit) :
    LTriple memL (checkPos n) (fun _ _ _ r => cellPt l Perm.full x r)
      (fun v _ _ _ r => v = n ∧ cellPt l Perm.full x r)
      (fun e _ _ r => e = LErr.exit 1 ∧ cellPt l Perm.full x r) D := by
  lvcgen

/-- **A program that ends by raising** (`vc_throw`): the owned cell, as the store left it, is in
the error assertion. -/
theorem store_then_throw (l : Nat × Nat) (x : Nat) (D : DivPost Unit) :
    LTriple memL (memOp memL LErr.mem (.store l 4) >>= fun _ =>
        (throw (LErr.exit 2) : SemM LErr TS Unit Nat))
      (fun _ _ _ r => cellPt l Perm.full x r) (fun _ _ _ _ _ => False)
      (fun e _ _ r => e = LErr.exit 2 ∧ cellPt l Perm.full 4 r) D := by
  lvcgen

/-! ### Negative controls: each route is what closes its goal -/

-- Without `checkPos_spec`, the walk stops at the irreducible `checkPos`: the `wp` route
-- (`LTriple.ofWP_bind`) is what proves `checkPos_then_store`.
attribute [-lspec_pres] checkPos_spec in
example (l : Nat × Nat) (x n : Nat) (D : DivPost Unit) :
    LTriple memL (checkPos n >>= fun v => memOp memL LErr.mem (.store l v))
      (fun _ _ _ r => cellPt l Perm.full x r) (fun _ _ _ _ r => cellPt l Perm.full n r)
      (fun e _ _ r => e = LErr.exit 1 ∧ cellPt l Perm.full x r) D := by
  fail_if_success (lvcgen; done)
  exact checkPos_then_store l x n D

-- The same at the end of the program (`LTriple.ofWP`).
attribute [-lspec_pres] checkPos_spec in
example (l : Nat × Nat) (x n : Nat) (D : DivPost Unit) :
    LTriple memL (checkPos n) (fun _ _ _ r => cellPt l Perm.full x r)
      (fun v _ _ _ r => v = n ∧ cellPt l Perm.full x r)
      (fun e _ _ r => e = LErr.exit 1 ∧ cellPt l Perm.full x r) D := by
  fail_if_success (lvcgen; done)
  exact checkPos_end l x n D

-- Without `three_spec`, the walk stops at the irreducible `three`: a specification is what proves
-- `three_then_store` (which route, `checkRoute` above).
attribute [-lspec_pres] three_spec in
example (l : Nat × Nat) (x : Nat) (QE : QA) (D : DivPost Unit) :
    LTriple memL (three >>= fun v => memOp memL LErr.mem (.store l v))
      (fun _ _ _ r => cellPt l Perm.full x r) (fun _ _ _ _ r => cellPt l Perm.full 3 r) QE D := by
  fail_if_success (lvcgen; done)
  exact three_then_store l x QE D

-- Without `nine_spec_total`, the walk stops at the irreducible `nine`.
attribute [-lspec_pres] nine_spec_total in
example (l : Nat × Nat) (x : Nat) :
    LTriple memL (nine >>= fun v => memOp memL LErr.mem (.store l v))
      (fun _ _ _ r => cellPt l Perm.full x r) (fun _ _ _ _ r => cellPt l Perm.full 9 r)
      (fun _ _ _ _ => False) DivPost.total := by
  fail_if_success (lvcgen; done)
  exact nine_then_store l x

/-- A wrong exit code in the error assertion: `vc_throw`'s entailment is left unproved. -/
example : True := by
  fail_if_success
    have : ∀ (l : Nat × Nat) (x : Nat) (D : DivPost Unit),
        LTriple memL (memOp memL LErr.mem (.store l 4) >>= fun _ =>
          (throw (LErr.exit 2) : SemM LErr TS Unit Nat))
        (fun _ _ _ r => cellPt l Perm.full x r) (fun _ _ _ _ _ => False)
        (fun e _ _ r => e = LErr.exit 3 ∧ cellPt l Perm.full 4 r) D := by
      intro l x D; lvcgen; done
  trivial

/-- **The lift by hand** (`LTriple.ofPresWP`): the transformer-style specification at the local
postcondition. -/
theorem tick3_ofPresWP (Q : Nat → SAssn Nat (Nat × Nat) Nat Nat TS Unit) (QE : QA)
    (D : DivPost Unit) :
    LTriple memL tick3 (fun o s h r => Q 3 o s (h ++ [()]) r) Q QE D :=
  LTriple.ofPresWP (MemPres.of_fixes fixes_tick3) tick3_spec Q QE D

/-! ## Termination from a total local triple -/

/-- A round of the countdown read as a frame step: go round, or return. -/
def toFrame : Nat ⊕ Unit → Nat ⊕ (Unit ⊕ (Unit × Nat))
  | .inl k => .inl k
  | .inr u => .inr (.inl u)

/-- A frame semantics whose activation is the countdown from `3`: its frame is the counter, and each
frame step one round, which stores the counter into the cell `l`. -/
def cdF (l : Nat × Nat) : FrameSem (SemM LErr TS Unit) Unit Nat Unit where
  init _ := pure 3
  fstep k := toFrame <$> countdown l k
  resume _ u := pure (.inr u)

/-- The big step of the call is the countdown's loop. -/
theorem cdF_eq (l : Nat × Nat) : callBig (cdF l) () = iter (countdown l) 3 := by
  rw [callBig_unfold]
  show (pure 3 >>= iter (bigStep (cdF l) (callBig (cdF l)))) = _
  rw [pure_bind]
  congr 1
  funext k
  show (toFrame <$> countdown l k) >>= bigK (cdF l) (callBig (cdF l)) = _
  rw [map_eq_pure_bind, bind_assoc]
  conv => rhs; rw [← bind_pure (countdown l k)]
  congr 1
  funext r
  cases r <;> simp [toFrame, bigK]

theorem cdF_noDiv (l : Nat × Nat) : (cdF l).PrimsNoDivAll where
  init _ _ _ := ⟨_, _, rfl⟩
  fstep k o s := by
    show ∃ t y, (toFrame <$> countdown l k).run o s = .ret t y
    unfold countdown
    split
    · exact ⟨_, _, rfl⟩
    · rw [SemM.run_map, SemM.run_bind, run_memOp]
      split <;> exact ⟨_, _, rfl⟩
  resume _ _ _ _ := ⟨_, _, rfl⟩

/-- **Termination from the loop's total local triple** (`LTriple.terminates`): from a state whose
memory owns the cell, every run of the call ends, with no outcome, at every oracle. -/
example (l : Nat × Nat) (s₀ : TS)
    (h₀ : Wf (memL.get s₀) ∧ own (fun r => ∃ v, cellPt l Perm.full v r) (memL.get s₀)) :
    Terminates (cdF l) (fun _ => True) (.call () [], s₀) :=
  LTriple.terminates (QE := fun _ _ _ _ => False) (cdF_noDiv l) (cdF_eq l ▸ loop_total l 3 _)
    (fun _ => h₀) fun _ _ _ ⟨_, _, _, _, hf⟩ => hf.elim

end FVM.Tests.Core.Memory.ProgTotal
