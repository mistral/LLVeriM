import FVM.Tests.Core.Memory.ProgTotal
import FVM.Core.Logic.Measure
import FVM.Core.Memory.ProgTerm
import FVM.Core.Memory.Body

/-!
# Tests for `FVM.Core.Memory.ProgTotal` and `FVM.Core.Memory.VCGen`: ghost measures

The termination examples on local triples, each proved total by `lvcgen` with a **ghost measure**
and concluded as `Terminates` (`LTriple.terminates`), on the toy language of
`FVM.Tests.Core.Memory.ProgUnknown` (the toy memory behind the lens `memL`, the oracle counters
beside it). Each keeps its counters in memory cells, as a language that keeps its variables in
memory does, so that no measure on the loop state or on jumps bounds the rounds: the ghost index of
the cut map reads the cells.

* **a counting loop whose counter is in memory** (`count_total`): `i` from `0` up to `10` in the
  cell `l`, a graph whose jump carries nothing; the cut map indexed by the cell's content in the
  order of a counter that goes up to `10` (`ghost (I, hwf)`, `vc_runBM_total_ghost_wf_fr`); its
  termination also under the error assertion for termination (`count_terminatesTerm`, `termQE`,
  `LTriple.terminatesTerm`); the same in `Nat`'s order, its index the distance to `10` fixed by
  an equation of the invariant (`ghost I`, `count_total_eq`); the distance written inside the
  cell's atom instead, whose index at a back edge a fact of the context fixes, and the two goals
  the walk leaves there;
* **a loop bounded by a choice** (`choose_total`): `x = choose` stored in `l`, then the cell counts
  down; the cut map indexed by the cell's content in `Nat` (`ghost I`, `vc_runBM_total_ghost_fr`),
  the entry choosing the ghost from the chosen value; the same as a loop (`iter`,
  `vc_iter_total_ghost_fr`), and both in the order of a well-founded relation, keyed and positional
  (`ghost (I, hwf)`); the control: the plain form, whose only measure on a jump that carries
  nothing is a constant, leaves the decrease `0 < 0` as its only goal; a ghost entry where a
  positional measure was due, an error;
* **the two-phase loop** (`lex_total`): `x` and `y` in two cells, `y` reset by the oracle; the cut
  map indexed by the pair in `Measure.lexNat` (`ghost (I, Measure.lexNat_wf)`);
* **a recursion on a choice whose ghost changes at the call** (`recM_total`): a frame semantics
  with calls, `main` storing a chosen value in `l` then calling `f`, and `f` counting the cell down
  by calling itself; `f`'s contract indexed by the cell's content at the call, its result that
  content (`LTriple.rec_total_ghost_wf` at `Measure.lexNat`, `main` above every call of `f`), each
  call site's ghost found by `lvcgen specs [ih]` from the cell after the store; the same by a
  language's own walk, whose configuration only `Config.make` builds (`recM_total_lang`);
* **a recursion whose contract is indexed by its measure** (`cdRec_total`): `LTriple.rec_total_ghostMeasure`
  by hand, then `lvcgen specs [ih]`;
* **the rules by hand**: a graph from a precondition that gives its cut map at some index
  (`LTriple.runBM_total_entry_ghost_wf`), and the `Nat` recursion rule as an instance
  (`checkRoute`).

The loops' frame semantics is one generic construction (`loopF`): the call sets up the loop state,
and each frame step is one round, so that its big step is the loop (`loopF_eq`).
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Memory.ProgTotalGhost

open FVM FVM.SemM FVM.Memory FVM.Tests.Core.Memory.Toy FVM.Tests.Core.Memory.Bridge
  FVM.Tests.Core.Memory.ProgUnknown FVM.Tests.Core.Memory.ProgTotal MemModel MProp

abbrev M := SemM LErr TS Unit
abbrev SA := SAssn Nat (Nat × Nat) Nat Nat TS Unit
abbrev MP := MProp Nat (Nat × Nat) Nat Nat

/-- The cell `l` owned in full, at some value. -/
abbrev cellAny (l : Nat × Nat) : SA := fun _ _ _ r => ∃ v, cellPt l Perm.full v r

/-! ## The requests -/

/-- A load of a fully owned cell, with an assertion `F` beside it. -/
@[lspec] theorem load_fr (l : Nat × Nat) (x : Nat) (F : MP) (QE : QA) (D : DivPost Unit) :
    LTriple memL (memOp memL LErr.mem (.load l) : M Nat)
      (fun _ _ _ r => (cellPt l Perm.full x ∗ F) r)
      (fun v _ _ _ r => v = x ∧ (cellPt l Perm.full x ∗ F) r) QE D := by
  have h := (LTriple.memOp (L := memL) (ι := LErr.mem) (E := Unit) (D := D)
    (QE := fun _ _ _ _ => False) (load_localG l Perm.full x) (fun _ _ _ => True)
    (fun _ _ _ _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ h => h.elim)).frame F
  refine h.conseq ?_ ?_ (fun _ _ _ _ h => ?_)
  · intro _ _ _ r h
    rw [sep_comm] at h
    exact sep_mono (fun _ hc => ⟨trivial, hc⟩) r h
  · rintro v _ _ _ r ⟨a, b, hab, hF, -, hv, hc⟩
    exact ⟨hv, b, a, hab.comm, hc, hF⟩
  · obtain ⟨_, _, _, _, h⟩ := h; exact h.elim

/-- An internal choice leaves the memory alone: the assertion `F` beside it passes it. -/
@[lspec] theorem chooseInt_fr (F : MP) (QE : QA) (D : DivPost Unit) :
    LTriple memL (chooseInt : M Nat) (fun _ _ _ r => F r) (fun _ _ _ _ r => F r) QE D :=
  LTriple.decode (L := memL) (Q := fun _ _ _ _ r => F r) (fun _ _ => rfl) .int id

/-- A request never diverges. -/
theorem noDiv_op {β : Type} (q : TOp β) (o : Orc) : (memOp memL LErr.mem q : M β).NoDiv o :=
  fun s => by rw [run_memOp]; split <;> exact ⟨_, _, rfl⟩

/-! ## The frame semantics of a loop -/

/-- A round of a loop read as a frame step: go round, or return. -/
def toFrame {S R C : Type} : S ⊕ R → S ⊕ (R ⊕ (C × S))
  | .inl s => .inl s
  | .inr r => .inr (.inl r)

/-- **The frame semantics of a loop**: the call sets up the loop state by `init`, each frame step
is one round of `step`, and nothing calls. -/
def loopF {C S R : Type} (init : C → M S) (step : S → M (S ⊕ R)) : FrameSem M C S R where
  init := init
  fstep s := toFrame <$> step s
  resume s _ := pure (.inl s)

/-- The big step of a loop's frame semantics is the loop. -/
theorem loopF_eq {C S R : Type} (init : C → M S) (step : S → M (S ⊕ R)) (c : C) :
    callBig (loopF init step) c = (init c >>= iter step) := by
  rw [callBig_unfold]
  show init c >>= iter (bigStep (loopF init step) (callBig (loopF init step))) = _
  congr 2
  funext s
  show (toFrame <$> step s) >>= bigK (loopF init step) (callBig (loopF init step)) = _
  rw [map_eq_pure_bind, bind_assoc]
  conv => rhs; rw [← bind_pure (step s)]
  congr 1
  funext r
  cases r <;> simp [toFrame, bigK]

/-- A loop's frame semantics never diverges in a primitive when its setup and its rounds do not. -/
theorem loopF_noDiv {C S R : Type} {init : C → M S} {step : S → M (S ⊕ R)}
    (hi : ∀ c o, (init c).NoDiv o) (hs : ∀ s o, (step s).NoDiv o) :
    (loopF init step).PrimsNoDivAll where
  init := hi
  fstep s o := noDiv_map _ (hs s o)
  resume _ _ o := noDiv_pure _ o

/-- **The frame semantics of a control-flow graph**: `loopF` whose round is a block. -/
abbrev cfgF {C Label Args R : Type} (init : C → M (Label × Args))
    (body : Label × Args → BM Label Args M R) : FrameSem M C (Label × Args) R :=
  loopF init fun j => blockStep (body j)

/-- The big step of a graph's frame semantics is the graph. -/
theorem cfgF_eq {C Label Args R : Type} (init : C → M (Label × Args))
    (body : Label × Args → BM Label Args M R) (c : C) :
    callBig (cfgF init body) c = (init c >>= runBM body) :=
  loopF_eq _ _ c

/-- A start state whose memory is well formed and owns what the precondition `P` asserts, at every
oracle: what `LTriple.terminates` asks of the precondition. -/
abbrev Owns (s₀ : TS) (P : SA) : Prop := ∀ o, Wf (memL.get s₀) ∧ own (P o s₀ []) (memL.get s₀)

/-! ## A counting loop whose counter is in memory -/

/-- `L1: i = load l; if (i < 10) { store l (i + 1); br L1 } else ret i`: the counter lives in the
cell `l`, and the jump carries nothing. -/
def countBlock (l : Nat × Nat) (_ : Unit × Unit) : BM Unit Unit M Nat :=
  ExceptT.mk (memOp memL LErr.mem (.load l) >>= fun i =>
    if i < 10 then memOp memL LErr.mem (.store l (i + 1)) >>= fun _ => pure (.error ((), ()))
    else pure (.ok i))

/-- The order of a counter that goes up to `10`: `i'` is below `i` when it is nearer to `10`. -/
def upTo10 (i' i : Nat) : Prop := 10 - i' < 10 - i

theorem upTo10_wf : WellFounded upTo10 := (measure fun i => 10 - i).wf

/-- **The counting loop, total, by `lvcgen` alone**: `i = 0`, then the graph; the cut map indexed
by the cell's content, in the order up to `10` (`ghost (I, hwf)`); the entry chooses the index `0`
from the store, each jump the index the cell holds after the store. -/
theorem count_total (l : Nat × Nat) (QE : QA) :
    LTriple memL (memOp memL LErr.mem (.store l 0) >>= fun _ => runBM (countBlock l) ((), ()))
      (cellAny l) (fun i _ _ _ r => i = 10 ∧ cellPt l Perm.full 10 r) QE DivPost.total := by
  lvcgen [cellAny, countBlock, upTo10] invariants [countBlock l => ghost (fun x n => match x with
    | .inl _ => fun _ _ _ r => n ≤ 10 ∧ cellPt l Perm.full n r
    | .inr i => fun _ _ _ r => i = n ∧ n = 10 ∧ cellPt l Perm.full n r, upTo10_wf)]

/-- **The counting loop, its index fixed by an equation** (`ghost I`, in `Nat`'s order): the index
is the distance to `10`, `n = 10 - i`, an equation of the invariant that the walk solves for the
index. -/
theorem count_total_eq (l : Nat × Nat) (QE : QA) :
    LTriple memL (memOp memL LErr.mem (.store l 0) >>= fun _ => runBM (countBlock l) ((), ()))
      (cellAny l) (fun i _ _ _ r => i = 10 ∧ cellPt l Perm.full 10 r) QE DivPost.total := by
  lvcgen [cellAny, countBlock] invariants [countBlock l => ghost (fun x n => match x with
    | .inl _ => fun _ _ _ r => ∃ i, n = 10 - i ∧ i ≤ 10 ∧ cellPt l Perm.full i r
    | .inr i => fun _ _ _ r => i = 10 ∧ cellPt l Perm.full i r)]

/-- **An index under a function inside an atom, at a back edge**: the invariant writes the
distance inside the cell's atom, `cellPt l Perm.full (10 - n)`, and the precondition is a cell of
that form, so the entry finds the index. At the back edge the cell holds `10 - n + 1`, which does
not cancel against `10 - n'`. The index is then fixed at `(10 - n).succ`, a value that the bound
`n' ≤ 10` of the invariant and the loop's guard `10 - n < 10` happen to fit, and the walk leaves
the cell's entailment and the decrease at that index, both false in general. The hypotheses
`frame` and `stuck`, which no solver of the walk opens, stand for those two goals, so that the
example checks the goals left. -/
example (l : Nat × Nat) (k : Nat) (QE : QA)
    (frame : PLift (∀ n (r : Res Nat (Nat × Nat) Nat Nat),
      cellPt l Perm.full (10 - n + 1) r → cellPt l Perm.full (10 - (10 - n).succ) r))
    (stuck : ∀ n, PLift ((10 - n).succ < n)) :
    LTriple memL (runBM (countBlock l) ((), ()))
      (fun _ _ _ r => k ≤ 10 ∧ cellPt l Perm.full (10 - k) r)
      (fun i _ _ _ r => i = 10 ∧ cellPt l Perm.full 10 r) QE DivPost.total := by
  lvcgen [countBlock] invariants [countBlock l => ghost (fun x n => match x with
    | .inl _ => fun _ _ _ r => n ≤ 10 ∧ cellPt l Perm.full (10 - n) r
    | .inr i => fun _ _ _ r => i = 10 ∧ cellPt l Perm.full i r)]
  · exact frame.down _
  · exact (stuck _).down

/-- The counting loop's frame semantics: the setup stores `0`, each round is a block. -/
def countF (l : Nat × Nat) : FrameSem M Unit (Unit × Unit) Nat :=
  cfgF (fun _ => memOp memL LErr.mem (.store l 0) >>= fun _ => pure ((), ())) (countBlock l)

theorem countF_noDiv (l : Nat × Nat) : (countF l).PrimsNoDivAll :=
  loopF_noDiv (fun _ o => noDiv_bind (noDiv_op _ o) fun _ => noDiv_pure _ o)
    fun _ o => noDiv_bind (noDiv_bind (noDiv_op _ o) fun i => by
      show (if i < 10 then _ else _ : M _).NoDiv o
      split
      · exact noDiv_bind (noDiv_op _ o) fun _ => noDiv_pure _ o
      · exact noDiv_pure _ o) fun _ => noDiv_pure _ o

/-- **The counting loop terminates**, at every oracle, with no outcome, from a state that owns the
cell. -/
theorem count_terminates (l : Nat × Nat) (s₀ : TS) (h₀ : Owns s₀ (cellAny l)) :
    Terminates (countF l) (fun _ => True) (.call () [], s₀) :=
  LTriple.terminates (QE := fun _ _ _ _ => False) (countF_noDiv l)
    (by rw [countF, cfgF_eq]; simp only [bind_assoc, pure_bind]; exact count_total l _) h₀
    fun _ _ _ ⟨_, _, _, _, hf⟩ => hf.elim

/-- **The counting loop terminates under the error assertion for termination** (`termQE`, which
excludes undefined behaviour, unsupported behaviour and exhaustion; `LTriple.terminatesTerm`): its
total triple, generic in the error assertion, taken at `termQE`, and every outcome that the
assertion excludes counted bad. -/
theorem count_terminatesTerm (l : Nat × Nat) (s₀ : TS) (h₀ : Owns s₀ (cellAny l)) :
    Terminates (countF l) (fun e => (LErr.kind e).allowedTerm = false) (.call () [], s₀) :=
  LTriple.terminatesTerm (κ := LErr.kind) (tp := fun _ _ _ _ => True) (countF_noDiv l)
    (by rw [countF, cfgF_eq]; simp only [bind_assoc, pure_bind]; exact count_total l _) h₀
    fun _ h => h

/-! ## A loop bounded by a choice -/

/-- `L1: x = load l; if (x > 0) { store l (x - 1); br L1 } else ret`. -/
def downBlock (l : Nat × Nat) (_ : Unit × Unit) : BM Unit Unit M Unit :=
  ExceptT.mk (memOp memL LErr.mem (.load l) >>= fun x =>
    if 0 < x then memOp memL LErr.mem (.store l (x - 1)) >>= fun _ => pure (.error ((), ()))
    else pure (.ok ()))

/-- The cut map: at the index `n`, the cell holds `n`. -/
def downInv (l : Nat × Nat) : GhostLoopInv ((Unit × Unit) ⊕ Unit) Nat SA := fun x n =>
  match x with
  | .inl _ => fun _ _ _ r => cellPt l Perm.full n r
  | .inr _ => cellAny l

/-- **The loop bounded by a choice, total, by `lvcgen` alone**: `x = choose`, stored, then the
graph, its cut map indexed by the cell's content (`ghost I`); the entry chooses the chosen value
as the index. -/
theorem choose_total (l : Nat × Nat) (QE : QA) :
    LTriple memL (chooseInt >>= fun x => memOp memL LErr.mem (.store l x) >>= fun _ =>
        runBM (downBlock l) ((), ()))
      (cellAny l) (fun _ => cellAny l) QE DivPost.total := by
  lvcgen [cellAny, downBlock, downInv] invariants [downBlock l => ghost downInv l]

/-- The same graph from any state of the cell, its entry positional. -/
theorem down_total (l : Nat × Nat) (QE : QA) :
    LTriple memL (runBM (downBlock l) ((), ())) (cellAny l) (fun _ => cellAny l) QE
      DivPost.total := by
  lvcgen [cellAny, downBlock, downInv] invariants [ghost downInv l]

/-- `Nat`'s order, as a relation that the walk unfolds by name. -/
def ltN (a b : Nat) : Prop := a < b

theorem ltN_wf : WellFounded ltN := Nat.lt_wfRel.wf

/-- The same graph, its entry positional with the index's order (`ghost (I, hwf)`). -/
theorem down_total_wf (l : Nat × Nat) (QE : QA) :
    LTriple memL (runBM (downBlock l) ((), ())) (cellAny l) (fun _ => cellAny l) QE
      DivPost.total := by
  lvcgen [cellAny, downBlock, downInv, ltN] invariants [ghost (downInv l, ltN_wf)]

/-- **The control**: the plain form reads no cell, and a jump that carries nothing allows only a
constant measure, whose decrease `0 < 0` the walk leaves, as its only goal. The hypothesis `stuck`,
which no solver of the walk opens, stands for that decrease, so that the example checks the goal
left. -/
example (l : Nat × Nat) (QE : QA) (stuck : PLift ((0 : Nat) < 0)) :
    LTriple memL (runBM (downBlock l) ((), ())) (cellAny l) (fun _ => cellAny l) QE
      DivPost.total := by
  lvcgen [cellAny, downBlock] invariants [downBlock l => (fun _ => cellAny l, fun _ => 0)]
  guard_target =ₛ 0 < 0
  exact stuck.down

/-- error: lvcgen: a ghost entry where the measure of the invariant before it was due -/
#guard_msgs in
/-- A ghost entry where a positional measure was due: an error, not a measure. -/
example (l : Nat × Nat) (QE : QA) :
    LTriple memL (runBM (downBlock l) ((), ())) (cellAny l) (fun _ => cellAny l) QE
      DivPost.total := by
  lvcgen [cellAny, downBlock, downInv] invariants [fun _ => cellAny l, ghost downInv l]

/-- One round of the loop as a step of `iter`. -/
def downStep (l : Nat × Nat) (_ : Unit) : M (Unit ⊕ Unit) :=
  memOp memL LErr.mem (.load l) >>= fun x =>
    if 0 < x then memOp memL LErr.mem (.store l (x - 1)) >>= fun _ => pure (.inl ())
    else pure (.inr ())

/-- **The same as a loop** (`vc_iter_total_ghost_fr`). -/
theorem chooseLoop_total (l : Nat × Nat) (QE : QA) :
    LTriple memL (chooseInt >>= fun x => memOp memL LErr.mem (.store l x) >>= fun _ =>
        iter (downStep l) ())
      (cellAny l) (fun _ => cellAny l) QE DivPost.total := by
  lvcgen [cellAny, downStep] invariants [downStep l => ghost (fun x n => match x with
    | .inl _ => fun _ _ _ r => cellPt l Perm.full n r
    | .inr _ => cellAny l)]

/-- **The same in the order of a well-founded relation** (`ghost (I, hwf)`,
`vc_iter_total_ghost_wf_fr`). -/
theorem chooseLoop_total_wf (l : Nat × Nat) (QE : QA) :
    LTriple memL (chooseInt >>= fun x => memOp memL LErr.mem (.store l x) >>= fun _ =>
        iter (downStep l) ())
      (cellAny l) (fun _ => cellAny l) QE DivPost.total := by
  lvcgen [cellAny, downStep, ltN] invariants [downStep l => ghost (fun x n => match x with
    | .inl _ => fun _ _ _ r => cellPt l Perm.full n r
    | .inr _ => cellAny l, ltN_wf)]

/-- The loop's frame semantics: the setup chooses and stores. -/
def chooseF (l : Nat × Nat) : FrameSem M Unit (Unit × Unit) Unit :=
  cfgF (fun _ => chooseInt >>= fun x => memOp memL LErr.mem (.store l x) >>= fun _ =>
      pure ((), ())) (downBlock l)

theorem chooseF_noDiv (l : Nat × Nat) : (chooseF l).PrimsNoDivAll :=
  loopF_noDiv (fun _ o => noDiv_bind (noDiv_choose _) fun _ =>
      noDiv_bind (noDiv_op _ o) fun _ => noDiv_pure _ o)
    fun _ o => noDiv_bind (noDiv_bind (noDiv_op _ o) fun x => by
      show (if 0 < x then _ else _ : M _).NoDiv o
      split
      · exact noDiv_bind (noDiv_op _ o) fun _ => noDiv_pure _ o
      · exact noDiv_pure _ o) fun _ => noDiv_pure _ o

/-- **The loop bounded by a choice terminates**, at every oracle. -/
theorem choose_terminates (l : Nat × Nat) (s₀ : TS) (h₀ : Owns s₀ (cellAny l)) :
    Terminates (chooseF l) (fun _ => True) (.call () [], s₀) :=
  LTriple.terminates (QE := fun _ _ _ _ => False) (chooseF_noDiv l)
    (by rw [chooseF, cfgF_eq]; simp only [bind_assoc, pure_bind]; exact choose_total l _) h₀
    fun _ _ _ ⟨_, _, _, _, hf⟩ => hf.elim

/-! ## The two-phase loop -/

/-- `L1: y = load b; if (y > 0) { store b (y - 1); br L1 } else { x = load a; if (x > 0)
{ store a (x - 1); store b (choose); br L1 } else ret }`. -/
def lexBlock (a b : Nat × Nat) (_ : Unit × Unit) : BM Unit Unit M Unit :=
  ExceptT.mk (memOp memL LErr.mem (.load b) >>= fun y =>
    if 0 < y then memOp memL LErr.mem (.store b (y - 1)) >>= fun _ => pure (.error ((), ()))
    else memOp memL LErr.mem (.load a) >>= fun x =>
      if 0 < x then memOp memL LErr.mem (.store a (x - 1)) >>= fun _ =>
        chooseInt >>= fun v => memOp memL LErr.mem (.store b v) >>= fun _ =>
          pure (.error ((), ()))
      else pure (.ok ()))

/-- Both cells owned. -/
abbrev cells (a b : Nat × Nat) : SA := fun _ _ _ r =>
  ∃ x y, (cellPt a Perm.full x ∗ cellPt b Perm.full y) r

/-- **The two-phase loop, total, by `lvcgen` alone**: the cut map indexed by the pair of the cells'
contents, in the lexicographic order (`ghost (I, Measure.lexNat_wf)`), though the oracle resets `y`
to any value. -/
theorem lex_total (a b : Nat × Nat) (QE : QA) :
    LTriple memL (chooseInt >>= fun x => memOp memL LErr.mem (.store a x) >>= fun _ =>
        chooseInt >>= fun y => memOp memL LErr.mem (.store b y) >>= fun _ =>
          runBM (lexBlock a b) ((), ()))
      (cells a b) (fun _ => cells a b) QE DivPost.total := by
  lvcgen [cells, lexBlock, Measure.lexNat_rel_iff] invariants [lexBlock a b => ghost (fun x n =>
    match x with
    | .inl _ => fun _ _ _ r => ∃ p q, n = (p, q) ∧ (cellPt a Perm.full p ∗ cellPt b Perm.full q) r
    | .inr _ => cells a b, Measure.lexNat_wf)]

/-- The two-phase loop's frame semantics: the setup chooses and stores both counters. -/
def lexF (a b : Nat × Nat) : FrameSem M Unit (Unit × Unit) Unit :=
  cfgF (fun _ => chooseInt >>= fun x => memOp memL LErr.mem (.store a x) >>= fun _ =>
      chooseInt >>= fun y => memOp memL LErr.mem (.store b y) >>= fun _ => pure ((), ()))
    (lexBlock a b)

theorem lexF_noDiv (a b : Nat × Nat) : (lexF a b).PrimsNoDivAll :=
  loopF_noDiv (fun _ o => noDiv_bind (noDiv_choose _) fun _ =>
      noDiv_bind (noDiv_op _ o) fun _ => noDiv_bind (noDiv_choose _) fun _ =>
        noDiv_bind (noDiv_op _ o) fun _ => noDiv_pure _ o)
    fun _ o => noDiv_bind (noDiv_bind (noDiv_op _ o) fun y => by
      show (if 0 < y then _ else _ : M _).NoDiv o
      split
      · exact noDiv_bind (noDiv_op _ o) fun _ => noDiv_pure _ o
      · refine noDiv_bind (noDiv_op _ o) fun x => ?_
        show (if 0 < x then _ else _ : M _).NoDiv o
        split
        · exact noDiv_bind (noDiv_op _ o) fun _ => noDiv_bind (noDiv_choose _) fun _ =>
            noDiv_bind (noDiv_op _ o) fun _ => noDiv_pure _ o
        · exact noDiv_pure _ o) fun _ => noDiv_pure _ o

/-- **The two-phase loop terminates**, at every oracle. -/
theorem lex_terminates (a b : Nat × Nat) (s₀ : TS) (h₀ : Owns s₀ (cells a b)) :
    Terminates (lexF a b) (fun _ => True) (.call () [], s₀) :=
  LTriple.terminates (QE := fun _ _ _ _ => False) (lexF_noDiv a b)
    (by rw [lexF, cfgF_eq]; simp only [bind_assoc, pure_bind]; exact lex_total a b _) h₀
    fun _ _ _ ⟨_, _, _, _, hf⟩ => hf.elim

/-! ## A recursion on a choice, the ghost changing at the call -/

/-- The calls: `main`, and `f`, which takes no argument: its counter is the cell's content. -/
inductive Call where
  | main
  | f

/-- The frames: `main` before its call (`m0`) and after it, with the callee's result (`m1`); `f`
at its test (`f0`) and after its call, with the callee's result (`f1`). -/
inductive RFr where
  | m0
  | m1 (y : Nat)
  | f0
  | f1 (y : Nat)

/-- `main() { x = choose; store l x; return f() }` and
`f() { v = load l; if (v == 0) return 0; else { store l (v - 1); return f() + 1 } }`. -/
def recMF (l : Nat × Nat) : FrameSem M Call RFr Nat where
  init c := pure (match c with
    | .main => .m0
    | .f => .f0)
  fstep fr := match fr with
    | .m0 => chooseInt >>= fun x => memOp memL LErr.mem (.store l x) >>= fun _ =>
        pure (.inr (.inr (.f, .m1 0)))
    | .m1 y => pure (.inr (.inl y))
    | .f0 => memOp memL LErr.mem (.load l) >>= fun v =>
        if v = 0 then pure (.inr (.inl 0))
        else memOp memL LErr.mem (.store l (v - 1)) >>= fun _ => pure (.inr (.inr (.f, .f1 0)))
    | .f1 y => pure (.inr (.inl (y + 1)))
  resume fr r := pure (.inl (match fr with
    | .m1 _ => .m1 r
    | .f1 _ => .f1 r
    | fr => fr))

/-- The contracts, at the ghost `g`: `f` starts with `g` in the cell, and returns `g`, the cell
spent; `main` starts with any value in the cell. -/
def recP (l : Nat × Nat) : Call → Nat → SA
  | .main, _ => cellAny l
  | .f, g => fun _ _ _ r => cellPt l Perm.full g r

def recQ (l : Nat × Nat) : Call → Nat → Nat → SA
  | .main, _, _ => fun _ _ _ r => cellPt l Perm.full 0 r
  | .f, g, v => fun _ _ _ r => v = g ∧ cellPt l Perm.full 0 r

/-- The measure on calls and ghosts: `main` above every call of `f`, whose ghost the oracle
chooses, so at the lexicographic order; a call of `f` at a smaller ghost below its caller. -/
def recμ : Call → Nat → Nat × Nat
  | .main, _ => (1, 0)
  | .f, g => (0, g)

/-- The invariant of an activation's frame loop, at the ghost `g`: `main` before its call owns the
cell, after it the cell is spent; `f` at its test holds `g` in the cell, after its call has the
callee's result one below `g`. -/
def recInv (l : Nat × Nat) : Call → Nat → LoopInv (RFr ⊕ Nat) SA
  | .main, _ => fun x => match x with
    | .inl .m0 => cellAny l
    | .inl (.m1 _) => fun _ _ _ r => cellPt l Perm.full 0 r
    | .inl _ => fun _ _ _ _ => False
    | .inr _ => fun _ _ _ r => cellPt l Perm.full 0 r
  | .f, g => fun x => match x with
    | .inl .f0 => fun _ _ _ r => cellPt l Perm.full g r
    | .inl (.f1 y) => fun _ _ _ r => y + 1 = g ∧ cellPt l Perm.full 0 r
    | .inl _ => fun _ _ _ _ => False
    | .inr v => fun _ _ _ r => v = g ∧ cellPt l Perm.full 0 r

/-- The measure of an activation's frame loop: the frame before the call above the one after. -/
def recLoopμ : Call → RFr → Nat
  | .main, .m0 => 1
  | .f, .f0 => 1
  | _, _ => 0

/-- **Every call returns, at every oracle** (`LTriple.rec_total_ghost_wf` at `Measure.lexNat` on
the big step's unfolding): each activation's frame loop by `lvcgen` with its invariant, each call
through the assumed contract (`specs [ih]`), the callee's ghost found from the cell after the
store, below the caller's. -/
theorem recM_total (l : Nat × Nat) (QE : QA) :
    ∀ c g, LTriple memL (callBig (recMF l) c) (recP l c g) (recQ l c g) QE DivPost.total := by
  refine LTriple.rec_total_ghost_wf Measure.lexNat_wf
    (F := fun k c => (recMF l).init c >>= iter (bigStep (recMF l) k)) (callBig_unfold (recMF l))
    (recP l) (recQ l) recμ fun c g ih => ?_
  cases c with
  | main =>
    lvcgen [cellAny, recP, recQ, recμ, recInv, recLoopμ, Measure.lexNat_rel_iff] specs [ih]
      invariants [bigStep (recMF l) (callBig (recMF l)) => (recInv l .main g, recLoopμ .main)]
  | f =>
    lvcgen [cellAny, recP, recQ, recμ, recInv, recLoopμ, Measure.lexNat_rel_iff] specs [ih]
      invariants [bigStep (recMF l) (callBig (recMF l)) => (recInv l .f g, recLoopμ .f)]

open Lean Elab Tactic FVM.Memory.VCGen FVM.Memory.SepTactic in
/-- **A language's own walk** (`lvcgen_lang lvcgen …`): the clauses of `lvcgen`, read as a
language's tactic reads its own, the configuration built by `Config.make` alone, then the walk
(`extract`). -/
elab "lvcgen_lang " t:tactic : tactic => withMainContext do
  let stx := t.raw
  let (keyed, pairs) ← invEntries (clauseArgs stx[3])
  let (names, facts) ← argTerms (optSepArgs stx[1])
  let cfg ← Config.make ((← labelled `lvcgen_unfold) ++ names)
    (← elabLemmas (optSepArgs stx[4])) (← elabLemmas (clauseArgs stx[2])) keyed pairs facts
  let (_, g) ← (← getMainGoal).intros
  setGoals ((← extract cfg g) ++ (← getGoals).drop 1)

/-- **The recursion by a language's own walk**: `f`'s activation, where the load's equation
eliminates the ghost that the assumed contract `ih` mentions, finds `ih` again after the
substitution (`refreshSpec`) from the configuration `Config.make` gives (`Config.specNames`). -/
theorem recM_total_lang (l : Nat × Nat) (QE : QA) :
    ∀ c g, LTriple memL (callBig (recMF l) c) (recP l c g) (recQ l c g) QE DivPost.total := by
  refine LTriple.rec_total_ghost_wf Measure.lexNat_wf
    (F := fun k c => (recMF l).init c >>= iter (bigStep (recMF l) k)) (callBig_unfold (recMF l))
    (recP l) (recQ l) recμ fun c g ih => ?_
  cases c with
  | main =>
    lvcgen_lang lvcgen [cellAny, recP, recQ, recμ, recInv, recLoopμ, Measure.lexNat_rel_iff]
      specs [ih]
      invariants [bigStep (recMF l) (callBig (recMF l)) => (recInv l .main g, recLoopμ .main)]
  | f =>
    lvcgen_lang lvcgen [cellAny, recP, recQ, recμ, recInv, recLoopμ, Measure.lexNat_rel_iff]
      specs [ih] invariants [bigStep (recMF l) (callBig (recMF l)) => (recInv l .f g, recLoopμ .f)]

theorem recMF_noDiv (l : Nat × Nat) : (recMF l).PrimsNoDivAll where
  init _ o := noDiv_pure _ o
  fstep fr o := by
    cases fr with
    | m0 => exact noDiv_bind (noDiv_choose _) fun _ =>
        noDiv_bind (noDiv_op _ o) fun _ => noDiv_pure _ o
    | m1 => exact noDiv_pure _ o
    | f0 =>
      refine noDiv_bind (noDiv_op _ o) fun v => ?_
      show (if v = 0 then _ else _ : M _).NoDiv o
      split
      · exact noDiv_pure _ o
      · exact noDiv_bind (noDiv_op _ o) fun _ => noDiv_pure _ o
    | f1 => exact noDiv_pure _ o
  resume _ _ o := noDiv_pure _ o

/-- **The recursion terminates**, at every oracle: `main`'s contract at any ghost. -/
theorem recM_terminates (l : Nat × Nat) (s₀ : TS) (h₀ : Owns s₀ (cellAny l)) :
    Terminates (recMF l) (fun _ => True) (.call .main [], s₀) :=
  LTriple.terminates (QE := fun _ _ _ _ => False) (recMF_noDiv l) (recM_total l _ .main 0) h₀
    fun _ _ _ ⟨_, _, _, _, hf⟩ => hf.elim

/-! ## A recursion whose contract is indexed by its measure -/

/-- `cd() { v = load l; if (v == 0) return 0; else { store l (v - 1); return cd() + 1 } }`, a
recursive definition. -/
def cdRec (l : Nat × Nat) (_ : Unit) : M Nat :=
  memOp memL LErr.mem (.load l) >>= fun v =>
    if v = 0 then pure 0
    else memOp memL LErr.mem (.store l (v - 1)) >>= fun _ => cdRec l () >>= fun y => pure (y + 1)
partial_fixpoint

/-- **The recursion by `LTriple.rec_total_ghostMeasure`**, its contract indexed by the measure, the cell's
content: the call's index found by `lvcgen specs [ih]` from the cell after the store. -/
theorem cdRec_total (l : Nat × Nat) (QE : QA) :
    ∀ c n, LTriple memL (cdRec l c) (fun _ _ _ r => cellPt l Perm.full n r)
      (fun _ _ _ _ r => cellPt l Perm.full 0 r) QE DivPost.total :=
  LTriple.rec_total_ghostMeasure (F := fun k _ => memOp memL LErr.mem (.load l) >>= fun v =>
      if v = 0 then pure 0
      else memOp memL LErr.mem (.store l (v - 1)) >>= fun _ => k () >>= fun y => pure (y + 1))
    (fun c => cdRec.eq_1 l c) (fun _ n _ _ _ r => cellPt l Perm.full n r)
    (fun _ _ _ _ _ r => cellPt l Perm.full 0 r) fun _ _ ih => by
      lvcgen specs [ih]

/-! ## The rules by hand -/

/-- **A graph from a precondition that gives its cut map at some index**
(`LTriple.runBM_total_entry_ghost_wf`): the blocks proved at the ghost index by `lvcgen`. -/
theorem down_entry (l : Nat × Nat) (QE : QA) :
    LTriple memL (runBM (downBlock l) ((), ())) (cellAny l) (fun _ => cellAny l) QE
      DivPost.total :=
  LTriple.runBM_total_entry_ghost_wf (rel := (· < ·)) Nat.lt_wfRel.wf
    (fun _ n _ _ _ r => cellPt l Perm.full n r) (fun _ => cellAny l) ((), ())
    (fun _ _ _ _ ⟨v, h⟩ => ⟨v, h⟩) fun j n => by
      unfold downBlock
      lvcgen [cellAny]

/-- **The same graph in body mode** (`LTriple.runBM_body_ghost`): the cut map at each frame `R` is
the whole state owning `R` beside the cell that holds the index, and each block's plain triple is
read off its local triple (`lvcgen`, as above) at that frame. -/
theorem down_entry_body (l : Nat × Nat) (QE : QA) :
    LTriple memL (runBM (downBlock l) ((), ())) (cellAny l) (fun _ => cellAny l) QE
      DivPost.total := by
  have hblk : ∀ (j : Unit × Unit) (n : Nat), LTriple memL (downBlock l j).run
      (fun _ _ _ r => cellPt l Perm.full n r)
      (fun r => match r with
        | .error _ => fun _ _ _ r => ∃ n', n' < n ∧ cellPt l Perm.full n' r
        | .ok _ => cellAny l) QE DivPost.total := by
    intro j n
    unfold downBlock
    lvcgen [cellAny]
  refine LTriple.runBM_body_ghost
    (fun R _ n _ s _ => Wf (memL.get s) ∧ own (R ∗ cellPt l Perm.full n) (memL.get s)) ((), ())
    (fun R o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, v, hv⟩ => ⟨v, hwf, b, c, hj, r₁, r₂, hr, hR, hv⟩)
    fun R j n => ⟨fun o s hi hp => ?_⟩
  have hw := (hblk j n R).le_wp o s hi hp
  rw [ExceptT.wp_apply_eq]
  refine wp_mono (fun r o' s' hi' h => ?_) (fun _ _ _ h => h) hw
  cases r with
  | error j' =>
    obtain ⟨hwf, b, c, hj, r₁, r₂, hr, hR, n', hlt, hc⟩ := h
    exact ⟨n', hlt, hwf, b, c, hj, r₁, r₂, hr, hR, hc⟩
  | ok v => exact h

open FVM.Tests.Core.Memory.ProgTotal (checkRoute)

#eval checkRoute ``LTriple.rec_total_ghost [``LTriple.rec_total_ghost_wf] []
#eval checkRoute ``vc_iter_total_ghost_fr [``vc_iter_total_ghost_wf_fr] []
#eval checkRoute ``vc_runBM_total_ghost_fr [``vc_runBM_total_ghost_wf_fr] []

end FVM.Tests.Core.Memory.ProgTotalGhost
