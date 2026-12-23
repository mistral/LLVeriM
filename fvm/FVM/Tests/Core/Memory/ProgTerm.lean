import FVM.Tests.Core.Memory.ProgTotal
import FVM.Core.Memory.ProgTerm

/-!
# Tests for `FVM.Core.Memory.ProgTerm`

The error assertion for termination on the toy language of `FVM.Tests.Core.Memory.ProgUnknown`:
the toy memory behind the lens `memL`, errors in `LErr`, an exit a trap, and the toy memory's
running out of blocks (`oom`) of the kind `exhausted`. On it:

* **the assertion by kind**: an exhausted memory and `ub` meet no `termQE`, though `kindQE` accepts
  the first; an exit meets it as the trap assertion (`termQE_trap`), and then meets `kindQE`
  (`termQE_kindQE`); at any classifier, an error of kind `unsupported` meets no `termQE`;
* **the request rule on a request that may fail with each kind but `unsupported`**: a checked load
  past the end of a block, whose only failure is a trap, under `termQE`, the record still owned at
  the trap (`loadChecked_oob_term`, `LTriple.memOpTerm`); an allocation, and a load of a cell that
  is not owned (`load_unowned_localG`): at the memory of capacity zero they fail, with the exhausted
  memory and with `ub`, so every specification of them from nothing whose guard that memory meets
  admits that failure, and the rule's hypothesis `hterm` fails for it (`alloc_not_hterm`,
  `load_not_hterm`, applied to `alloc_localG` and `load_unowned_localG`); with a guard that leaves
  room, the allocation admits no failure (`alloc_room_localG`, `LocalG.narrow`) and is proved under
  `termQE` (`alloc_room_term`), and so are two allocations in sequence from room for two
  (`alloc_two_term`); a store into an owned cell admits none (`store_term`);
* **a counted loop proved terminating**: the countdown of `FVM.Tests.Core.Memory.ProgTotal` through
  `lvcgen` under `termQE` (`loop_term_lvcgen`): its store admits no failure, so its specification,
  generic in the error assertion, meets `termQE`, and `lvcgen` needs no rule of its own. The frame
  semantics whose activation is that loop terminates at every oracle with every outcome but a trap
  (an exit or a memory trap) bad, exhaustion included, and with exhaustion alone bad
  (`LTriple.terminatesTerm`); the triple gives one under `kindQE` (`LTriple.kindQE_of_termQE`);
* **an allocating loop that no triple under `termQE` proves**: from the memory of capacity one, its
  second round runs out of blocks (`allocLoop_run`), so a triple under `termQE` from that state
  would end in an exhausted memory (`no_badTerm`): there is none, at any postcondition and
  divergence postcondition (`allocLoop_no_term`); the run ends in the memory's own error, `oom`,
  so `no_badTerm_mem` rules such a triple out at the memory's kind too.
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Memory.ProgTerm

open FVM FVM.SemM FVM.Memory FVM.Tests.Core.Memory.Toy FVM.Tests.Core.Memory.Bridge
  FVM.Tests.Core.Memory.ProgUnknown FVM.Tests.Core.Memory.ProgTotal MemModel MProp

/-! ## The assertion by kind -/

/-- An exhausted memory and `ub` meet no `termQE`; `kindQE` accepts the first. -/
example (tp : QA) (s : TS) (h : List Unit) (r : Res Nat (Nat × Nat) Nat Nat) (why : String) :
    ¬ termQE LErr.kind tp (.mem .oom) s h r ∧ ¬ termQE LErr.kind tp (.mem (.ub why)) s h r ∧
      kindQE LErr.kind tp (.mem .oom) s h r :=
  ⟨fun ht => Bool.false_ne_true (termQE_allowedTerm ht),
    fun ht => Bool.false_ne_true (termQE_allowedTerm ht), kindQE_exhausted rfl s h r⟩

/-- An exit is a trap: it meets `termQE` as the trap assertion, and then `kindQE`. -/
example (tp : QA) (c : Nat) (s : TS) (h : List Unit) (r : Res Nat (Nat × Nat) Nat Nat)
    (ht : tp (.exit c) s h r) :
    termQE LErr.kind tp (.exit c) s h r ∧ kindQE LErr.kind tp (.exit c) s h r :=
  have h' := (termQE_trap rfl).2 ht
  ⟨h', termQE_kindQE h'⟩

/-- At any classifier, an error of kind `unsupported` meets no `termQE`. -/
example (κ : LErr → ErrKind) (tp : QA) (e : LErr) (he : κ e = .unsupported) (s : TS)
    (h : List Unit) (r : Res Nat (Nat × Nat) Nat Nat) : ¬ termQE κ tp e s h r := fun ht => by
  have := termQE_allowedTerm ht
  rw [he] at this
  cases this

/-! ## The request rule, by the kind of the failure -/

/-- **A trap under `termQE`**: a checked load past the end of a block whose record is owned. Its
only failure is a trap, at which the record is still owned, the trap assertion. -/
theorem loadChecked_oob_term (b o n : Nat) (p : Perm) (h : n ≤ o) (D : DivPost Unit) :
    LTriple memL (memOp memL LErr.mem (.loadChecked (b, o)) : SemM LErr TS Unit Nat)
      (fun _ _ _ => recPt b p n) (fun _ _ _ _ _ => False)
      (termQE LErr.kind fun _ _ _ => recPt b p n) D :=
  (LTriple.memOpTerm (L := memL) (ι := LErr.mem) (κ := LErr.kind) (D := D)
    (Prog.loadChecked_oob_localG b o n p h) (fun _ _ _ => True) (fun _ _ _ _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) LErr.kind_mem
    (fun e he => by subst he; rfl) (fun _ _ _ _ _ _ _ _ hr => hr)).conseq
    (fun _ _ _ _ h => ⟨trivial, h⟩) (fun _ _ _ _ _ h => h.2) (fun _ _ _ _ h => h)

/-- A request's specification admits the failure the request gives at an invariant state whose
global part meets its guard, from an owned part of its view that meets its precondition. -/
theorem fails_of_run {β : Type} {o : TOp β} {G : Nat × Nat → Prop}
    {pre : MProp Nat (Nat × Nat) Nat Nat} {post : β → MProp Nat (Nat × Nat) Nat Nat}
    {G' : β → Nat × Nat → Nat × Nat → Prop} {fails : TErr → Prop}
    (h : LocalG TM o G pre post G' fails) {m : TM} {b c : Res Nat (Nat × Nat) Nat Nat}
    {e : TErr} (hwf : Wf m) (hG : G (glob m)) (hj : InView c b m) (hpre : pre b)
    (hr : TOp.run o m = .error e) : fails e := by
  have := h m b c hwf hG hj hpre
  rw [show MemModel.run (μ := TM) o m = .error e from hr] at this
  exact this

/-- The memory of capacity zero: no block, and no room for one. -/
def full : TM := ⟨fun _ => none, fun _ _ => 0, 0, 0⟩

/-- Owning nothing of `full`. -/
theorem full_inView : InView (view full) Res.emp full := (Res.Join.emp_left_iff.2 rfl).comm

/-- **The request rule refuses an allocation that may exhaust the memory**: a specification of the
allocation from nothing, at a guard that the memory of capacity zero meets, admits its exhausted
memory, so the rule's hypothesis `hterm` fails for it. -/
theorem alloc_not_hterm (n : Nat) {G : Nat × Nat → Prop}
    {post : Nat → MProp Nat (Nat × Nat) Nat Nat} {G' : Nat → Nat × Nat → Nat × Nat → Prop}
    {fails : TErr → Prop} (h : LocalG TM (.alloc n) G MProp.emp post G' fails) (hG : G (0, 0)) :
    ¬ ∀ e, fails e → (kind (μ := TM) e).allowedTerm = true := fun ht =>
  absurd (ht .oom (fails_of_run h (m := full) (fun _ _ => rfl) hG full_inView rfl rfl))
    (by decide)

/-- At the allocation's specification, `alloc_localG`, whose failure is the exhausted memory. -/
example (n : Nat) : ¬ ∀ e, TErr.kind e = .exhausted → (kind (μ := TM) e).allowedTerm = true :=
  alloc_not_hterm n (alloc_localG n) trivial

/-- **A load of a cell that is not owned**: from nothing to nothing, the global part unchanged; its
failure, the missing cell, is `ub`. -/
theorem load_unowned_localG (l : Nat × Nat) :
    LocalG TM (.load l) (fun _ => True) MProp.emp (fun _ => MProp.emp) (fun _ g g' => g' = g)
      (fun e => TErr.kind e = .ub) := by
  intro m b c _ _ hj hpre
  rw [show MemModel.run (μ := TM) (TOp.load l) m = TOp.run (.load l) m from rfl]
  cases hc : m.cell l with
  | some x => simp only [TOp.run, hc]; exact ⟨trivial, b, hpre, hj⟩
  | none => simp [TOp.run, hc, TErr.kind]

/-- **The request rule refuses a load that may be undefined behaviour**: a specification of the
load from nothing, at a guard that the memory of capacity zero meets, admits its missing cell, of
kind `ub`, so `hterm` fails for it; at `load_unowned_localG` in particular. -/
theorem load_not_hterm (l : Nat × Nat) {G : Nat × Nat → Prop}
    {post : Nat → MProp Nat (Nat × Nat) Nat Nat} {G' : Nat → Nat × Nat → Nat × Nat → Prop}
    {fails : TErr → Prop} (h : LocalG TM (.load l) G MProp.emp post G' fails) (hG : G (0, 0)) :
    ¬ ∀ e, fails e → (kind (μ := TM) e).allowedTerm = true := fun ht =>
  absurd (ht (.ub "load: no cell") (fails_of_run h (m := full) (fun _ _ => rfl) hG full_inView rfl
    rfl)) (by decide)

example (l : Nat × Nat) : ¬ ∀ e, TErr.kind e = .ub → (kind (μ := TM) e).allowedTerm = true :=
  load_not_hterm l (load_unowned_localG l) trivial

/-- **An allocation with room admits no failure**: under the guard that the next block number is
below the capacity, the toy's allocation never fails (`LocalG.narrow`). -/
theorem alloc_room_localG (n : Nat) :
    LocalG TM (.alloc n) (fun g => g.1 < g.2) MProp.emp (fun v => blockPt v n)
      (fun v g g' => v = g.1 ∧ g' = (g.1 + 1, g.2)) (fun e => TErr.kind e = .exhausted ∧ False) :=
  (alloc_localG n).narrow (fun _ _ => trivial) fun m _ hg e hr => by
    have hg' : m.next < m.cap := hg
    change TOp.run (.alloc n) m = .error e at hr
    simp [TOp.run, hg'] at hr

/-- **An allocation with room under `termQE`**: the guard in the precondition, the new block
named through `next` after it. -/
theorem alloc_room_term (n : Nat) (tp : QA) (D : DivPost Unit) :
    LTriple memL (memOp memL LErr.mem (.alloc n) : SemM LErr TS Unit Nat)
      (fun _ s _ r => (glob s.mem).1 < (glob s.mem).2 ∧ MProp.emp r)
      (fun v _ s _ r => (glob s.mem).1 = v + 1 ∧ blockPt v n r) (termQE LErr.kind tp) D :=
  LTriple.memOpTerm (L := memL) (ι := LErr.mem) (κ := LErr.kind) (D := D)
    (alloc_room_localG n) (fun _ s _ => (glob s.mem).1 < (glob s.mem).2)
    (fun v _ s _ => (glob s.mem).1 = v + 1) (fun _ _ _ h => h)
    (fun v _ _ _ m' _ ⟨hv, hg'⟩ => by show (glob m').1 = v + 1; rw [hg', hv]) LErr.kind_mem
    (fun _ he => he.2.elim) (fun _ he => he.2.elim)

/-- **Two allocations in sequence under `termQE`**, from room for two: the first leaves room for
the second, whose rule is framed by the first block. -/
theorem alloc_two_term (tp : QA) (D : DivPost Unit) :
    LTriple memL ((memOp memL LErr.mem (.alloc 1) : SemM LErr TS Unit Nat) >>= fun _ =>
        (memOp memL LErr.mem (.alloc 1) : SemM LErr TS Unit Nat))
      (fun _ s _ r => (glob s.mem).1 + 2 ≤ (glob s.mem).2 ∧ MProp.emp r)
      (fun _ _ _ _ _ => True) (termQE LErr.kind tp) D := by
  refine LTriple.bind
    (LTriple.memOpTerm (L := memL) (ι := LErr.mem) (κ := LErr.kind) (D := D)
      (alloc_room_localG 1) (fun _ s _ => (glob s.mem).1 + 2 ≤ (glob s.mem).2)
      (fun _ _ s _ => (glob s.mem).1 < (glob s.mem).2)
      (fun _ s _ h => by show (glob s.mem).1 < (glob s.mem).2; omega)
      (fun v _ s _ m' hΦ ⟨_, hg'⟩ => by
        show (glob m').1 < (glob m').2
        rw [hg']; show (glob s.mem).1 + 1 < (glob s.mem).2; omega)
      LErr.kind_mem (fun _ he => he.2.elim) (fun _ he => he.2.elim)) fun v => ?_
  have h2 := LTriple.frame (blockPt v 1)
    (LTriple.memOpTerm (L := memL) (ι := LErr.mem) (κ := LErr.kind)
      (tp := fun _ _ _ _ => False) (D := D)
      (alloc_room_localG 1) (fun _ s _ => (glob s.mem).1 < (glob s.mem).2)
      (fun _ _ _ _ => True) (fun _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial) LErr.kind_mem
      (fun _ he => he.2.elim) (fun _ he => he.2.elim))
  refine h2.conseq ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · rintro o s hi r ⟨hΦ, hb⟩
    have : (blockPt v 1 ∗ emp) r := by rw [sep_emp]; exact hb
    obtain ⟨a, b, hj, ha, hb'⟩ := this
    exact ⟨a, b, hj, ha, hΦ, hb'⟩
  · rintro e s hi r ⟨_, _, _, _, hq⟩
    exact ((termQE_trap (ErrKind.allowedTerm_iff.1 (termQE_allowedTerm hq))).1 hq).elim

/-- **A store into an owned cell under `termQE`**: owning the cell excludes its only failure,
`ub`, so it admits none. -/
theorem store_term (l : Nat × Nat) (x w : Nat) (tp : QA) (D : DivPost Unit) :
    LTriple memL (memOp memL LErr.mem (.store l w) : SemM LErr TS Unit Unit)
      (fun _ _ _ => cellPt l Perm.full x) (fun _ _ _ _ => cellPt l Perm.full w)
      (termQE LErr.kind tp) D :=
  (LTriple.memOpTerm (L := memL) (ι := LErr.mem) (κ := LErr.kind) (D := D)
    (store_localG l x w) (fun _ _ _ => True) (fun _ _ _ _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) LErr.kind_mem
    (fun _ he => he.elim) (fun _ he => he.elim)).conseq
    (fun _ _ _ _ h => ⟨trivial, h⟩) (fun _ _ _ _ _ h => h.2) (fun _ _ _ _ h => h)

/-! ## A counted loop, terminating -/

/-- **The counted loop under `termQE` through `lvcgen`**: the invariant and the measure of
`loop_total_lvcgen`, the store through `store_fr`. -/
theorem loop_term_lvcgen (l : Nat × Nat) (k : Nat) (tp : QA) :
    LTriple memL (iter (countdown l) k) (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) (termQE LErr.kind tp) DivPost.total := by
  lvcgen invariants [fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r, fun k => k]

/-- **Termination with every outcome but a trap bad** (`LTriple.terminatesTerm`): from a state
whose memory owns the cell, every run of the call ends at every oracle, in no `ub` and no exhausted
memory; an exit or a memory trap is not bad. -/
example (l : Nat × Nat) (s₀ : TS) (tp : QA)
    (h₀ : Wf (memL.get s₀) ∧ own (fun r => ∃ v, cellPt l Perm.full v r) (memL.get s₀)) :
    Terminates (cdF l) (fun e => (LErr.kind e).allowedTerm = false) (.call () [], s₀) :=
  LTriple.terminatesTerm (cdF_noDiv l) (cdF_eq l ▸ loop_term_lvcgen l 3 tp) (fun _ => h₀)
    fun _ => id

/-- The same with the exhausted memory alone bad. -/
example (l : Nat × Nat) (s₀ : TS) (tp : QA)
    (h₀ : Wf (memL.get s₀) ∧ own (fun r => ∃ v, cellPt l Perm.full v r) (memL.get s₀)) :
    Terminates (cdF l) (· = .mem .oom) (.call () [], s₀) :=
  LTriple.terminatesTerm (cdF_noDiv l) (cdF_eq l ▸ loop_term_lvcgen l 3 tp) (fun _ => h₀)
    fun _ he => by subst he; rfl

/-- A termination proof is a safety proof: the loop's triple under `kindQE`. -/
example (l : Nat × Nat) (k : Nat) (tp : QA) :
    LTriple memL (iter (countdown l) k) (fun _ _ _ r => ∃ v, cellPt l Perm.full v r)
      (fun _ _ _ _ r => ∃ v, cellPt l Perm.full v r) (kindQE LErr.kind tp) DivPost.total :=
  (loop_term_lvcgen l k tp).kindQE_of_termQE

/-! ## An allocating loop -/

/-- One round of a loop that allocates a block at every round and never stops. -/
def allocRound (_ : Unit) : SemM LErr TS Unit (Unit ⊕ Unit) :=
  memOp memL LErr.mem (.alloc 1) >>= fun _ => pure (.inl ())

/-- From the memory of capacity one, the loop's second round runs out of blocks. -/
theorem allocLoop_run (o : Orc) :
    ∃ s', (iter allocRound () : SemM LErr TS Unit Unit).run o s0 =
      .ret [] (.error (.mem .oom), s') := by
  have h₁ : ∀ s : TS, s.mem.next = 1 → s.mem.cap = 1 →
      (iter allocRound () : SemM LErr TS Unit Unit).run o s = .ret [] (.error (.mem .oom), s) := by
    intro s hn hc
    rw [iter_unfold]
    simp [allocRound, SemM.run_bind, run_memOp, MemModel.run, TOp.run, memL, hn, hc]
  rw [iter_unfold]
  simp [allocRound, SemM.run_bind, run_memOp, MemModel.run, TOp.run, memL, s0]
  exact ⟨_, h₁ _ rfl rfl⟩

/-- **No triple under `termQE` proves the allocating loop** from the memory of capacity one, at
any postcondition and divergence postcondition: the run ends in an exhausted memory, which
`termQE` excludes (`no_badTerm`). Under `kindQE` the same end is accepted. -/
theorem allocLoop_no_term (Q : Unit → SAssn Nat (Nat × Nat) Nat Nat TS Unit) (tp : QA)
    (D : DivPost Unit) :
    ¬ LTriple memL (iter allocRound ()) (fun _ s _ => fun r => s = s0 ∧ MProp.emp r) Q
      (termQE LErr.kind tp) D := by
  intro ht
  obtain ⟨s', hrun⟩ := allocLoop_run Orc.zero
  have hpre : Wf (memL.get s0) ∧ own (fun r => s0 = s0 ∧ MProp.emp r) (memL.get s0) :=
    ⟨fun _ _ => rfl, ⟨Res.emp, view (memL.get s0), (Res.Join.emp_left_iff.2 rfl).comm, rfl, rfl⟩⟩
  exact absurd (no_badTerm ht (h := []) hpre hrun) (by decide)

/-- The same at the memory's kind (`no_badTerm_mem`): the run ends in the memory's own error,
`oom`, which is no trap. -/
example (Q : Unit → SAssn Nat (Nat × Nat) Nat Nat TS Unit) (tp : QA) (D : DivPost Unit)
    (ht : LTriple memL (iter allocRound ()) (fun _ s _ => fun r => s = s0 ∧ MProp.emp r) Q
      (termQE LErr.kind tp) D) : False := by
  obtain ⟨s', hrun⟩ := allocLoop_run Orc.zero
  exact absurd (no_badTerm_mem (ι := LErr.mem) ht LErr.kind_mem (h := [])
    ⟨fun _ _ => rfl, ⟨Res.emp, view (memL.get s0), (Res.Join.emp_left_iff.2 rfl).comm, rfl, rfl⟩⟩
    hrun) (by decide)

end FVM.Tests.Core.Memory.ProgTerm
