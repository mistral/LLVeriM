import FVM.Libraries.SyncObjects.QueueLogic
import FVM.Core.Memory.Bridge

/-!
# The wait queue's triples on a toy (`FVM/Libraries/SyncObjects/QueueLogic.lean`)

A memory model of its own (`QM`): a natural number in a cell at every address, no record, and the
queues, keyed by address, as the global part, never owned; one request, a load (`QOp`). It is
lawful (`lawful`), and its load has a guarded local specification (`load_localG`). A thread's
state is the memory beside the oracle counters (`St`, the lens `L`, which ignores the counters).

The queue operations (`Q`) read and replace the queues in the memory without a request, the ghost
update does nothing, and the wait's read is a load of the word's cell, the word being the cell's
value (`wordPt`). They do what the library asks (`spec`, `loadSpec`), so the library's triples
hold of the toy (`triple_wait_toy`, `triple_resume_toy`, `triple_notify_toy`) under any
parameters, and a client reads the queues' transitions off them (`wait_blocks_step`,
`leave_timed_step`).
-/

open FVM.SyncObjects

namespace FVM.Tests.SyncObjects.QueueLogic

open Lean.Order Std.WP
open FVM FVM.Memory FVM.Concurrency MProp MemModel
open FVM.Memory.WeakModels (C11Ord)

/-! ## The memory: cells and queues -/

/-- The shared memory: a natural number at every address, and the queues, keyed by address. -/
structure QM where
  /-- the cells -/
  cells : Nat → Nat
  /-- the queues -/
  qs : QueueState Nat

/-- The one request: a load. -/
inductive QOp : Type → Type where
  /-- read the cell at `a` -/
  | load (a : Nat) : QOp Nat

/-- The handler: a load answers the cell's value. -/
def QOp.run : {β : Type} → QOp β → QM → Except Unit (β × QM)
  | _, .load a, m => .ok (m.cells a, m)

/-- The footprint: a load reads its cell. -/
def QOp.fp : {β : Type} → QOp β → QM → Footprint Nat Nat
  | _, .load a, _ => ⟨(· = a), fun _ => False, fun _ => False, fun _ => False⟩

/-- **The memory model**: a cell at every address, no record, the queues the global part, which
the rely lets move. -/
instance memModel : MemModel QM Nat Nat Nat Unit (QueueState Nat) QOp Unit where
  blkOf := id
  run := QOp.run
  init := ⟨fun _ => 0, QueueState.empty⟩
  cell? m a := some (m.cells a)
  info? _ _ := none
  glob m := m.qs
  fp := QOp.fp
  Wf _ := True
  GRel _ _ := True
  kind _ := .unsupported

instance lawful : LawfulMemModel QM where
  wf_init := trivial
  wf_run _ _ _ _ _ _ := trivial
  unchanged o _ _ _ _ _ h _ _ := by cases o; cases h; rfl
  unchangedRec o _ _ _ _ _ h _ _ := by cases o; cases h; rfl
  glob_rel _ _ _ _ _ _ := trivial
  grel_refl _ := trivial
  grel_trans _ _ _ _ _ := trivial

/-- **A load**: any permission on the cell; the answer is its value; nothing changes. -/
theorem load_localG (a : Nat) (p : Perm) (x : Nat) :
    LocalG QM (.load a) (fun _ => True) (cellPt a p x) (fun v b => v = x ∧ cellPt a p x b)
      (fun _ g g' => g' = g) (fun _ => False) := by
  apply LocalG.of_spec
  rintro m b c - - hj hpre
  have hx : cell? m a = some x := Res.cell_of_join hj hpre.1
  refine ⟨⟨fun k hk => by rw [show k = a from hk, hpre.1]; rfl, fun _ h => h.elim,
    fun _ h => h.elim, fun _ h => h.elim⟩, ?_⟩
  have hrun : MemModel.run (μ := QM) (QOp.load a) m = .ok (x, m) := by
    have : m.cells a = x := Option.some.inj hx
    show QOp.run _ _ = _
    rw [QOp.run, this]
  rw [hrun]
  exact ⟨rfl, rfl, by rw [Res.after_self hj]; exact hpre⟩

/-! ## The language state and the queue operations -/

/-- A thread's state: the shared memory and the oracle counters. -/
structure St where
  /-- the shared memory -/
  mem : QM
  /-- the oracle counters -/
  ticks : Ticks := {}

instance : HasTicks St where
  ticks s := s.ticks
  setTicks s t := { s with ticks := t }
  ticks_setTicks _ _ := rfl
  setTicks_ticks _ := rfl
  setTicks_setTicks _ _ _ := rfl

/-- The shared memory in a thread's state. -/
def L : Lens St QM :=
  ⟨St.mem, fun m s => { s with mem := m }, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

abbrev M := SemM Unit St Nat
abbrev MP := MProp Nat Nat Nat Unit
abbrev SA := SAssn Nat Nat Nat Unit St Nat
abbrev SE := SEAssn Nat Nat Nat Unit Unit St Nat

/-- **The queue operations**: the queues read and replaced in the memory without a request, keyed
by address; no ghost update; the wait's read a load of the word's cell, the word its value. -/
def Q : QueueOps Unit St Nat QM Nat Nat where
  key := id
  get := do return (← get).mem.qs
  set qs := modify fun s => { s with mem := { s.mem with qs := qs } }
  stateAt := QM.qs
  ghost _ := pure ()
  load w q _ _ := do return BitVec.ofNat w (← memOp L id (QOp.load q))

/-- The `w`-bit word at `q` holding `v`, at permission `p`: its cell holding `v`'s value. -/
def wordPt (w q : Nat) (p : Perm) (v : BitVec w) : MP := cellPt q p v.toNat

/-! ## What the library asks of the instance -/

/-- **A step that runs as a function of the state and keeps the cells**: from the precondition to
the postcondition at its answer and its new state. -/
theorem triple_det {α : Type} {x : M α} (f : St → α) (g : St → St)
    (hrun : ∀ o s, x.run o s = .ret [] (.ok (f s), g s))
    (hc : ∀ s, (g s).mem.cells = s.mem.cells) {P : SA} {Q' : α → SA} {QE : SE}
    {D : DivPost Nat} (h : ∀ o s hi r, P o s hi r → Q' (f s) o (g s) hi r) :
    LTriple L x P Q' QE D := by
  intro R
  refine ⟨fun o s hi ⟨_, hown⟩ => ?_⟩
  rw [SemM.wp_eq, hrun]
  refine ⟨trivial, ?_⟩
  have hv : view (μ := QM) (L.get (g s)) = view (μ := QM) (L.get s) := by
    show (⟨Frag.view fun a => some ((g s).mem.cells a), Frag.view fun _ => none⟩ :
        Res Nat Nat Nat Unit) =
      ⟨Frag.view fun a => some (s.mem.cells a), Frag.view fun _ => none⟩
    rw [hc]
  obtain ⟨b, c, hj, hb⟩ := hown
  refine ⟨b, c, ?_, ?_⟩
  · unfold InView
    rw [hv]
    exact hj
  · rw [List.append_nil]
    exact sep_mono (h o s hi) _ hb

/-- **The queue operations do what the library asks**, keeping the fact `True`. -/
theorem spec (QE : SE) (D : DivPost Nat) : QueueOps.Spec L Q (fun _ => True) QE D where
  get _ _ := triple_det (fun s => s.mem.qs) id (fun _ _ => rfl) (fun _ => rfl)
    fun _ _ _ _ ⟨hg, hq, hF⟩ => ⟨hq, hg, hq, hF⟩
  set _ qs' _ := triple_det (fun _ => ()) (fun s => { s with mem := { s.mem with qs := qs' } })
    (fun _ _ => rfl) (fun _ => rfl) fun _ _ _ _ ⟨hg, _, hF⟩ => ⟨hg, rfl, hF⟩
  ghost _ _ _ := LTriple.ret fun _ _ _ _ h => h

/-- **The wait's read does what the library asks**: a load of the word's cell, owned at any
permission, returns the word, and keeps the queues. -/
theorem loadSpec (w q : Nat) (o : C11Ord) (x : BitVec w) (QE : SE) (D : DivPost Nat) :
    QueueOps.LoadSpec L Q w q o x (wordPt w q) (fun _ => True) QE D := by
  intro p v qs F
  show LTriple L (memOp L id (QOp.load q) >>= fun n => pure (BitVec.ofNat w n)) _ _ _ _
  have h := (LTriple.memOp (L := L) (ι := id) (E := Nat) (D := D) (QE := fun _ _ _ _ => False)
    (load_localG q p v.toNat) (fun _ s _ => s.mem.qs = qs) (fun _ _ s _ => s.mem.qs = qs)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h hg => hg.trans h) (fun _ h => h.elim)).frame F
  have h' : LTriple L (memOp L id (QOp.load q) : M Nat)
      (fun _ s _ r => True ∧ s.mem.qs = qs ∧ (wordPt w q p v ∗ F) r)
      (fun n _ s _ r => n = v.toNat ∧ s.mem.qs = qs ∧ (wordPt w q p v ∗ F) r) QE D := by
    refine h.conseq ?_ ?_ ?_
    · rintro _ _ _ _ ⟨-, hq, hr⟩
      rw [sep_comm] at hr
      exact SepTactic.sep_pure.2 ⟨hq, hr⟩
    · intro n _ _ _ _ hp
      obtain ⟨hq, hp⟩ := SepTactic.sep_pure.1 hp
      obtain ⟨hn, hp⟩ := SepTactic.sep_pure.1 hp
      rw [sep_comm] at hp
      exact ⟨hn, hq, hp⟩
    · rintro _ _ _ _ ⟨_, _, _, _, h⟩
      exact h.elim
  refine LTriple.bind_ret h' fun n _ _ _ _ ⟨hn, hq, hp⟩ => ⟨?_, trivial, hq, hp⟩
  subst hn
  exact BitVec.eq_of_toNat_eq (by simp)

/-! ## The library's triples on the toy -/

variable {QE : SE} {D : DivPost Nat}

/-- **A wait's first step on the toy**, by the library's triple. -/
theorem triple_wait_toy (pr : QueueParams) (i : Tid) (w q : Nat) (o : C11Ord) (x : BitVec w)
    (timed : Bool) (resume : Unit) (nx : WaitEnd → Unit) (p : Perm) (v : BitVec w)
    (qs : QueueState Nat) (F : MP) :
    LTriple L (WaitQueue.wait Q pr i w q o x timed resume fun e => pure (.cont (nx e)) :
        M (Next St QM Unit Nat))
      (fun _ s _ r => True ∧ s.mem.qs = qs ∧ (wordPt w q p v ∗ F) r)
      (fun n _ s _ r => True ∧ (wordPt w q p v ∗ F) r ∧
        ((v ≠ x ∧ n = .cont (nx .notEqual) ∧ s.mem.qs = qs) ∨
          (v = x ∧ n = .block (.cond (WaitQueue.wakeCond Q pr i timed) resume) ∧
            s.mem.qs = qs.enq q i timed))) QE D :=
  WaitQueue.triple_waitF (spec QE D) (loadSpec w q o x QE D) i timed resume nx p v qs F

/-- **A wait's second step on the toy**, by the library's triple. -/
theorem triple_resume_toy (pr : QueueParams) (i : Tid) (q : Nat) (timed : Bool) (retry : Unit)
    (nx : WaitEnd → Unit) (qs : QueueState Nat) (F : MP) :
    LTriple L (WaitQueue.resume Q pr i q timed retry fun e => pure (.cont (nx e)) :
        M (Next St QM Unit Nat))
      (fun _ s _ r => True ∧ s.mem.qs = qs ∧ F r)
      (fun n _ s _ r => True ∧ F r ∧
        ((i ∈ qs.woken ∧ n = .cont (nx .woken) ∧ s.mem.qs = qs.unwake i) ∨
          (i ∉ qs.woken ∧ (timed || pr.spurious) = true ∧ n = .cont (nx .left) ∧
            s.mem.qs = qs.leave q i) ∨
          (i ∉ qs.woken ∧ (timed || pr.spurious) = false ∧
            n = .block (.cond (WaitQueue.wakeCond Q pr i timed) retry) ∧ s.mem.qs = qs)))
      QE D :=
  WaitQueue.triple_resumeF (spec QE D) i q timed retry nx qs F

/-- **A notify on the toy**, by the library's triple: the toy's lens and fact ignore the
counters. -/
theorem triple_notify_toy (pr : QueueParams) (q : Nat) (n? : Option Nat) (qs : QueueState Nat)
    (F : MP) :
    LTriple L (WaitQueue.notify Q pr q n? : M Nat) (fun _ s _ r => True ∧ s.mem.qs = qs ∧ F r)
      (fun n _ s _ r => True ∧ F r ∧
        n = min (n?.getD (qs.waiters q).length) (qs.waiters q).length ∧
        QueueStep pr qs (.notify q (n?.getD (qs.waiters q).length) n) s.mem.qs) QE D :=
  WaitQueue.triple_notifyF (spec QE D) (fun _ _ => rfl) (fun _ _ => trivial) q n? qs F

/-- **The transition of a wait that blocks**: from an idle thread, the queues the wait's triple
leaves when the word holds the expected value are a step of the queues. -/
theorem wait_blocks_step (pr : QueueParams) {qs : QueueState Nat} {i : Tid} {q : Nat}
    {timed : Bool} (hi : qs.Idle i) {s : St} (hs : s.mem.qs = qs.enq q i timed) :
    QueueStep pr qs (.wait q i timed) s.mem.qs :=
  hs ▸ WaitQueue.wait_step hi

/-- **The transition of a leave**: a waiter whose timed wait is recorded as timed leaves the
queue, as the resume's triple leaves the queues in its second case. -/
theorem leave_timed_step (pr : QueueParams) {qs : QueueState Nat} {i : Tid} {q : Nat}
    (hw : i ∈ qs.waiters q) (ht : i ∈ qs.timed) {s : St} (hs : s.mem.qs = qs.leave q i) :
    QueueStep pr qs (.leave q i) s.mem.qs :=
  hs ▸ WaitQueue.leave_step hw (.inr ht)

end FVM.Tests.SyncObjects.QueueLogic
