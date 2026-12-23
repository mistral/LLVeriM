import FVM.Core.Memory.Thread

/-!
# Tests for `FVM.Core.Memory.Thread`

A toy memory of histories (one list of messages per location, newest first), accessed by a
thread whose state is an id and an event count. A write records the writer's id and count in its
message; every access counts one event. The thread state lives in the language state (`St.th`,
the lens `LT`), beside the memory (`St.mem`, the lens `L`), and each request carries it (`COp`,
answered with the new thread state).

* the instance is lawful and read-deterministic, and its global part never moves (`glob_kept`);
* the threaded access rule `LTriple.memOpT` on a write, from a `LocalG` per thread state
  (`write_localG`, `write_triple`);
* threaded accesses are unknown code (`ViaRun.memOpT`, `write_then_read_via`); code built from
  accesses that grow the thread state keeps a fact on the thread id (`ViaRunOk.keepsT`,
  `access_keeps_tid`); threaded code keeps a joint invariant of memory and thread state, every
  message of the thread older than its count (`ViaRunT.keepsJ`, `write_then_read_keeps_closed`),
  with a bare read that keeps it at every thread state (`ViaRunOk.op` at `KeepsJAll`,
  `keepsJAll_read`, `bare_read_write_keeps_closed`);
* the other steps: a step on another field (`tick`, blind to the memory, leaving the thread state
  alone) is a `ThreadOk.pres` and a `ViaRunT.pres` piece (`tick_access_keeps_tid`,
  `tick_write_keeps_closed`); a settled read of the global part is a `ViaRunOk.settled` piece of
  both (`settled_write_keeps_tid`, `settled_write_keeps_closed`).
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Memory.Thread

open FVM FVM.SemM FVM.Memory MemModel MProp

/-! ## The toy -/

/-- A message: the value, the writer's id and the writer's event count. -/
structure Msg where
  val : Nat
  tid : Nat
  cnt : Nat
  deriving DecidableEq

/-- The thread state: its id and its event count. -/
structure TS where
  tid : Nat
  cnt : Nat
  deriving DecidableEq

/-- The thread's next state: one more event. -/
def TS.next (t : TS) : TS := ⟨t.tid, t.cnt + 1⟩

/-- The shared state: a history per location, newest first. -/
structure SC where
  mem : Nat → List Msg

/-- Replace one location's history. -/
def upd (m : Nat → List Msg) (x : Nat) (h : List Msg) : Nat → List Msg :=
  fun y => if y = x then h else m y

/-- The newest value of a history (`0` when empty). -/
def top : List Msg → Nat
  | [] => 0
  | g :: _ => g.val

/-- The operations, each carrying the running thread's state and answering the new one. -/
inductive COp : Type → Type where
  | read (t : TS) (x : Nat) : COp (Nat × TS)
  | write (t : TS) (x v : Nat) : COp (Unit × TS)

/-- The message the write of `v` by a thread at state `t` records. -/
def msgOf (t : TS) (v : Nat) : Msg := ⟨v, t.tid, t.cnt⟩

/-- The handler: a read answers the newest value, a write appends the writer's message; both
count one event. -/
def runC : {γ : Type} → COp γ → SC → Except Unit (γ × SC)
  | _, .read t x, m => .ok ((top (m.mem x), t.next), m)
  | _, .write t x v, m => .ok (((), t.next), ⟨upd m.mem x (msgOf t v :: m.mem x)⟩)

/-- The footprint: the accessed location (a write reads it too: the new history extends it). -/
def fpC : {γ : Type} → COp γ → SC → Footprint Nat Nat
  | _, .read _ x, _ => ⟨(· = x), fun _ => False, fun _ => False, fun _ => False⟩
  | _, .write _ x _, _ => ⟨(· = x), (· = x), fun _ => False, fun _ => False⟩

instance memModel : MemModel SC Nat Nat (List Msg) Unit Unit COp Unit where
  blkOf := id
  run := runC
  init := ⟨fun _ => []⟩
  cell? m x := some (m.mem x)
  info? _ _ := none
  glob _ := ()
  fp := fpC
  Wf _ := True
  GRel _ _ := True
  kind _ := .unsupported

instance lawful : LawfulMemModel SC where
  wf_init := trivial
  wf_run _ _ _ _ _ _ := trivial
  unchanged o m m' v y _ h hy _ := by
    cases o with
    | read t x => cases h; rfl
    | write t x w =>
      cases h
      have : y ≠ x := hy
      simp [cell?, upd, this]
  unchangedRec _ _ _ _ _ _ _ _ h := by cases h
  glob_rel _ _ _ _ _ _ := trivial
  grel_refl _ := trivial
  grel_trans _ _ _ _ _ := trivial

instance readDet : ReadDetMemModel SC where
  readDet o m₁ m₂ _ _ _ hr _ := by
    cases o with
    | read t x =>
      have h : m₁.mem x = m₂.mem x := Option.some.inj (hr x rfl)
      refine ⟨rfl, ?_⟩
      show OutcomeAgree _ m₁ m₂ (.ok ((top (m₁.mem x), t.next), m₁))
        (.ok ((top (m₂.mem x), t.next), m₂))
      rw [h]
      exact ⟨rfl, ⟨rfl, fun _ h => h.elim, fun _ h => h.elim, fun _ h₁ _ => by
        simp [cell?] at h₁, fun _ _ h => by simp [info?] at h⟩⟩
    | write t x w =>
      have h : m₁.mem x = m₂.mem x := Option.some.inj (hr x rfl)
      refine ⟨rfl, ⟨rfl, ⟨rfl, fun y hy => ?_, fun _ h => h.elim, fun _ h₁ _ => by
        simp [cell?] at h₁, fun _ _ h => by simp [info?] at h⟩⟩⟩
      have : y = x := hy
      subst this
      show some (upd m₁.mem y _ y) = some (upd m₂.mem y _ y)
      simp [upd, h]

/-- **The global part never moves**, so the observations of the context survive every step (the
thread state is not in it). -/
theorem glob_kept {γ : Type} {o : COp γ} {m m' : SC} {v : γ}
    (_h : run (μ := SC) o m = .ok (v, m')) : glob (μ := SC) m' = glob (μ := SC) m := rfl

#guard (match runC (.write ⟨1, 5⟩ 0 7) ⟨fun _ => []⟩ with
  | .ok ((_, t), m) => t == ⟨1, 6⟩ && m.mem 0 == [⟨7, 1, 5⟩] && m.mem 1 == []
  | .error _ => false)

#guard (match runC (.read ⟨2, 0⟩ 0) ⟨fun x => if x = 0 then [⟨9, 1, 5⟩] else []⟩ with
  | .ok ((v, t), _) => v == 9 && t == ⟨2, 1⟩
  | .error _ => false)

/-! ## The language state -/

/-- A language state: the shared memory, the thread state, another field. -/
structure St where
  mem : SC
  th : TS
  pc : Nat

/-- The lens onto the memory. -/
def L : Lens St SC :=
  ⟨St.mem, fun m s => { s with mem := m }, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The lens onto the thread state. -/
def LT : Lens St TS :=
  ⟨St.th, fun t s => { s with th := t }, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

theorem disjoint : LensDisjoint L LT := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The two lenses' writes commute (what `ViaRun.memOpT` asks). -/
theorem set_comm (m : SC) (t : TS) (s : St) : LT.set t (L.set m s) = L.set m (LT.set t s) := rfl

/-- A write by the running thread. -/
def write (x v : Nat) : SemM Unit St Unit Unit := memOpT L LT id (fun t => COp.write t x v)

/-- A read by the running thread. -/
def read (x : Nat) : SemM Unit St Unit Nat := memOpT L LT id (fun t => COp.read t x)

#guard (match (write 0 7 >>= fun _ => read 0).run Orc.zero ⟨⟨fun _ => []⟩, ⟨3, 0⟩, 0⟩ with
  | .ret _ (.ok v, s) => v == 7 && s.th == ⟨3, 2⟩ && s.mem.mem 0 == [⟨7, 3, 0⟩]
  | _ => false)

/-! ## The threaded access rule -/

/-- **The write's local spec at each thread state**: the owned history gains the message. -/
theorem write_localG (t : TS) (x v : Nat) (h : List Msg) :
    LocalG SC (COp.write t x v) (fun _ => True) (cellPt x Perm.full h)
      (fun r b => r.2 = t.next ∧ cellPt x Perm.full (msgOf t v :: h) b)
      (fun _ _ _ => True) (fun _ => False) := by
  apply LocalG.of_spec
  rintro m b c - - hj ⟨hl, hother, hrecs⟩
  have hx : m.mem x = h := Option.some.inj (Res.cell_of_join (μ := SC) hj hl)
  refine ⟨⟨fun k hk => by subst hk; rw [hl]; rfl, fun k hk => ⟨h, by subst hk; exact hl⟩,
    fun _ h => h.elim, fun _ h => h.elim⟩, ?_⟩
  have hrun : run (μ := SC) (COp.write t x v) m =
      .ok (((), t.next), ⟨upd m.mem x (msgOf t v :: m.mem x)⟩) := rfl
  rw [hrun]
  refine ⟨trivial, rfl, ?_, fun k hk => ?_, fun k => ?_⟩
  · rw [Res.after_cell_some hl]
    show some (Perm.full, upd m.mem x (msgOf t v :: m.mem x) x) = _
    simp [upd, hx]
  · exact Res.after_cell_none_some (hother k hk) rfl
  · exact Res.after_rec_none_none (hrecs k) rfl

/-- **The access through the rule**: from the owned history `h`, the write by the running thread
leaves the history `msgOf t v :: h` for the thread state `t` it read, and the thread state at
`t.next`. -/
theorem write_triple (x v : Nat) (h : List Msg)
    (QE : SEAssn Nat Nat (List Msg) Unit Unit St Unit) (D : DivPost Unit) :
    LTriple L (write x v)
      (fun _ _ _ r => True ∧ cellPt x Perm.full h r)
      (fun _ _ s _ r => ∃ t, True ∧ (LT.get s = t.next ∧ cellPt x Perm.full (msgOf t v :: h) r))
      QE D :=
  LTriple.memOpT disjoint (fun t => write_localG t x v h) (fun _ _ _ => True)
    (fun _ _ _ _ _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ hf => hf.elim)

/-! ## Unknown code -/

/-- A write then a read by the running thread is unknown code. -/
theorem write_then_read_via (x v : Nat) :
    ViaRun L id (write x v >>= fun _ => read x) :=
  .bind _ _ (ViaRun.memOpT disjoint set_comm _) fun _ => ViaRun.memOpT disjoint set_comm _

/-- Both families grow the thread state: same id, larger count. -/
def TS.le (t t' : TS) : Prop := t.tid = t'.tid ∧ t.cnt ≤ t'.cnt

theorem grows_write (x v : Nat) : Grows (μ := SC) TS.le (fun t => COp.write t x v) := by
  intro t m m' r _ h
  cases h
  exact ⟨rfl, Nat.le_succ _⟩

theorem grows_read (x : Nat) : Grows (μ := SC) TS.le (fun t => COp.read t x) := by
  intro t m m' r _ h
  cases h
  exact ⟨rfl, Nat.le_succ _⟩

/-- **Code whose accesses grow the thread state keeps a fact growth keeps** (`ViaRunOk.keepsT`):
the thread's id, through a write then a read. -/
theorem access_keeps_tid (x v k : Nat) :
    Triple (write x v >>= fun _ => read x)
      (fun _ s _ => Wf (L.get s) ∧ True ∧ (LT.get s).tid = k)
      (fun _ _ s _ => Wf (L.get s) ∧ True ∧ (LT.get s).tid = k)
      (fun _ s _ => Wf (L.get s) ∧ True ∧ (LT.get s).tid = k, fun _ => True) :=
  ViaRunOk.keepsT disjoint
    (.bind _ _ (.other _ (.access _ (grows_write x v))) fun _ =>
      .other _ (.access _ (grows_read x)))
    (fun _ => True) (fun _ _ h _ => h) (fun t => t.tid = k) (fun _ _ h hle => hle.1 ▸ h)
    (fun _ => True) (fun _ _ _ _ _ => admissible_const_true)

/-- **The joint invariant**: every message the thread wrote is older than its count. -/
def Closed (m : SC) (t : TS) : Prop := ∀ x g, g ∈ m.mem x → g.tid = t.tid → g.cnt < t.cnt

theorem keepsJ_write (x v : Nat) : KeepsJ Closed (fun t => COp.write t x v) := by
  intro t m m' r _ hj h
  cases h
  intro y g hg ht
  show g.cnt < t.cnt + 1
  simp only [upd] at hg
  split at hg
  · rcases List.mem_cons.mp hg with rfl | hg
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hj _ g (by subst_vars; exact hg) ht)
  · exact Nat.lt_succ_of_lt (hj y g hg ht)

theorem keepsJ_read (x : Nat) : KeepsJ Closed (fun t => COp.read t x) := by
  intro t m m' r _ hj h
  cases h
  exact fun y g hg ht => Nat.lt_succ_of_lt (hj y g hg ht)

/-- **Threaded code keeps the joint invariant** (`ViaRunT.keepsJ`): a write then a read. -/
theorem write_then_read_keeps_closed (x v : Nat) :
    Triple (write x v >>= fun _ => read x)
      (fun _ s _ => Wf (L.get s) ∧ True ∧ Closed (L.get s) (LT.get s))
      (fun _ _ s _ => Wf (L.get s) ∧ True ∧ Closed (L.get s) (LT.get s))
      (fun _ s _ => Wf (L.get s) ∧ True ∧ Closed (L.get s) (LT.get s), fun _ => True) :=
  ViaRunT.keepsJ disjoint
    (.bind _ _ (.access _ (keepsJ_write x v)) fun _ => .access _ (keepsJ_read x))
    (fun _ => True) (fun _ _ h _ => h) (fun _ => True) (fun _ _ _ _ _ => admissible_const_true)

/-- A bare read at a fixed thread state leaves the shared state alone, so it keeps the joint
invariant at every thread state (`KeepsJAll`); a bare write at another thread state would not
(it records that state's count). -/
theorem keepsJAll_read (t₀ : TS) (x : Nat) : KeepsJAll Closed (COp.read t₀ x) := by
  intro t m m' r _ hj h
  cases h
  exact hj

/-- **A bare request under `ViaRunT.keepsJ`** (`ViaRunOk.op` at `KeepsJAll`): a bare read, then a
threaded write, keep the joint invariant. -/
theorem bare_read_write_keeps_closed (t₀ : TS) (x v : Nat) :
    Triple (memOp L id (COp.read t₀ x) >>= fun _ => write x v)
      (fun _ s _ => Wf (L.get s) ∧ True ∧ Closed (L.get s) (LT.get s))
      (fun _ _ s _ => Wf (L.get s) ∧ True ∧ Closed (L.get s) (LT.get s))
      (fun _ s _ => Wf (L.get s) ∧ True ∧ Closed (L.get s) (LT.get s), fun _ => True) :=
  ViaRunT.keepsJ disjoint
    (.bind _ _ (.op _ (keepsJAll_read t₀ x)) fun _ => .access _ (keepsJ_write x v))
    (fun _ => True) (fun _ _ h _ => h) (fun _ => True) (fun _ _ _ _ _ => admissible_const_true)

/-! ## The other steps: a blind step, a settled read -/

/-- A step on another field: the program counter counts up. -/
def tick : SemM Unit St Unit Unit :=
  fun _ => ExceptT.mk fun s => T.ret [] (.ok (), { s with pc := s.pc + 1 })

theorem tick_blind : MemBlind L tick := by
  intro o s m l r s' h
  cases h
  rfl

theorem tick_thPres : ThPres LT tick := by
  intro o s l r s' h
  cases h
  rfl

theorem tick_noDiv : ∀ o s t, tick.run o s ≠ .div t := by
  intro o s t h
  cases h

/-- **A blind step under `ViaRunOk.keepsT`** (`ThreadOk.pres`): a tick, a write, a read keep the
thread's id. -/
theorem tick_access_keeps_tid (x v k : Nat) :
    Triple (tick >>= fun _ => write x v >>= fun _ => read x)
      (fun _ s _ => Wf (L.get s) ∧ True ∧ (LT.get s).tid = k)
      (fun _ _ s _ => Wf (L.get s) ∧ True ∧ (LT.get s).tid = k)
      (fun _ s _ => Wf (L.get s) ∧ True ∧ (LT.get s).tid = k, fun _ => True) :=
  ViaRunOk.keepsT disjoint
    (.bind _ _ (.other _ (.pres _ tick_blind tick_thPres tick_noDiv)) fun _ =>
      .bind _ _ (.other _ (.access _ (grows_write x v))) fun _ =>
        .other _ (.access _ (grows_read x)))
    (fun _ => True) (fun _ _ h _ => h) (fun t => t.tid = k) (fun _ _ h hle => hle.1 ▸ h)
    (fun _ => True) (fun _ _ _ _ _ => admissible_const_true)

/-- **A blind step under `ViaRunT.keepsJ`** (`ViaRunT.pres`): a tick, a write, a read keep the
joint invariant. -/
theorem tick_write_keeps_closed (x v : Nat) :
    Triple (tick >>= fun _ => write x v >>= fun _ => read x)
      (fun _ s _ => Wf (L.get s) ∧ True ∧ Closed (L.get s) (LT.get s))
      (fun _ _ s _ => Wf (L.get s) ∧ True ∧ Closed (L.get s) (LT.get s))
      (fun _ s _ => Wf (L.get s) ∧ True ∧ Closed (L.get s) (LT.get s), fun _ => True) :=
  ViaRunT.keepsJ disjoint
    (.bind _ _ (.pres _ tick_blind tick_thPres tick_noDiv) fun _ =>
      .bind _ _ (.access _ (keepsJ_write x v)) fun _ => .access _ (keepsJ_read x))
    (fun _ => True) (fun _ _ h _ => h) (fun _ => True) (fun _ _ _ _ _ => admissible_const_true)

/-- A settled read: the location to write, a constant of the global part. -/
def readLoc (x : Nat) : SemM Unit St Unit Nat := readSettled L (fun _ : Unit => some x) ()

/-- **A settled read under `ViaRunOk.keepsT`** (`ViaRunOk.settled`). -/
theorem settled_write_keeps_tid (x v k : Nat) :
    Triple (readLoc x >>= fun y => write y v)
      (fun _ s _ => Wf (L.get s) ∧ True ∧ (LT.get s).tid = k)
      (fun _ _ s _ => Wf (L.get s) ∧ True ∧ (LT.get s).tid = k)
      (fun _ s _ => Wf (L.get s) ∧ True ∧ (LT.get s).tid = k, fun _ => True) :=
  ViaRunOk.keepsT disjoint
    (.bind _ _ (.settled _ _ (settled_const (μ := SC) (some x))) fun y =>
      .other _ (.access _ (grows_write y v)))
    (fun _ => True) (fun _ _ h _ => h) (fun t => t.tid = k) (fun _ _ h hle => hle.1 ▸ h)
    (fun _ => True) (fun _ _ _ _ _ => admissible_const_true)

/-- **A settled read under `ViaRunT.keepsJ`** (`ViaRunOk.settled`). -/
theorem settled_write_keeps_closed (x v : Nat) :
    Triple (readLoc x >>= fun y => write y v)
      (fun _ s _ => Wf (L.get s) ∧ True ∧ Closed (L.get s) (LT.get s))
      (fun _ _ s _ => Wf (L.get s) ∧ True ∧ Closed (L.get s) (LT.get s))
      (fun _ s _ => Wf (L.get s) ∧ True ∧ Closed (L.get s) (LT.get s), fun _ => True) :=
  ViaRunT.keepsJ disjoint
    (.bind _ _ (.settled _ _ (settled_const (μ := SC) (some x))) fun y =>
      .access _ (keepsJ_write y v))
    (fun _ => True) (fun _ _ h _ => h) (fun _ => True) (fun _ _ _ _ _ => admissible_const_true)

end FVM.Tests.Core.Memory.Thread
