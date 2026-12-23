import FVM.Tests.Core.Memory.Settled
import FVM.Core.Memory.ProgUnknown

/-!
# Tests for `FVM.Core.Memory.ProgUnknown`

A language state around the toy memory of `FVM.Tests.Core.Memory.Toy`: the record
`TS := {mem : TM, ticks : Ticks}` with the lens `memL` (laws by `rfl`) and the oracle counters as
`HasTicks`; errors injected into `LErr` (a memory error, or an exit). On it:

* a fact on the counters passes a request because `memL.set` keeps it (`memIndep_ticks`);
* unknown code (`ViaRun`): a read of an environment answer then a store (`read_then_store_via`),
  a loop that stores a counter into a cell (`loop_via`); the loop keeps the invariant and the
  capacity, a `GRel`-stable global fact (`loop_keeps_cap`, by `ViaRun.keeps`), and moves the
  global part only within the rely from its start (`ViaRun.rely`);
* unknown code whose other steps emit only `true` (`ViaRunOk`): a loop that emits `true` and
  stores keeps a safe history, so a diverging run's whole trace is safe (`beat_keeps_safe`, by
  `ViaRunOk.keepsI`), and moves the global part within the rely (`ViaRunOk.rely`);
* a settled read (`readSettled`): the capacity, read outside the handler then stored, is unknown
  code (`cap_store_via`, by `ViaRunOk.settled`) though the read is not blind to the memory
  (`readCap_not_blind`); it keeps the capacity (`cap_store_keeps`), and after any requests,
  whichever code issues them, the read answers the same (`readCap_steps`, by
  `readSettled_steps`);
* the edges of the definitions: `MemBlind` constrains only the runs that return (`divOnMem_blind`,
  `divOnMem_reads`: a diverging step whose events read the memory is blind), and `ViaRunOk.rely`
  admits other steps that read the memory outside the handler (`peekStore_ok`, `peek_not_blind`).

The program logic's triples on the same programs are in `FVM.Tests.Core.Memory.Prog`.
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Memory.ProgUnknown

open FVM FVM.SemM FVM.Memory FVM.Tests.Core.Memory.Toy MemModel

/-! ## A language state around the memory -/

/-- A toy language state: the memory and the oracle counters. -/
structure TS where
  mem : TM
  ticks : Ticks

/-- The counters of the toy language state. -/
instance : HasTicks TS where
  ticks := TS.ticks
  setTicks s t := { s with ticks := t }
  ticks_setTicks _ _ := rfl
  setTicks_ticks _ := rfl
  setTicks_setTicks _ _ _ := rfl

/-- **The lens onto the memory field**; the three laws hold by `rfl`. -/
def memL : Lens TS TM where
  get := TS.mem
  set m s := { s with mem := m }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The counters lie outside the memory. -/
theorem memL_setTicks (s : TS) (t : Ticks) : memL.get (HasTicks.setTicks s t) = memL.get s :=
  rfl

/-- Writing the counters and writing the memory commute (what `ViaRun.decode` asks). -/
theorem memL_setTicks_comm (s : TS) (m : TM) (t : Ticks) :
    HasTicks.setTicks (memL.set m s) t = memL.set m (HasTicks.setTicks s t) :=
  rfl

/-- **A fact on the other fields**: any fact on the oracles, the counters and the history passes a
request, since `memL.set` keeps the counters. -/
theorem memIndep_ticks {E : Type} (F : Orc → Ticks → List E → Prop) :
    MemIndep memL (fun o s h => F o s.ticks h) := fun _ _ _ _ h => h

/-- The toy language's outcomes: a memory error, or an exit. -/
inductive LErr where
  | mem (e : TErr)
  | exit (code : Nat)

/-- The toy language's classifier: memory errors by their kind; an exit is a defined stop. -/
def LErr.kind : LErr → ErrKind
  | .mem e => TErr.kind e
  | .exit _ => .trap

/-- The injection keeps the memory's kinds (what `LTriple.memOpK` asks). -/
theorem LErr.kind_mem (e : TErr) : LErr.kind (.mem e) = MemModel.kind (μ := TM) e := rfl

/-! ## Unknown code: an oracle read, a loop -/

/-- The read-then-store program is unknown code. -/
theorem read_then_store_via (l : Nat × Nat) :
    ViaRun memL LErr.mem (decode .env id >>= fun v => memOp memL LErr.mem (.store l v) :
      SemM LErr TS Unit Unit) :=
  .bind _ _ (ViaRun.decode memL_setTicks_comm .env id) fun _ => .op _

/-- One round of a loop: at `0`, stop; otherwise store the counter into `l` and go round with one
less. -/
def countdown (l : Nat × Nat) (k : Nat) : SemM LErr TS Unit (Nat ⊕ Unit) :=
  if k = 0 then pure (.inr ())
  else memOp memL LErr.mem (.store l k) >>= fun _ => pure (.inl (k - 1))

/-- The loop is unknown code. -/
theorem loop_via (l : Nat × Nat) (k : Nat) :
    ViaRun memL LErr.mem (iter (countdown l) k : SemM LErr TS Unit Unit) := by
  refine .iter _ (fun j => ?_) k
  unfold countdown
  split
  · exact .pure _
  · exact .bind _ _ (.op _) fun _ => .pure _

/-- **Unknown code keeps a `GRel`-stable global fact**: the loop keeps the capacity and the
invariant, through any number of rounds (partial correctness). -/
theorem loop_keeps_cap (l : Nat × Nat) (k c : Nat) :
    Triple (iter (countdown l) k : SemM LErr TS Unit Unit)
      (fun _ s _ => Wf s.mem ∧ (glob s.mem).2 = c) (fun _ _ s _ => Wf s.mem ∧ (glob s.mem).2 = c)
      (fun _ s _ => Wf s.mem ∧ (glob s.mem).2 = c, DivPost.partial) :=
  (loop_via l k).keeps (fun g => g.2 = c) (fun _ _ h hr => hr.2.trans h) _
    (fun _ => admissible_const_true)

/-! ## Unknown code whose other steps are safe -/

/-- The safe events: `true` only. -/
def Gt : Nat → Bool → Prop := fun _ e => e = true

/-- One round of a loop that emits `true`, then stores the counter into `l`. -/
def beat (l : Nat × Nat) (k : Nat) : SemM LErr TS Bool (Nat ⊕ Unit) :=
  if k = 0 then pure (.inr ())
  else emit true >>= fun _ =>
    memOp memL LErr.mem (.store l k) >>= fun _ => pure (.inl (k - 1))

/-- A history of `true`s only, read as membership. -/
theorem safeHist_Gt_iff (h : List Bool) : SafeHist Gt h ↔ ∀ e ∈ h, e = true := by
  constructor
  · intro hs e he
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
    exact hs n _ (List.getElem?_eq_getElem hn)
  · intro hs n e he
    exact hs e (List.mem_of_getElem? he)

/-- The other steps unknown code may take here: ending on every run, leaving the memory alone,
emitting only `true`. -/
abbrev SafeStep {α : Type} (y : SemM LErr TS Bool α) : Prop :=
  (∀ o s t, y.run o s ≠ .div t) ∧
    ∀ o s l r s', y.run o s = .ret l (r, s') → s'.mem = s.mem ∧ ∀ e ∈ l, e = true

/-- The loop is unknown code whose other steps are safe. -/
theorem beat_via (l : Nat × Nat) (k : Nat) :
    ViaRunOk memL LErr.mem (fun _ => True) SafeStep
      (iter (beat l) k : SemM LErr TS Bool Unit) := by
  refine .iter _ (fun j => ?_) k
  unfold beat
  split
  · exact .pure _
  · refine .bind _ _ (.other _ ⟨(fun _ _ _ h => by cases h), ?_⟩) fun _ =>
      .bind _ _ (.op _ trivial) fun _ => .pure _
    intro o s l' r s' h
    cases h
    exact ⟨rfl, by simp⟩

/-- **`keepsI` with trace safety**: the loop, as unknown code whose other steps emit only
`true`, keeps the invariant, the capacity and a safe history, and a diverging run's whole trace
is safe. -/
theorem beat_keeps_safe (l : Nat × Nat) (k c : Nat) :
    Triple (iter (beat l) k : SemM LErr TS Bool Unit)
      (fun _ s h => (Wf s.mem ∧ (glob s.mem).2 = c) ∧ SafeHist Gt h)
      (fun _ _ s h => (Wf s.mem ∧ (glob s.mem).2 = c) ∧ SafeHist Gt h)
      (fun _ s h => (Wf s.mem ∧ (glob s.mem).2 = c) ∧ SafeHist Gt h, DivPost.always Gt) := by
  refine (beat_via l k).keepsI _ _ _ (fun o _ => ⟨fun orc s h ⟨hk, hs⟩ => ?_⟩)
    (fun y ⟨hnd, hy⟩ => ⟨fun o s h ⟨hk, hs⟩ => ?_⟩) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ h ⟨_, hs⟩ => T.adm_always_prepend Gt h hs)
  · have hst : ∀ g g' : Nat × Nat, g.2 = c → MemModel.GRel (μ := TM) g g' → g'.2 = c :=
      fun _ _ h hr => hr.2.trans h
    have := (keeps_memOp (L := memL) (ι := LErr.mem) (E := Bool) (fun g : Nat × Nat => g.2 = c)
      hst (DivPost.always Gt) o).le_wp orc s h hk
    rw [wp_memOp] at this ⊢
    revert this
    cases MemModel.run o (memL.get s) with
    | ok vs => exact fun h' => ⟨h', hs⟩
    | error e => exact fun h' => ⟨h', hs⟩
  · rw [wp_eq]
    cases hrun : y.run o s with
    | div t => exact absurd hrun (hnd o s t)
    | ret l' p =>
      obtain ⟨res, s'⟩ := p
      obtain ⟨hm, hev⟩ := hy o s l' res s' hrun
      have hs' : SafeHist Gt (h ++ l') := by
        rw [safeHist_Gt_iff] at hs ⊢
        intro e he
        rcases List.mem_append.1 he with he | he
        · exact hs e he
        · exact hev e he
      cases res <;> exact ⟨by rw [hm]; exact hk, hs'⟩


/-! ## The rely -/

/-- **`ViaRun.rely`**: the loop moves the global part only as the rely allows, from its start:
`next` does not decrease, the capacity is fixed (partial correctness). -/
example (l : Nat × Nat) (k : Nat) (g₀ : Nat × Nat) :
    Triple (iter (countdown l) k : SemM LErr TS Unit Unit)
      (fun _ s _ => Wf s.mem ∧ glob s.mem = g₀)
      (fun _ _ s _ => Wf s.mem ∧ g₀.1 ≤ (glob s.mem).1 ∧ (glob s.mem).2 = g₀.2)
      (fun _ s _ => Wf s.mem ∧ g₀.1 ≤ (glob s.mem).1 ∧ (glob s.mem).2 = g₀.2, DivPost.partial) :=
  (loop_via l k).rely g₀ _ fun _ => admissible_const_true

/-- **`ViaRunOk.rely`**: the same for the loop that emits, as unknown code whose other steps
leave the memory alone and end on every run. -/
example (l : Nat × Nat) (k : Nat) (g₀ : Nat × Nat) :
    Triple (iter (beat l) k : SemM LErr TS Bool Unit)
      (fun _ s _ => Wf s.mem ∧ glob s.mem = g₀)
      (fun _ _ s _ => Wf s.mem ∧ g₀.1 ≤ (glob s.mem).1 ∧ (glob s.mem).2 = g₀.2)
      (fun _ s _ => Wf s.mem ∧ g₀.1 ≤ (glob s.mem).1 ∧ (glob s.mem).2 = g₀.2, DivPost.partial) :=
  (beat_via l k).rely (fun _ hy => ⟨fun o s l r s' h => (hy.2 o s l r s' h).1, hy.1⟩) g₀ _
    fun _ _ _ _ => admissible_const_true

/-! ## A settled read -/

/-- The capacity, read outside the handler; an exit where it is undefined (never, here). -/
def readCap : SemM LErr TS Unit Nat := readSettled memL (fun g : Nat × Nat => some g.2) (.exit 1)

/-- Read the capacity, then store it into `l`. -/
def capStore (l : Nat × Nat) : SemM LErr TS Unit Unit :=
  readCap >>= fun c => memOp memL LErr.mem (.store l c)

/-- **A settled read is unknown code** (`ViaRunOk.settled`). -/
theorem cap_store_via (l : Nat × Nat) : ViaRun memL LErr.mem (capStore l) :=
  .bind _ _ (.settled _ _ Settled.settled_cap) fun _ => .op _

/-- A language state with the toy memory of capacity 2. -/
def ts₀ : TS := ⟨Settled.m₀, {}⟩

/-- The same with the memory replaced by one of capacity 5. -/
def ts₅ : TS := memL.set ⟨fun _ => none, fun _ _ => 0, 0, 5⟩ ts₀

#guard (match readCap.run Orc.zero ts₀ with | .ret _ (.ok c, _) => c == 2 | _ => false)

/-- **The read is not blind to the memory**: replacing the memory changes its answer. So it is
unknown code through `ViaRunOk.settled`, not `ViaRun.pres`. -/
theorem readCap_not_blind : ¬ MemBlind memL readCap := by
  intro h
  have h₁ : readCap.run Orc.zero ts₀ = .ret [] (.ok 2, ts₀) := rfl
  have h₂ := h Orc.zero ts₀ ⟨fun _ => none, fun _ _ => 0, 0, 5⟩ [] (.ok 2) ts₀ h₁
  have h₃ : readCap.run Orc.zero ts₅ = .ret [] (.ok 5, ts₅) := rfl
  rw [show memL.set ⟨fun _ => none, fun _ _ => 0, 0, 5⟩ ts₀ = ts₅ from rfl, h₃] at h₂
  injection h₂ with _ h₂
  injection h₂ with h₂ _
  injection h₂ with h₂
  cases h₂

/-- **It keeps the invariant and the capacity** (`ViaRun.keeps`). -/
theorem cap_store_keeps (l : Nat × Nat) (c : Nat) :
    Triple (capStore l) (fun _ s _ => Wf s.mem ∧ (glob s.mem).2 = c)
      (fun _ _ s _ => Wf s.mem ∧ (glob s.mem).2 = c)
      (fun _ s _ => Wf s.mem ∧ (glob s.mem).2 = c, DivPost.partial) :=
  (cap_store_via l).keeps (fun g => g.2 = c) (fun _ _ h hr => hr.2.trans h) _
    fun _ => admissible_const_true

/-- **After any requests, whichever code issues them, the read answers the same**
(`readSettled_steps`). -/
theorem readCap_steps {s : TS} (hs : Steps Settled.m₀ s.mem) (o : Orc) :
    readCap.run o s = .ret [] (.ok 2, s) :=
  readSettled_steps (L := memL) (s := ts₀) Settled.settled_cap _ (fun _ _ => rfl) rfl hs o

/-- Two allocations later, the read answers the same (`readCap_steps`). -/
example : ∃ m : TM, m.next = 2 ∧ readCap.run Orc.zero ⟨m, {}⟩ = .ret [] (.ok 2, ⟨m, {}⟩) :=
  ⟨_, rfl, readCap_steps (s := ⟨_, {}⟩)
    (.step (TOp.alloc 1) (v := 0) rfl (.step (TOp.alloc 3) (v := 1) rfl (.refl _))) _⟩

/-! ## The edges of `MemBlind` and `ViaRunOk` -/

/-- A state with the memory's next block `0` and capacity `1`. -/
def s0 : TS := ⟨⟨fun _ => none, fun _ _ => 0, 0, 1⟩, {}⟩

/-- Another memory: next block `7`, capacity `9`. -/
def m1 : TM := ⟨fun _ => none, fun _ _ => 0, 7, 9⟩

/-- Diverges, emitting the memory's `next` field forever. -/
def divOnMem : SemM LErr TS Nat Unit :=
  fun _ => ExceptT.mk fun s => T.div (fun _ => some (memL.get s).next)

/-- **`MemBlind` constrains only the runs that return**: a step that never returns is blind... -/
theorem divOnMem_blind : MemBlind memL divOnMem := by
  intro o s m l r s' h
  cases h

/-- ... although its events depend on the memory. Hence `ViaRun.pres` also asks that the step end
on every run. -/
theorem divOnMem_reads :
    divOnMem.run Orc.zero s0 ≠ divOnMem.run Orc.zero (memL.set m1 s0) := by
  intro h
  injection h with h
  have := congrFun h 0
  simp [memL, s0, m1] at this

/-- Reads the memory's `next` field into the answer, outside the handler. -/
def peek : SemM LErr TS Nat Nat :=
  fun _ => ExceptT.mk fun s => T.ret [] (.ok (memL.get s).next, s)

theorem peek_not_blind : ¬ MemBlind memL peek := by
  intro h
  have h1 : peek.run Orc.zero s0 = .ret [] (.ok 0, s0) := rfl
  have h2 := h Orc.zero s0 m1 [] (.ok 0) s0 h1
  have h3 : peek.run Orc.zero (memL.set m1 s0) = .ret [] (.ok 7, memL.set m1 s0) := rfl
  rw [h3] at h2
  injection h2 with _ h2
  injection h2 with h2 _
  injection h2 with h2
  cases h2

/-- **`ViaRunOk` with the `Ok` that `ViaRunOk.rely` asks for admits a read outside the handler**:
`peek` leaves the memory alone and ends on every run, then its answer is stored. `ViaRunOk.rely`
holds of it; only `ViaRun` (blind other steps) excludes such a read. -/
theorem peekStore_ok (l : Nat × Nat) :
    ViaRunOk memL LErr.mem (fun _ => True)
      (fun y => MemPres memL y ∧ ∀ o s t, y.run o s ≠ .div t)
      (peek >>= fun v => memOp memL LErr.mem (.store l v)) :=
  .bind _ _ (.other _ ⟨fun _ _ _ _ _ h => by cases h; rfl, fun _ _ _ h => by cases h⟩)
    fun _ => .op _ trivial

example (l : Nat × Nat) (g₀ : Nat × Nat) :
    Triple (peek >>= fun v => memOp memL LErr.mem (.store l v))
      (fun _ s _ => Wf s.mem ∧ glob s.mem = g₀)
      (fun _ _ s _ => Wf s.mem ∧ g₀.1 ≤ (glob s.mem).1 ∧ (glob s.mem).2 = g₀.2)
      (fun _ s _ => Wf s.mem ∧ g₀.1 ≤ (glob s.mem).1 ∧ (glob s.mem).2 = g₀.2, DivPost.partial) :=
  (peekStore_ok l).rely (fun _ hy => hy) g₀ _ fun _ _ _ _ => admissible_const_true

end FVM.Tests.Core.Memory.ProgUnknown
