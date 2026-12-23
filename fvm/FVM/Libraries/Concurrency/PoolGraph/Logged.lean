import FVM.Core.Memory.Model

/-!
# The logging memory: what an operation did, as accesses

An execution graph over a memory needs, for every operation the handler runs, the memory accesses
it performed: reads with the value read, writes with the value written, read-modify-writes,
fences, each with the language's access mode. The handler knows them; nothing in `MemModel`
exposes them, and memory steps emit no event (docs: graph of a pool run, "The logging memory").

* `Access Loc V Md`: one access, with a mode `Md` that the language chooses (an ordering, a
  scope, and a read's source and a write's place in coherence, which the thread's oracle chooses
  where the memory leaves them open).
* `MemEvents`: the accesses of an operation, from its pre-state, answer and post-state;
  `LawfulMemEvents`: they stay inside the operation's footprint (`read_fp`, `write_fp`,
  `update_fp`), and they are determined by what the operation may read (`det`, under the
  hypotheses of read determinism), so a logged value never comes from data outside the
  footprint. Separate from `MemModel` and its law classes: a sequential language needs none of
  it. That a logged value is the value the cells hold (for a memory whose reads return their cells'
  contents; a read whose value is an oracle choice logs that choice), and that every write is
  logged, depend on how the language encodes values in cells and on which state changes it counts as
  accesses (allocation, deallocation, the end of an object's lifetime): they are the language's
  obligations, stated with its accesses.
* `Logged μ A`: the handler with the accesses appended to a log kept in the memory state. It is a
  `MemModel`, keeps the frame laws (`Logged.lawful`) and read determinism (`Logged.readDet`); its
  rely lets the log only grow. The log must sit in the global part, since no cell or record owns
  it. Read determinism then relates only states with the same log (`Logged.readDet_same_log`),
  and every step that logs an access changes the global part: a frame result that needs equal
  global parts (`transport`, `frame_outcome_kept`) relates two states only when they have the
  same history, so it never crosses a logged access.
* `Logged.delta s s'`: the accesses appended between two states, the memory-event hook a pool
  takes. After a step it is exactly the step's accesses (`Logged.delta_run`).

A failing operation returns no state, so `Logged` records no access for it: a failing request
is not in the log. A model that must judge the oracle argument behind an error reads it from the
failing step of the language's run, not from this log.
-/

namespace FVM.Concurrency

open FVM.Memory

/-- One memory access. `Md`: the language's access mode, with whatever further data the
language attaches to an access. -/
inductive Access (Loc V Md : Type) where
  /-- a read of `v` at `l` -/
  | read (l : Loc) (v : V) (m : Md)
  /-- a write of `v` at `l` -/
  | write (l : Loc) (v : V) (m : Md)
  /-- a read-modify-write at `l`: one access that reads `vr` and writes `vw` -/
  | update (l : Loc) (vr vw : V) (m : Md)
  /-- a fence: an access to no location, which orders others by its mode -/
  | fence (m : Md)
  deriving DecidableEq, Repr

/-- The accesses of an operation (data). Their law, `LawfulMemEvents`, keeps them inside the
operation's footprint. -/
class MemEvents (μ : Type) (Loc V Md : outParam Type) (Op : outParam (Type → Type)) where
  /-- the accesses of `o` run from `m`, answering `v` and leaving `m'` -/
  accesses : {β : Type} → Op β → μ → β → μ → List (Access Loc V Md)

/-- **The accesses of an operation stay inside its footprint and are determined by what it may
read**: a read is of a cell the operation may read, a write of a cell it may write, a
read-modify-write both; and the accesses depend only on what read determinism lets the outcome
depend on. -/
class LawfulMemEvents (μ : Type) {Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
    {V Md : Type} [MemModel μ Blk Loc Cell Info Γ Op Err] [MemEvents μ Loc V Md Op] : Prop where
  /-- a read is of a cell the operation may read -/
  read_fp : ∀ {β : Type} (o : Op β) (m m' : μ) (v : β) (l : Loc) (x : V) (md : Md),
    MemModel.run o m = .ok (v, m') → Access.read l x md ∈ MemEvents.accesses o m v m' →
    (MemModel.fp o m).reads l
  /-- a write is of a cell the operation may write -/
  write_fp : ∀ {β : Type} (o : Op β) (m m' : μ) (v : β) (l : Loc) (x : V) (md : Md),
    MemModel.run o m = .ok (v, m') → Access.write l x md ∈ MemEvents.accesses o m v m' →
    (MemModel.fp o m).wcells l
  /-- a read-modify-write is of a cell the operation may both read and write -/
  update_fp : ∀ {β : Type} (o : Op β) (m m' : μ) (v : β) (l : Loc) (xr xw : V) (md : Md),
    MemModel.run o m = .ok (v, m') → Access.update l xr xw md ∈ MemEvents.accesses o m v m' →
    (MemModel.fp o m).reads l ∧ (MemModel.fp o m).wcells l
  /-- **The accesses are determined by what the operation may read**: from two states that agree
  on the global part and on the cells and records the operation may read (the hypotheses of read
  determinism, `ReadDetMemModel`), two runs with the same answer log the same accesses. -/
  det : ∀ {β : Type} (o : Op β) (m₁ m₂ m₁' m₂' : μ) (v : β), MemModel.Wf m₁ → MemModel.Wf m₂ →
    MemModel.glob m₁ = MemModel.glob m₂ →
    (∀ l, (MemModel.fp o m₁).reads l → MemModel.cell? m₁ l = MemModel.cell? m₂ l) →
    (∀ b, (MemModel.fp o m₁).rrecs b → MemModel.info? m₁ b = MemModel.info? m₂ b) →
    MemModel.run o m₁ = .ok (v, m₁') → MemModel.run o m₂ = .ok (v, m₂') →
    MemEvents.accesses o m₁ v m₁' = MemEvents.accesses o m₂ v m₂'

/-- The memory state with a log of every access performed so far. -/
structure Logged (μ A : Type) where
  /-- the memory state -/
  mem : μ
  /-- the accesses performed so far, oldest first -/
  log : List A

namespace Logged

/-- The entries appended between two states: the suffix of the later log past the earlier
one. When the rely holds (`s.log <+: s'.log`) these are exactly the new entries
(`log_eq_append_delta`). -/
def delta {μ A : Type} (s s' : Logged μ A) : List A := s'.log.drop s.log.length

@[simp] theorem delta_append {μ A : Type} (s : Logged μ A) (m : μ) (l : List A) :
    delta s ⟨m, s.log ++ l⟩ = l := by
  simp [delta]

theorem log_eq_append_delta {μ A : Type} {s s' : Logged μ A} (h : s.log <+: s'.log) :
    s'.log = s.log ++ delta s s' := by
  obtain ⟨l, hl⟩ := h
  simp [delta, ← hl]

@[simp] theorem delta_self {μ A : Type} (s : Logged μ A) : delta s s = [] := by
  simp [delta]

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type} {V Md : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] [MemEvents μ Loc V Md Op]

/-- The logging handler: run, then append the accesses. -/
def run {β : Type} (o : Op β) (s : Logged μ (Access Loc V Md)) :
    Except Err (β × Logged μ (Access Loc V Md)) :=
  match MemModel.run o s.mem with
  | .ok (v, m') => .ok (v, ⟨m', s.log ++ MemEvents.accesses o s.mem v m'⟩)
  | .error e => .error e

instance instMemModel :
    MemModel (Logged μ (Access Loc V Md)) Blk Loc Cell Info (Γ × List (Access Loc V Md)) Op Err
    where
  blkOf := MemModel.blkOf (μ := μ)
  run := run
  init := ⟨MemModel.init, []⟩
  cell? s := MemModel.cell? s.mem
  info? s := MemModel.info? s.mem
  glob s := (MemModel.glob s.mem, s.log)
  fp o s := MemModel.fp o s.mem
  Wf s := MemModel.Wf s.mem
  GRel g g' := MemModel.GRel (μ := μ) g.1 g'.1 ∧ g.2 <+: g'.2
  kind := MemModel.kind (μ := μ)

/-- A logged step is the underlying step, with its accesses appended to the log. -/
theorem run_ok {β : Type} {o : Op β} {s s' : Logged μ (Access Loc V Md)} {v : β}
    (h : run o s = .ok (v, s')) :
    MemModel.run o s.mem = .ok (v, s'.mem) ∧
      s'.log = s.log ++ MemEvents.accesses o s.mem v s'.mem := by
  unfold run at h
  split at h
  · rename_i v' m' hr
    cases h
    exact ⟨hr, rfl⟩
  · cases h

/-- A logged step fails exactly when the underlying step does, with the same error. -/
theorem run_error {β : Type} (o : Op β) (s : Logged μ (Access Loc V Md)) (e : Err) :
    run o s = .error e ↔ MemModel.run o s.mem = .error e := by
  unfold run
  split <;> simp_all

/-- **The hook of a step**: after a successful logged step, `delta` is the step's accesses. -/
theorem delta_run {β : Type} {o : Op β} {s s' : Logged μ (Access Loc V Md)} {v : β}
    (h : run o s = .ok (v, s')) : delta s s' = MemEvents.accesses o s.mem v s'.mem := by
  obtain ⟨-, hl⟩ := run_ok h
  simp [delta, hl]

/-- **The logging handler keeps the frame laws.** -/
instance lawful [LawfulMemModel μ] : LawfulMemModel (Logged μ (Access Loc V Md)) where
  wf_init := LawfulMemModel.wf_init (μ := μ)
  wf_run o s s' v hwf h := LawfulMemModel.wf_run o s.mem s'.mem v hwf (run_ok h).1
  unchanged o s s' v l hwf h hl hs :=
    LawfulMemModel.unchanged o s.mem s'.mem v l hwf (run_ok h).1 hl hs
  unchangedRec o s s' v b hwf h hb hs :=
    LawfulMemModel.unchangedRec o s.mem s'.mem v b hwf (run_ok h).1 hb hs
  glob_rel o s s' v hwf h :=
    ⟨LawfulMemModel.glob_rel o s.mem s'.mem v hwf (run_ok h).1, ⟨_, (run_ok h).2.symm⟩⟩
  grel_refl g := ⟨LawfulMemModel.grel_refl (μ := μ) g.1, List.prefix_refl _⟩
  grel_trans _ _ _ h₁ h₂ :=
    ⟨LawfulMemModel.grel_trans (μ := μ) _ _ _ h₁.1 h₂.1, h₁.2.trans h₂.2⟩

/-- **Steps only append to the log**, so `delta` after any sequence of steps is what they
appended (`log_eq_append_delta`). -/
theorem log_prefix_of_run {β : Type} {o : Op β} {s s' : Logged μ (Access Loc V Md)} {v : β}
    (h : run o s = .ok (v, s')) : s.log <+: s'.log :=
  ⟨_, (run_ok h).2.symm⟩

/-- **The logging memory is read-deterministic** when the memory is and its accesses are
determined by what an operation may read (`LawfulMemEvents.det`). -/
instance readDet [LawfulMemModel μ] [ReadDetMemModel μ] [LawfulMemEvents μ] :
    ReadDetMemModel (Logged μ (Access Loc V Md)) where
  readDet o s₁ s₂ hw₁ hw₂ hg hr hrr := by
    have hg' : MemModel.glob s₁.mem = MemModel.glob s₂.mem := congrArg Prod.fst hg
    have hlog : s₁.log = s₂.log := congrArg Prod.snd hg
    obtain ⟨hfp, hout⟩ := ReadDetMemModel.readDet o s₁.mem s₂.mem hw₁ hw₂ hg' hr hrr
    refine ⟨hfp, ?_⟩
    show MemModel.OutcomeAgree (MemModel.fp o s₁.mem) s₁ s₂ (run o s₁) (run o s₂)
    unfold run
    revert hout
    cases h₁ : MemModel.run o s₁.mem with
    | error e₁ =>
      cases h₂ : MemModel.run o s₂.mem with
      | error e₂ => exact id
      | ok _ => exact False.elim
    | ok p₁ =>
      cases h₂ : MemModel.run o s₂.mem with
      | error _ => exact False.elim
      | ok p₂ =>
        obtain ⟨v₁, m₁'⟩ := p₁; obtain ⟨v₂, m₂'⟩ := p₂
        rintro ⟨rfl, he⟩
        refine ⟨rfl, ⟨?_, he.wcells, he.wrecs, he.created, he.createdRec⟩⟩
        show (MemModel.glob m₁', _) = (MemModel.glob m₂', _)
        rw [he.glob, hlog,
          LawfulMemEvents.det o s₁.mem s₂.mem m₁' m₂' v₁ hw₁ hw₂ hg' hr hrr h₁ h₂]

omit [MemEvents μ Loc V Md Op] in
/-- **Read determinism relates only states with the same log**: its hypothesis, equal global
parts, already fixes the whole history of accesses. -/
theorem readDet_same_log [MemEvents μ Loc V Md Op] {s₁ s₂ : Logged μ (Access Loc V Md)}
    (h : MemModel.glob s₁ = MemModel.glob s₂) : s₁.log = s₂.log :=
  congrArg Prod.snd h

end Logged

end FVM.Concurrency
