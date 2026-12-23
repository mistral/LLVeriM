import FVM.Libraries.OS.State
import FVM.Core.Memory.Model

/-!
# The OS state as a memory

Provisional: a release may change it without an alias (CONTRIBUTING, "Stability tiers").

The OS state as a memory model of the memory layer (`MemModel`), so that a program logic owns the
kernel's objects as it owns a program's memory, and a language that keeps both joins them into one
memory (`MemModel.prod`, in the library `Memory.Product`) (docs: operating system, "The OS state as
a memory"):

* **One block per object, one cell per block** (`State.contents?`). A block is an object (`Key`),
  and its one cell holds the object's contents (`Contents`): its own fields (`Object`) and the
  versions and counters of its words (those whose `Word.key` it is). A description, a pipe or a
  clock has a cell while it exists; the descriptor table, the file-system context, the signal
  state, the extension, every futex queue and every thread's queue entry always have one; an inode
  has none.
* **A block's record is the object's life** (`State.lifeAt`): open while the object exists; closed
  for a description or a pipe that no longer exists and whose id the state has given out
  (`State.next`). Ids are fresh, so no id is given out twice; the laws do not keep a request
  that writes a closed object's key from making its cell again, and the library's requests write
  no cell.
* **The global part** (`State.global`): what no object holds, the next fresh id, the process's ids,
  whether it has started, and the threads' credentials and kernel ids. Its rely (`Global.Rely`):
  the next fresh id only grows, and once the process has started its process id stays; the
  parent's id changes when the parent ends (reading K15), so the rely does not keep it.
* **A request is a confined change** (`Request`): a change of the state that reads only the global
  part and the cells of its keys, and writes only the cells of the keys it writes
  (`State.Confined`); its footprint is those keys. The model's laws follow from confinement alone
  (`Model.lawful`, `Model.readDet`, `Model.coherent`), so a section of the kernel's table becomes a
  request once its change is shown confined to its objects. The library's own requests read a cell
  (`Request.read`), read the global part (`Request.global`) and take a fresh id
  (`Request.fresh`).

**Why a request carries its proof.** The kernel's table changes the state by functions of the
whole state (`Spec.step`), and which cells a section reads depends on its row. A fixed list of
requests would make every row rewrite its transition through them; a request that carries its
change with the proof that the change is confined lets a row keep its transition and prove its
footprint once, and keeps the laws one proof for every request.
-/

namespace FVM.OS

open FVM.Concurrency FVM.Memory

variable {X : Type}

/-- **An object's own fields**, by kind: what the cell of a `Key` holds besides the versions and
counters of its words. -/
inductive Object (X : Type) where
  /-- the descriptor table's slots -/
  | table (slots : List Slot)
  /-- an open file description -/
  | description (e : Description)
  /-- a pipe -/
  | pipe (p : Pipe)
  /-- the file-system context -/
  | fileSystem (c : FileSystemContext)
  /-- the process's signal state -/
  | signals (g : ProcessSignals)
  /-- a futex queue's waiters, oldest first -/
  | futex (waiters : List Tid)
  /-- a thread's queue entry: whether a wake has dequeued it, whether its wait is timed -/
  | waiter (woken timed : Bool)
  /-- a clock's last reading -/
  | clock (reading : Nat)
  /-- the instance's extension -/
  | extension (x : X)
  deriving DecidableEq, Repr

/-- **An object's contents**, those of its block's one cell: its own fields, and the versions
and counters of its words (those whose `Word.key` is the object's key), `0` at every other
word. -/
structure Contents (X : Type) where
  /-- the object's own fields -/
  object : Object X
  /-- its keyed words' versions -/
  versions : Word → Nat
  /-- its drawn words' values -/
  counters : Word → Int

/-- **A block's life**: what can be owned of an object apart from its cell. -/
inductive Life where
  /-- the object exists -/
  | open
  /-- the object no longer exists and its id is given out -/
  | closed
  deriving DecidableEq, Repr

/-- **The global part**: what no object holds. Never owned, only constrained by its rely
(`Global.Rely`). -/
structure Global where
  /-- the next fresh id -/
  next : Nat
  /-- the process id -/
  pid : Nat
  /-- the parent's process id -/
  ppid : Nat
  /-- whether the start's descriptors and ids are installed -/
  started : Bool
  /-- the threads' credentials, by thread id -/
  credentials : List (Tid × Credentials)
  /-- the threads' kernel ids, by thread id -/
  kernelTids : List (Tid × Nat)
  deriving DecidableEq, Repr

namespace Global

/-- **The rely on the global part**: the next fresh id only grows, and once the process has
started it stays started, with the same process id. The parent's id is not kept: it changes when
the parent ends, as `getppid`'s answer records (reading K15). -/
def Rely (g g' : Global) : Prop :=
  g.next ≤ g'.next ∧ (g.started = true → g'.started = true ∧ g'.pid = g.pid)

theorem Rely.refl (g : Global) : g.Rely g := ⟨Nat.le_refl _, fun h => ⟨h, rfl⟩⟩

theorem Rely.trans {g₁ g₂ g₃ : Global} (h₁ : g₁.Rely g₂) (h₂ : g₂.Rely g₃) : g₁.Rely g₃ :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun h =>
    have a := h₁.2 h
    have b := h₂.2 a.1
    ⟨b.1, b.2.trans a.2⟩⟩

/-- **The rely lets the parent's id change**: whatever the parent's id becomes, the rest kept, the
rely holds, so that a section that records the environment's answer for it (`getppid`) moves the
global part as the rely allows. -/
theorem Rely.set_ppid (g : Global) (n : Nat) : g.Rely { g with ppid := n } :=
  ⟨Nat.le_refl _, fun h => ⟨h, rfl⟩⟩

end Global

/-- The id of a description or a pipe, which the state's counter gives out (`State.fresh`);
`none` for every other object. -/
def Key.id? : Key → Option Nat
  | .description d | .pipe d => some d
  | .table | .fileSystem | .signals | .futex _ | .waiter _ | .clock _ | .inode _ | .extension =>
    none

/-- **No word belongs to a clock**: a clock's cell has no versions and no counters. -/
theorem Word.key_ne_clock (w : Word) (c : Nat) : w.key ≠ .clock c := by
  cases w <;> simp [Word.key]

/-- **An object's life from its cell and the next fresh id**: open with a cell; without one,
closed for a description or a pipe whose id is below the next fresh id, none otherwise. -/
def Life.of (k : Key) (r : Option (Contents X)) (next : Nat) : Option Life :=
  match r with
  | some _ => some .open
  | none =>
    match k.id? with
    | some i => if i < next then some .closed else none
    | none => none

namespace State

/-- **An object's own fields**, if the object exists. -/
def objectAt (s : State X) : Key → Option (Object X)
  | .table => some (.table s.slots)
  | .description d => (s.descriptionAt d).map .description
  | .pipe p => (s.pipeAt p).map .pipe
  | .fileSystem => some (.fileSystem s.fileSystem)
  | .signals => some (.signals s.signals)
  | .futex a => some (.futex ((s.futex.waiting.lookup a).getD []))
  | .waiter t => some (.waiter (s.futex.woken.contains t) (s.futex.timed.contains t))
  | .clock c => (s.clocks.lookup c).map .clock
  | .inode _ => none
  | .extension => some (.extension s.extension)

/-- **An object's cell**: its contents, if the object exists. -/
def contents? (s : State X) (k : Key) : Option (Contents X) :=
  (s.objectAt k).map fun o =>
    { object := o
      versions := fun w => if w.key = k then s.version w else 0
      counters := fun w => if w.key = k then s.counterAt w else 0 }

/-- **An object's life** (`Life.of`). -/
def lifeAt (s : State X) (k : Key) : Option Life := Life.of k (s.contents? k) s.next

/-- **The global part.** -/
def global (s : State X) : Global :=
  ⟨s.next, s.pid, s.ppid, s.started, s.credentials, s.kernelTids⟩

/-- **The model's invariant**: every description and pipe that exists has an id below the next
fresh id. -/
def Wf (s : State X) : Prop := ∀ k i, k.id? = some i → (s.contents? k).isSome → i < s.next

/-- **A change confined to keys**: it keeps the cell of every key it does not write; its answer, the
new global part and the new cells of the keys it writes are fixed by the global part and the cells
of the keys it reads or writes; it moves the global part as the rely allows; and it keeps
the invariant. -/
structure Confined {β : Type} (reads writes : List Key) (change : State X → β × State X) :
    Prop where
  /-- it keeps the cell of every key it does not write -/
  keeps : ∀ (s : State X) k, s.Wf → k ∉ writes → (change s).2.contents? k = s.contents? k
  /-- what it gives is fixed by the global part and the cells of the keys it reads or writes -/
  det : ∀ s₁ s₂ : State X, s₁.Wf → s₂.Wf → s₁.global = s₂.global →
    (∀ k, k ∈ reads ∨ k ∈ writes → s₁.contents? k = s₂.contents? k) →
    (change s₁).1 = (change s₂).1 ∧ (change s₁).2.global = (change s₂).2.global ∧
      ∀ k, k ∈ writes → (change s₁).2.contents? k = (change s₂).2.contents? k
  /-- it moves the global part as the rely allows -/
  rely : ∀ s : State X, s.Wf → s.global.Rely (change s).2.global
  /-- it keeps the invariant -/
  wf : ∀ s : State X, s.Wf → (change s).2.Wf

/-- Two states whose cells of `k` agree, with the same next fresh id, give `k` the same
life. -/
theorem lifeAt_eq {s s' : State X} {k : Key} (hr : s.contents? k = s'.contents? k)
    (hn : s.next = s'.next) : s.lifeAt k = s'.lifeAt k := by
  simp only [lifeAt, hr, hn]

/-- **A life outlives a kept cell**: when `k`'s cell is kept and the next fresh id grows, a life
`k` has stays. -/
theorem lifeAt_kept {s s' : State X} {k : Key} (hk : s'.contents? k = s.contents? k)
    (hn : s.next ≤ s'.next) (h : (s.lifeAt k).isSome) : s'.lifeAt k = s.lifeAt k := by
  simp only [lifeAt, hk] at h ⊢
  cases hr : s.contents? k with
  | some _ => rfl
  | none =>
    rw [hr] at h
    cases hi : k.id? with
    | none => simp [Life.of, hi] at h
    | some i =>
      have hi' : i < s.next := by
        simp only [Life.of, hi] at h
        by_cases hc : i < s.next
        · exact hc
        · simp [hc] at h
      simp [Life.of, hi, hi', Nat.lt_of_lt_of_le hi' hn]

/-- **A life that appears outside what two runs write**: when the cell of `k` is kept by both
runs and the first gives `k` a life it had not, the second's start had none either, and both runs
end with the same. -/
theorem lifeAt_created {m₁ m₂ m₁' m₂' : State X} {k : Key} (h₂ : m₂.Wf)
    (hn : m₁.next = m₂.next) (hn' : m₁'.next = m₂'.next)
    (hk₁ : m₁'.contents? k = m₁.contents? k) (hk₂ : m₂'.contents? k = m₂.contents? k)
    (h₁ : m₁.lifeAt k = none) (h₁' : (m₁'.lifeAt k).isSome) :
    m₂.lifeAt k = none ∧ m₂'.lifeAt k = m₁'.lifeAt k := by
  simp only [lifeAt, hk₁, hk₂] at h₁ h₁' ⊢
  cases hr₁ : m₁.contents? k with
  | some _ => simp [hr₁, Life.of] at h₁
  | none =>
    rw [hr₁] at h₁ h₁'
    cases hi : k.id? with
    | none => simp [Life.of, hi] at h₁'
    | some i =>
      have hlt : ¬ i < m₁.next := by
        intro h
        simp [Life.of, hi, h] at h₁
      have hr₂ : m₂.contents? k = none := by
        cases hr : m₂.contents? k with
        | none => rfl
        | some _ => exact absurd (hn ▸ h₂ k i hi (by simp [hr])) hlt
      rw [hr₂, ← hn, ← hn']
      simp [Life.of, hi, hlt]

end State

/-- **A request of the OS model**: a change of the state, with its answer, confined to the cells of
the keys it reads and writes (`State.Confined`). -/
structure Request (X β : Type) where
  /-- the keys whose cells it reads -/
  reads : List Key
  /-- the keys whose cells it writes -/
  writes : List Key
  /-- the change, with its answer -/
  change : State X → β × State X
  /-- the change is confined to those keys -/
  confined : State.Confined reads writes change

namespace Request

variable {β : Type}

/-- **A request's footprint**: it reads the cells and records of the keys it reads or writes, and
writes those of the keys it writes. -/
def footprint (o : Request X β) : Footprint Key Key where
  reads k := k ∈ o.reads ∨ k ∈ o.writes
  wcells k := k ∈ o.writes
  rrecs k := k ∈ o.reads ∨ k ∈ o.writes
  wrecs k := k ∈ o.writes

/-- **Read an object's cell**: it writes nothing. -/
def read (k : Key) : Request X (Option (Contents X)) where
  reads := [k]
  writes := []
  change s := (s.contents? k, s)
  confined :=
    { keeps := fun _ _ _ _ => rfl
      det := fun _ _ _ _ hg hr =>
        ⟨hr k (Or.inl (List.mem_singleton_self k)), hg, fun _ h => nomatch h⟩
      rely := fun s _ => Global.Rely.refl s.global
      wf := fun _ h => h }

/-- **Read the global part**: no cell read, nothing written. -/
def global : Request X Global where
  reads := []
  writes := []
  change s := (s.global, s)
  confined :=
    { keeps := fun _ _ _ _ => rfl
      det := fun _ _ _ _ hg _ => ⟨hg, hg, fun _ h => nomatch h⟩
      rely := fun s _ => Global.Rely.refl s.global
      wf := fun _ h => h }

/-- **Take a fresh id** (`State.fresh`): no cell read or written; the next fresh id grows, so
that a description or a pipe of the id taken that does not exist is closed from then on. -/
def fresh : Request X Nat where
  reads := []
  writes := []
  change := State.fresh
  confined :=
    { keeps := fun _ _ _ _ => rfl
      det := fun s₁ s₂ _ _ hg _ => by
        simp only [State.global, Global.mk.injEq] at hg
        obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hg
        exact ⟨h₁, by simp [State.fresh, State.global, h₁, h₂, h₃, h₄, h₅, h₆],
          fun _ h => nomatch h⟩
      rely := fun _ _ => ⟨Nat.le_succ _, fun h => ⟨h, rfl⟩⟩
      wf := fun _ h k i hk hr => Nat.lt_succ_of_lt (h k i hk hr) }

end Request

namespace Model

variable [Inhabited X]

/-- **The OS state as a memory model** (docs: operating system, "The OS state as a memory"):
blocks and cells the objects, one cell per block holding the object's contents, the blocks' records
their lives, the global part what no object holds, the requests the confined changes, run as they
change the state; no request fails. The initial state is the state before the start over the
extension's default. -/
instance inst : MemModel (State X) Key Key (Contents X) Life Global (Request X) Empty where
  blkOf k := k
  run o s := .ok (o.change s)
  init := State.init default
  cell? := State.contents?
  info? := State.lifeAt
  glob := State.global
  fp o _ := o.footprint
  Wf := State.Wf
  GRel := Global.Rely
  kind e := e.elim

variable {β : Type}

/-- **A request runs as it changes the state.** -/
@[simp] theorem run_eq (o : Request X β) (s : State X) : MemModel.run o s = .ok (o.change s) :=
  rfl

theorem run_ok {o : Request X β} {s s' : State X} {v : β} (h : MemModel.run o s = .ok (v, s')) :
    o.change s = (v, s') :=
  Except.ok.inj h

/-- **The frame laws** (`LawfulMemModel`), from confinement. -/
instance lawful : LawfulMemModel (State X) where
  wf_init := by
    intro k i hk h
    change ((State.init (default : X)).contents? k).isSome at h
    cases k <;> simp [Key.id?, State.contents?, State.objectAt, State.descriptionAt, State.pipeAt,
      State.init] at hk h
  wf_run o s s' v hwf h := by
    have hw := o.confined.wf s hwf
    rw [run_ok h] at hw
    exact hw
  unchanged o s s' v l hwf h hl _ := by
    have hk := o.confined.keeps s l hwf hl
    rw [run_ok h] at hk
    exact hk
  unchangedRec o s s' v b hwf h hb hsome := by
    have hk := o.confined.keeps s b hwf hb
    have hr := (o.confined.rely s hwf).1
    rw [run_ok h] at hk hr
    exact State.lifeAt_kept hk hr hsome
  glob_rel o s s' v hwf h := by
    have hr := o.confined.rely s hwf
    rw [run_ok h] at hr
    exact hr
  grel_refl := Global.Rely.refl
  grel_trans _ _ _ := Global.Rely.trans

/-- **Read determinism** (`ReadDetMemModel`), from confinement: a request's footprint does not
depend on the state, and a life appearing outside what it writes is a closed one, the same in
both runs since the next fresh id is. -/
instance readDet : ReadDetMemModel (State X) where
  readDet o m₁ m₂ h₁ h₂ hg hr _ := by
    refine ⟨rfl, ?_⟩
    have hr' : ∀ k, k ∈ o.reads ∨ k ∈ o.writes → m₁.contents? k = m₂.contents? k := hr
    have hg' : m₁.global = m₂.global := hg
    obtain ⟨hv, hgl, hw⟩ := o.confined.det m₁ m₂ h₁ h₂ hg' hr'
    have hn : m₁.next = m₂.next := congrArg Global.next hg'
    have hn' : (o.change m₁).2.next = (o.change m₂).2.next := congrArg Global.next hgl
    have he : MemModel.EffectAgree (μ := State X) o.footprint m₁ (o.change m₁).2 m₂
        (o.change m₂).2 :=
      { glob := hgl
        wcells := fun l hl => hw l hl
        wrecs := fun b hb => State.lifeAt_eq (hw b hb) hn'
        created := fun l hl₁ hl₂ => by
          change m₁.contents? l = none at hl₁
          change ((o.change m₁).2.contents? l).isSome at hl₂
          change m₂.contents? l = none ∧ (o.change m₂).2.contents? l = (o.change m₁).2.contents? l
          by_cases hl : l ∈ o.writes
          · exact ⟨by rw [← hr' l (Or.inr hl)]; exact hl₁, (hw l hl).symm⟩
          · rw [o.confined.keeps m₁ l h₁ hl, hl₁] at hl₂
            simp at hl₂
        createdRec := fun b hb₁ hb₂ => by
          change m₁.lifeAt b = none at hb₁
          change ((o.change m₁).2.lifeAt b).isSome at hb₂
          change m₂.lifeAt b = none ∧ (o.change m₂).2.lifeAt b = (o.change m₁).2.lifeAt b
          by_cases hb : b ∈ o.writes
          · refine ⟨?_, State.lifeAt_eq (hw b hb).symm hn'.symm⟩
            rw [← State.lifeAt_eq (hr' b (Or.inr hb)) hn]
            exact hb₁
          · exact State.lifeAt_created h₂ hn hn' (o.confined.keeps m₁ b h₁ hb)
              (o.confined.keeps m₂ b h₂ hb) hb₁ hb₂ }
    show MemModel.OutcomeAgree o.footprint m₁ m₂ (.ok ((o.change m₁).1, (o.change m₁).2))
      (.ok ((o.change m₂).1, (o.change m₂).2))
    simp only [MemModel.OutcomeAgree]
    exact ⟨hv, he⟩

/-- **Coherence of the view** (`CoherentMemModel`): a cell has a life, and a request creates a
cell only at a key it writes. -/
instance coherent : CoherentMemModel (State X) where
  create_covered o m m' v l hwf h hl₁ hl₂ := by
    by_cases hl : l ∈ o.writes
    · exact Or.inl hl
    · exfalso
      change m.contents? l = none at hl₁
      change (m'.contents? l).isSome at hl₂
      have hs : m' = (o.change m).2 := by rw [run_ok h]
      rw [hs, o.confined.keeps m l hwf hl, hl₁] at hl₂
      simp at hl₂
  cell_live m l _ h := by
    change (m.contents? l).isSome at h
    change (Life.of l (m.contents? l) m.next).isSome
    cases hr : m.contents? l with
    | none => simp [hr] at h
    | some _ => rfl

end Model

end FVM.OS
