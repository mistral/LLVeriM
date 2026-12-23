import FVM.Libraries.Memory.Binding.LogicRace

/-!
# A program that logs its accesses step by step

The pool's memory-event hook (`Prog.ext`, `FVM.Libraries.Concurrency.Pool.Basic`) reads a step's
memory events off the memory before and after the step. A program whose memory keeps no record of
its accesses logs none: its runs have no memory events, and the race theorems
(`PSpec.race_free_graph_modes`, `FVM.Libraries.Memory.Binding.LogicRace`) say nothing of them. A
hook on the memory alone cannot recover them: a read leaves no trace in the memory, and which access
a step made at a changed cell (a write, a read-modify-write, at which mode) depends on the step.
This module logs them without changing the program's steps or their proof.

* **The memory with a log beside it** (`WithLog μ A`): the memory, and the entries the steps
  appended, oldest first. Its instance of the memory class is the memory's (`instMemModel`), the log
  in the global part (no cell or record owns it, as in `Logged`,
  `FVM.Libraries.Concurrency.PoolGraph.Logged`): the same cells and records, so the same view, the
  same ownership (`WithLog.own_iff`) and the same invariant. The memory's operations leave the log
  alone: here the steps write it.
* **The program logging its steps** (`Prog.withLog p acc`): the language state with the log beside
  it (`Lens.withLog`); each step of `p` runs on the state, and appends to the log what `acc`
  gives for the thread, the control, the memory before, the step's result and the memory after
  (`SemM.withLog`); the hook is the entries a step appended (`WithLog.delta`). A spawned child
  starts with an empty log beside its state, which the pool never reads (the memory, log included,
  is the pool's: `Cfg.stateOf`), and a condition a blocked thread waits for reads the memory
  without the log (`Next.withLog`, `Wait.withLog`). A diverging step appends nothing.
* **The proof carries over** (`PSpec.withLog`): every assertion reads the state without the log,
  the shared resource the memory without it, a blocked assertion is the one of the wait it comes
  from (`Wait.withLog` is injective, `Wait.withLog_inj`); each step's triple follows from `p`'s
  (`LTriple.withLog`), and so do the guarantee, stability, the join and the wake-up. The start's
  invariant follows from `p`'s start hypothesis (`PInv.withLog_init`).
* **What the race conditions read** (`PSpec.withLog_step`, `PrePart.of_withLog`,
  `nxA_withLog_iff`): a step of the logging program is a step of `p` whose hook is `acc` of it, and
  its parts before and after are `p`'s, so a condition on the logging program's steps
  (`PSpec.Guarded`, `PSpec.AtomIn`) is one on `p`'s steps and `acc`. A program whose hook already
  logs its accesses keeps its guard discipline when it logs them step by step instead
  (`PSpec.Guarded.withLog_ext`, `PSpec.AtomIn.withLog_ext`).

What the log says is `acc`'s: the instance's account of the accesses each step makes, in its
labels. The theorems over the log (race freedom, DRF-SC) hold of those accesses; that they are the
step's own is the instance's to show, for its steps (the label of each access a step executes).
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Lean.Order Std.WP
open FVM FVM.Memory FVM.SemM MemModel MProp

/-! ## The memory with a log beside it -/

/-- **A memory with a log beside it**: the memory, and the entries the program's steps appended,
oldest first. -/
structure WithLog (μ A : Type) where
  /-- the memory -/
  mem : μ
  /-- the entries the steps appended, oldest first -/
  log : List A

namespace WithLog

variable {μ A : Type}

/-- The entries appended between two memories: the later log past the earlier one's length. -/
def delta (m m' : WithLog μ A) : List A := m'.log.drop m.log.length

@[simp] theorem delta_append (m : WithLog μ A) (x : μ) (l : List A) :
    delta m ⟨x, m.log ++ l⟩ = l := by
  simp [delta]

variable {Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err]

/-- The memory's operations, the log left alone. -/
def run {β : Type} (o : Op β) (m : WithLog μ A) : Except Err (β × WithLog μ A) :=
  match MemModel.run o m.mem with
  | .ok (v, x) => .ok (v, ⟨x, m.log⟩)
  | .error e => .error e

/-- **The memory class over a memory with a log**: the memory's handler, cells, records,
footprints, invariant and classifier; the log in the global part, only growing under the rely. -/
instance instMemModel : MemModel (WithLog μ A) Blk Loc Cell Info (Γ × List A) Op Err where
  blkOf := MemModel.blkOf (μ := μ)
  run := run
  init := ⟨MemModel.init, []⟩
  cell? m := MemModel.cell? m.mem
  info? m := MemModel.info? m.mem
  glob m := (MemModel.glob m.mem, m.log)
  fp o m := MemModel.fp o m.mem
  Wf m := MemModel.Wf m.mem
  GRel g g' := MemModel.GRel (μ := μ) g.1 g'.1 ∧ g.2 <+: g'.2
  kind := MemModel.kind (μ := μ)

/-- A memory with a log has the memory's cells. -/
theorem cell?_eq (m : WithLog μ A) (y : Loc) : cell? m y = cell? m.mem y := rfl

/-- **Ownership in a memory with a log is ownership in the memory**: the views are the same. -/
theorem own_iff {P : MProp Blk Loc Cell Info} {m : WithLog μ A} : own P m ↔ own P m.mem :=
  Iff.rfl

/-- A resource is in the view of a memory with a log iff it is in the memory's. -/
theorem viewPart_iff {a : Res Blk Loc Cell Info} {m : WithLog μ A} : ViewPart a m ↔ ViewPart a m.mem :=
  Iff.rfl

/-- A memory with a log satisfies the invariant iff the memory does. -/
theorem wf_iff {m : WithLog μ A} : Wf m ↔ Wf m.mem := Iff.rfl

end WithLog

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Lean.Order Std.WP
open FVM FVM.Memory FVM.SemM MemModel MProp

/-! ## The logging program -/

section Lift

variable {σ μ A C R : Type}

/-- **The lens onto a memory with a log**: the state's memory through `L`, beside the log. -/
def _root_.FVM.Memory.Lens.withLog (L : Lens σ μ) :
    Lens (σ × List A) (WithLog μ A) where
  get s := ⟨L.get s.1, s.2⟩
  set m s := (L.set m.mem s.1, m.log)
  get_set m s := by cases m; simp only [L.get_set]
  set_get s := by obtain ⟨s, l⟩ := s; simp only [L.set_get]
  set_set m m' s := by simp only [L.set_set]

/-- A wait over the memory with a log: a condition reads the memory without the log. -/
def Wait.withLog : Wait μ C R → Wait (WithLog μ A) C R
  | .join t k => .join t k
  | .cond q k => .cond (fun m => q m.mem) k
  | .bar r => .bar r
  | .detach t k => .detach t k

/-- A status over the memory with a log. -/
def Status.withLog : Status μ C R → Status (WithLog μ A) C R
  | .run c => .run c
  | .done r => .done r
  | .blocked w => .blocked w.withLog

/-- A step's end over the state with a log: a spawned child starts with an empty log beside its
state (the pool never reads it), a wait as `Wait.withLog`. -/
def Next.withLog : Next σ μ C R → Next (σ × List A) (WithLog μ A) C R
  | .cont c => .cont c
  | .done r => .done r
  | .spawn c₀ s₀ k kd => .spawn c₀ (s₀, []) k kd
  | .block w => .block w.withLog

/-- **A wait is determined by its form over the memory with a log**: the condition is read off the
memories with an empty log. -/
theorem Wait.withLog_inj {w w' : Wait μ C R} (h : w.withLog (A := A) = w'.withLog) : w = w' := by
  cases w <;> cases w' <;> simp only [Wait.withLog, Wait.join.injEq, Wait.cond.injEq,
    Wait.bar.injEq, Wait.detach.injEq, reduceCtorEq] at h ⊢
  · exact h
  · obtain ⟨hq, hc⟩ := h
    refine ⟨funext fun m => ?_, hc⟩
    exact congrFun hq ⟨m, []⟩
  · exact h
  · exact h

/-- A join over the memory with a log comes from the same join. -/
theorem Wait.withLog_eq_join {w : Wait μ C R} {t : Tid} {f : R → C}
    (h : Wait.join t f = w.withLog (A := A)) : w = .join t f :=
  Wait.withLog_inj (A := A) (by rw [← h]; rfl)

/-- A condition over the memory with a log comes from a condition on the memory. -/
theorem Wait.withLog_eq_cond {w : Wait μ C R} {q : WithLog μ A → Bool} {c : C}
    (h : Wait.cond q c = w.withLog) : ∃ q₀, w = .cond q₀ c ∧ q = fun m => q₀ m.mem := by
  cases w with
  | join t f => cases h
  | cond q₀ c₀ =>
    simp only [Wait.withLog, Wait.cond.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨q₀, rfl, rfl⟩
  | bar r => cases h
  | detach t c₀ => cases h

variable {ε E α β : Type}

/-- **A computation with its accesses logged**: `x` run on the state without the log, its result
mapped by `f`, and `acc` of the state before, the result and the state after appended to the log.
A diverging run appends nothing. -/
def _root_.FVM.SemM.withLog (x : SemM ε σ E α) (f : α → β)
    (acc : σ → Except ε α → σ → List A) :
    SemM ε (σ × List A) E β :=
  fun o => ExceptT.mk fun s => match x.run o s.1 with
    | .ret l (r, s') => .ret l (r.map f, (s', s.2 ++ acc s.1 r s'))
    | .div t => .div t

theorem _root_.FVM.SemM.run_withLog (x : SemM ε σ E α) (f : α → β)
    (acc : σ → Except ε α → σ → List A) (o : Orc) (s : σ × List A) :
    (x.withLog f acc).run o s = match x.run o s.1 with
      | .ret l (r, s') => T.ret l (r.map f, (s', s.2 ++ acc s.1 r s'))
      | .div t => T.div t := rfl

/-- **A finished run of the logged computation is a finished run of the computation**, its result
mapped, `acc` of it appended to the log. -/
theorem _root_.FVM.SemM.withLog_ret {x : SemM ε σ E α} {f : α → β}
    {acc : σ → Except ε α → σ → List A}
    {o : Orc} {s : σ × List A} {l : List E} {r : Except ε β} {s' : σ × List A}
    (h : (x.withLog f acc).run o s = T.ret l (r, s')) :
    ∃ r₀, x.run o s.1 = T.ret l (r₀, s'.1) ∧ r = r₀.map f ∧ s'.2 = s.2 ++ acc s.1 r₀ s'.1 := by
  rw [SemM.run_withLog] at h
  revert h
  cases x.run o s.1 with
  | ret l₀ p =>
    obtain ⟨r₀, s₀⟩ := p
    intro h
    cases h
    exact ⟨r₀, rfl, rfl, rfl⟩
  | div t => intro h; cases h

/-- **The `wp` of a logged computation** is the computation's, the postcondition read at the state
with the log extended. -/
theorem _root_.FVM.SemM.wp_withLog (x : SemM ε σ E α) (f : α → β)
    (acc : σ → Except ε α → σ → List A)
    (post : β → Assn (σ × List A) E) (EU : ε → σ × List A → List E → Prop) (D : DivPost E)
    (o : Orc) (s : σ × List A) (h : List E) :
    wp (x.withLog f acc) post (EU, D) o s h = match x.run o s.1 with
      | .ret l (.ok a, s') => post (f a) o (s', s.2 ++ acc s.1 (.ok a) s') (h ++ l)
      | .ret l (.error e, s') => EU e (s', s.2 ++ acc s.1 (.error e) s') (h ++ l)
      | .div t => D (Str.prepend h t) := by
  rw [SemM.wp_eq, SemM.run_withLog]
  cases x.run o s.1 with
  | ret l p => obtain ⟨r, s'⟩ := p; cases r <;> rfl
  | div t => rfl

variable {Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err]

end Lift

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Lean.Order Std.WP
open FVM FVM.Memory FVM.SemM MemModel MProp

section Lift

variable {σ μ A C R : Type}

variable {ε E α β : Type}

variable {Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err]

/-- **A local triple carries over to the logged computation**: the assertions read the state
without the log, the postcondition as `hQ` maps it. -/
theorem LTriple.withLog {L : Lens σ μ} {x : SemM ε σ E α} {P : SAssn Blk Loc Cell Info σ E}
    {Q : α → SAssn Blk Loc Cell Info σ E} {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}
    (h : LTriple L x P Q QE D) (f : α → β) (acc : σ → Except ε α → σ → List A)
    {Q' : β → SAssn Blk Loc Cell Info (σ × List A) E}
    (hQ : ∀ a o s l hi r, Q a o s hi r → Q' (f a) o (s, l) hi r) :
    LTriple L.withLog (x.withLog f acc) (fun o s hi => P o s.1 hi) Q'
      (fun e s hi => QE e s.1 hi) D := by
  intro R
  rw [triple_iff]
  rintro o ⟨s, l⟩ hi ⟨hwf, hown⟩
  have hw := (h R).le_wp o s hi ⟨hwf, WithLog.own_iff.1 hown⟩
  rw [SemM.wp_eq] at hw
  rw [SemM.wp_withLog]
  revert hw
  cases x.run o s with
  | ret t p =>
    obtain ⟨r, s'⟩ := p
    cases r with
    | ok a =>
      exact fun ⟨hw1, hw2⟩ =>
        ⟨hw1, WithLog.own_iff.2 (own_mono (sep_mono (hQ a o s' _ _)) hw2)⟩
    | error e => exact fun ⟨hw1, hw2⟩ => ⟨hw1, WithLog.own_iff.2 hw2⟩
  | div t => exact id

variable {M X : Type}

end Lift

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Lean.Order Std.WP
open FVM FVM.Memory FVM.SemM MemModel MProp

section Lift

variable {σ μ A C R : Type}

variable {ε E α β : Type}

variable {Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err]

variable {M X : Type}

/-- **The program logging its steps**: the state with a log beside it; each step of `p`, with
`acc` of the thread, the control, the memory before, the result and the memory after appended to
the log; the hook is what a step appended. -/
def Prog.withLog (p : Prog σ μ ε E C R M)
    (acc : Tid → C → μ → Except ε (Next σ μ C R) → μ → List A) :
    Prog (σ × List A) (WithLog μ A) ε E C R A where
  L := p.L.withLog
  step i c := (p.step i c).withLog Next.withLog fun s r s' => acc i c (p.L.get s) r (p.L.get s')
  ext := WithLog.delta
  kind := p.kind
  poolKinds := p.poolKinds

/-- A step of the logging program: `p`'s step, its accesses logged. -/
theorem Prog.withLog_step_eq (p : Prog σ μ ε E C R M)
    (acc : Tid → C → μ → Except ε (Next σ μ C R) → μ → List A) (i : Tid) (c : C) :
    (p.withLog acc).step i c =
      (p.step i c).withLog Next.withLog fun s r s' => acc i c (p.L.get s) r (p.L.get s') := rfl

end Lift

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Lean.Order Std.WP
open FVM FVM.Memory FVM.SemM MemModel MProp

section Lift

variable {σ μ A C R : Type}

variable {ε E α β : Type}

variable {Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err]

variable {M X : Type}

section Assertions

variable {L : Lens σ μ} {Inv : Tid → X → Perms X → C → SAssn Blk Loc Cell Info σ E}
  {Post : Tid → X → R → SAssn Blk Loc Cell Info σ E}
  {Wt : Tid → X → Perms X → Wait μ C R → SAssn Blk Loc Cell Info σ E} {i : Tid} {x : X}
  {P : Perms X}

/-- The blocked assertion over the memory with a log: the one of the wait it comes from. -/
abbrev wtLog (Wt : Tid → X → Perms X → Wait μ C R → SAssn Blk Loc Cell Info σ E) :
    Tid → X → Perms X → Wait (WithLog μ A) C R → SAssn Blk Loc Cell Info (σ × List A) E :=
  fun i x P w o s h a => ∃ w₀, w = Wait.withLog w₀ ∧ Wt i x P w₀ o s.1 h a

/-- **A blocked assertion over the memory with a log** is the assertion of the wait it comes
from. -/
theorem wtA_withLog_iff {w : Wait (WithLog μ A) C R} {o : Orc} {s : σ × List A} {h : List E}
    {a : Res Blk Loc Cell Info} :
    wtA (fun i x P c o s h => Inv i x P c o s.1 h) (wtLog Wt) i x P w o s h a ↔
      ∃ w₀, w = Wait.withLog w₀ ∧ wtA Inv Wt i x P w₀ o s.1 h a := by
  constructor
  · intro hw
    cases w with
    | join t f =>
      obtain ⟨hP, w₀, e, hw₀⟩ := hw
      obtain rfl := Wait.withLog_eq_join e
      exact ⟨.join t f, rfl, hP, hw₀⟩
    | cond q c =>
      obtain ⟨w₀, e, hw₀⟩ := hw
      obtain ⟨q₀, rfl, rfl⟩ := Wait.withLog_eq_cond e
      exact ⟨.cond q₀ c, rfl, hw₀⟩
    | bar r => exact hw.elim
    | detach t c => exact ⟨.detach t c, rfl, hw⟩
  · rintro ⟨w₀, rfl, hw⟩
    cases w₀ with
    | join t f =>
      exact (show (∃ xt, P t = some xt) ∧ wtLog Wt i x P (.join t f) o s h a from
        ⟨hw.1, .join t f, rfl, hw.2⟩)
    | cond q c =>
      exact (show wtLog Wt i x P (.cond (fun m => q m.mem) c) o s h a from ⟨.cond q c, rfl, hw⟩)
    | bar r => exact hw.elim
    | detach t c => exact hw

/-- **A thread's assertion at a status over the memory with a log** is its assertion at the status
it comes from. -/
theorem stA_withLog_iff {st : Status (WithLog μ A) C R} {o : Orc} {s : σ × List A} {h : List E}
    {a : Res Blk Loc Cell Info} :
    stA (fun i x P c o s h => Inv i x P c o s.1 h) (fun i x r o s h => Post i x r o s.1 h)
        (wtLog Wt) i x P st o s h a ↔
      ∃ st₀, st = Status.withLog st₀ ∧ stA Inv Post Wt i x P st₀ o s.1 h a := by
  constructor
  · intro hst
    cases st with
    | run c => exact ⟨.run c, rfl, hst⟩
    | done r => exact ⟨.done r, rfl, hst⟩
    | blocked w =>
      obtain ⟨w₀, rfl, hw⟩ := wtA_withLog_iff.1 hst
      exact ⟨.blocked w₀, rfl, hw⟩
  · rintro ⟨st₀, rfl, hst⟩
    cases st₀ with
    | run c => exact hst
    | done r => exact hst
    | blocked w => exact wtA_withLog_iff.2 ⟨w, rfl, hst⟩

/-- **The assertion after a step's end over the state with a log** is the assertion after the
step's end it comes from. -/
theorem nxA_withLog_iff (nx : Next σ μ C R) {o : Orc} {s : σ} {l : List A} {h : List E}
    {a : Res Blk Loc Cell Info} :
    nxA L.withLog (fun i x P c o s h => Inv i x P c o s.1 h) (fun i x r o s h => Post i x r o s.1 h)
        (wtLog Wt) i x P (Next.withLog nx) o (s, l) h a ↔
      nxA L Inv Post Wt i x P nx o s h a := by
  cases nx with
  | cont c => exact Iff.rfl
  | done r => exact Iff.rfl
  | spawn c₀ s₀ k kd => cases kd <;> exact Iff.rfl
  | block w =>
    show wtA (fun i x P c o s h => Inv i x P c o s.1 h) (wtLog Wt) i x P (Wait.withLog w) o
        (s, l) h a ↔ wtA Inv Wt i x P w o s h a
    rw [wtA_withLog_iff]
    constructor
    · rintro ⟨w₀, e, hw⟩
      obtain rfl := Wait.withLog_inj e
      exact hw
    · exact fun hw => ⟨w, rfl, hw⟩

end Assertions

end Lift

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Lean.Order Std.WP
open FVM FVM.Memory FVM.SemM MemModel MProp

section Lift

variable {σ μ A C R : Type}

variable {ε E α β : Type}

variable {Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err]

variable {M X : Type}

/-- **A pool specification carries over to the program logging its steps**: every assertion reads
the state without the log, the shared resource the memory without it, the guarantee the memories
without it; a blocked assertion is the one of the wait it comes from. -/
def PSpec.withLog {p : Prog σ μ ε E C R M} (sp : PSpec p X)
    (acc : Tid → C → μ → Except ε (Next σ μ C R) → μ → List A) : PSpec (p.withLog acc) X where
  S m := sp.S m.mem
  Inv i x P c o s h := sp.Inv i x P c o s.1 h
  Post i x r o s h := sp.Post i x r o s.1 h
  Wt := wtLog sp.Wt
  QE i x P c e s h := sp.QE i x P c e s.1 h
  D := sp.D
  G i m m' := sp.G i m.mem m'.mem
  triple i x P c := LTriple.withLog (sp.triple i x P c) Next.withLog
    (fun s r s' => acc i c (p.L.get s) r (p.L.get s'))
    (Q' := fun nx => withS p.L.withLog (fun m => sp.S m.mem)
      (nxA p.L.withLog (fun i x P c o s h => sp.Inv i x P c o s.1 h)
        (fun i x r o s h => sp.Post i x r o s.1 h) (wtLog sp.Wt) i x P nx))
    fun nx o s l h r hq => sep_mono (fun _ hn => (nxA_withLog_iff nx).2 hn) r hq
  guar i x P c o s h l r s' hwf hown hrun := by
    rw [Prog.withLog_step_eq] at hrun
    obtain ⟨r₀, hx, hr, -⟩ := SemM.withLog_ret hrun
    cases r₀ with
    | ok nx => exact sp.guar i x P c o s.1 h l nx s'.1 hwf hown hx
    | error e => cases hr
  stable i j hij x P st o s h a m' hG hwf hv hst := by
    obtain ⟨st₀, rfl, h₀⟩ := stA_withLog_iff.1 hst
    exact stA_withLog_iff.2 ⟨st₀, rfl, sp.stable i j hij x P st₀ o s.1 h a m'.mem hG hwf hv h₀⟩
  join i x P t f xt v o s h o' s' h' a hxt hj := by
    obtain ⟨b, c, hbc, ⟨w₀, e, hw⟩, hc⟩ := hj
    obtain rfl := Wait.withLog_eq_join e
    exact sp.join i x P t f xt v o s.1 h o' s'.1 h' a hxt ⟨b, c, hbc, hw, hc⟩
  wake i x P q c o s h a hq hw := by
    obtain ⟨w₀, e, hw⟩ := hw
    obtain ⟨q₀, rfl, rfl⟩ := Wait.withLog_eq_cond e
    exact sp.wake i x P q₀ c o s.1 h a hq hw

/-- **The start's invariant for the logging program**, from `p`'s start hypothesis: the memory and
the state with empty logs. -/
theorem PInv.withLog_init {p : Prog σ μ ε E C R M} (sp : PSpec p X)
    (acc : Tid → C → μ → Except ε (Next σ μ C R) → μ → List A) (po : POrc) {m : μ} {s₀ : σ}
    {c₀ : C} (x₀ : X) (hwf : Wf m)
    (h : own (sp.S m ∗ sp.Inv .root x₀ Perms.empty c₀ (po.thr .root) (p.L.set m s₀) []) m) :
    PInv (sp.withLog acc) po (Ghost.start fun _ => x₀)
      (Cfg.init (E := E) (⟨m, []⟩ : WithLog μ A) (s₀, []) c₀) :=
  PInv.init (sp.withLog acc) po x₀ hwf (WithLog.own_iff.2 h)

/-! ## What the race conditions read -/

/-- **A step of the logging program is a step of `p`**, its end mapped, its hook `acc` of it. -/
theorem Prog.withLog_step {p : Prog σ μ ε E C R M}
    {acc : Tid → C → μ → Except ε (Next σ μ C R) → μ → List A} {i : Tid} {c : C} {o : Orc}
    {s : σ × List A} {l : List E} {res : Except ε (Next (σ × List A) (WithLog μ A) C R)}
    {s' : σ × List A} (h : ((p.withLog acc).step i c).run o s = .ret l (res, s')) :
    ∃ res₀, (p.step i c).run o s.1 = .ret l (res₀, s'.1) ∧ res = res₀.map Next.withLog ∧
      (p.withLog acc).ext ((p.withLog acc).L.get s) ((p.withLog acc).L.get s') =
        acc i c (p.L.get s.1) res₀ (p.L.get s'.1) := by
  rw [Prog.withLog_step_eq] at h
  obtain ⟨res₀, hx, hr, hl⟩ := SemM.withLog_ret h
  refine ⟨res₀, hx, hr, ?_⟩
  show List.drop s.2.length s'.2 = _
  rw [hl, List.drop_left]

variable {V Md : Type}

end Lift

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Lean.Order Std.WP
open FVM FVM.Memory FVM.SemM MemModel MProp

section Lift

variable {σ μ A C R : Type}

variable {ε E α β : Type}

variable {Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err]

variable {M X : Type}

variable {V Md : Type}

/-- **The parts before a step of the logging program are parts before a step of `p`**: the memory
satisfies the invariant, the parts are in its view, the shared part satisfies the shared resource,
the thread's part its assertion, and a fresh id is free in `P` (`PrePart`, for any hook of `p`). -/
theorem PrePart.of_withLog {p : Prog σ μ ε E C R M} {sp : PSpec p X}
    {acc : Tid → C → μ → Except ε (Next σ μ C R) → μ → List (Access Loc V Md)} {i : Tid} {x : X}
    {P : Perms X} {c : C} {o : Orc} {s : σ × List (Access Loc V Md)} {h : List E}
    {as a : Res Blk Loc Cell Info} (hp : PrePart (sp.withLog acc) i x P c o s h as a) :
    Wf (p.L.get s.1) ∧ (∃ r, Res.Join as a r ∧ ViewPart r (p.L.get s.1)) ∧ sp.S (p.L.get s.1) as ∧
      sp.Inv i x P c o s.1 h a ∧ ∃ n, n ≠ i ∧ P n = none := by
  obtain ⟨h1, ⟨r, hj, hv⟩, h3, h4, h5⟩ := hp
  exact ⟨h1, ⟨r, hj, WithLog.viewPart_iff.1 hv⟩, h3, h4, h5⟩

end Lift

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Lean.Order Std.WP
open FVM FVM.Memory FVM.SemM MemModel MProp

section Lift

variable {σ μ A C R : Type}

variable {ε E α β : Type}

variable {Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err]

variable {M X : Type}

variable {V Md : Type}

/-- **A program whose hook logs its accesses keeps its guard discipline when it logs them step by
step instead**, with `acc` the hook of the memories before and after. -/
theorem PSpec.Guarded.withLog_ext [ModeClass Md] {p : Prog σ μ ε E C R (Access Loc V Md)}
    {sp : PSpec p X} {Sh : Loc → Prop} {gd : Loc → Loc} (hG : sp.Guarded Sh gd)
    {acc : Tid → C → μ → Except ε (Next σ μ C R) → μ → List (Access Loc V Md)}
    (hacc : ∀ i c m r m', acc i c m r m' = p.ext m m') : (sp.withLog acc).Guarded Sh gd where
  acc i x P c o s h as a hpre l res s' hrun w hw y hy := by
    obtain ⟨res₀, hx, -, he⟩ := Prog.withLog_step hrun
    rw [he, hacc] at hw
    exact hG.acc i x P c o s.1 h as a (PrePart.of_withLog hpre) l res₀ s'.1 hx w hw y hy
  gsh := hG.gsh
  upd i x P c o s h as a hpre l res s' hrun w hw y hy hc hW := by
    obtain ⟨res₀, hx, -, he⟩ := Prog.withLog_step hrun
    rw [he, hacc] at hw
    exact hG.upd i x P c o s.1 h as a (PrePart.of_withLog hpre) l res₀ s'.1 hx w hw y hy hc hW
  take i x P c o s h as a hpre l nx s' hrun as' a' hS' hA' y hy hc hle hlt := by
    obtain ⟨res₀, hx, hr, he⟩ := Prog.withLog_step hrun
    cases res₀ with
    | error e => cases hr
    | ok nx₀ =>
      cases hr
      rw [he, hacc]
      obtain ⟨s'₁, l'⟩ := s'
      exact hG.take i x P c o s.1 h as a (PrePart.of_withLog hpre) l nx₀ s'₁ hx as' a' hS'
        ((nxA_withLog_iff nx₀).1 hA') y hy hc hle hlt
  dep i x P c o s h as a hpre l nx s' hrun as' a' hS' hA' y hy hc hle hlt := by
    obtain ⟨res₀, hx, hr, he⟩ := Prog.withLog_step hrun
    cases res₀ with
    | error e => cases hr
    | ok nx₀ =>
      cases hr
      rw [he, hacc]
      obtain ⟨s'₁, l'⟩ := s'
      exact hG.dep i x P c o s.1 h as a (PrePart.of_withLog hpre) l nx₀ s'₁ hx as' a' hS'
        ((nxA_withLog_iff nx₀).1 hA') y hy hc hle hlt

/-- **A program whose hook logs its accesses keeps the classes of its atomic accesses when it logs
them step by step instead.** -/
theorem PSpec.AtomIn.withLog_ext [ModeClass Md] {p : Prog σ μ ε E C R (Access Loc V Md)}
    {sp : PSpec p X} {ms : Loc → Md → Prop} (hA : sp.AtomIn ms)
    {acc : Tid → C → μ → Except ε (Next σ μ C R) → μ → List (Access Loc V Md)}
    (hacc : ∀ i c m r m', acc i c m r m' = p.ext m m') : (sp.withLog acc).AtomIn ms := by
  intro i x P c o s h as a hpre l res s' hrun w hw y hy hat
  obtain ⟨res₀, hx, -, he⟩ := Prog.withLog_step hrun
  rw [he, hacc] at hw
  exact hA i x P c o s.1 h as a (PrePart.of_withLog hpre) l res₀ s'.1 hx w hw y hy hat

end Lift

end FVM.Concurrency
