import FVM.Core.Memory.Model

/-!
# Reads of the global part that no request changes

A read of the global part `f : Γ → Option α` is **settled** (`Settled`) when the rely never changes
a value it has given: `GRel g g'` and `f g = some a` give `f g' = some a` (docs: memory layer,
"Settled reads of the global part"). Only defined values are kept: a read that is `none` (of an
item that does not exist yet) may become defined after another step. Which reads an instance's
rely settles is the instance's business; typically the fields an item gets when it is created and
keeps for good are settled, and a count of items or a set the requests move freely is not.

* `settled_run`: a settled read keeps its value across any successful request (the frame law
  `glob_rel`).
* `settled_steps`: across any sequence of successful requests, whichever code issues them, from
  a state satisfying the invariant (`Steps`).
* `settled_const`, `settled_map`, `settled_bind`: constant reads are settled, and settled reads are
  closed under a fixed function of their value.
* `settled_getD`: a settled read with a default for the undefined case (`(f g).getD d`, a Boolean
  flag read as `false` where there is no item) keeps its value only where `f` is defined: the
  default may change into the defined value.

What it is for: a language may read the global part outside the handler, as a pure function of
`glob`. Such a read is not a request: when requests the code does not issue run on the same
memory between its steps, no law of the memory model says which state it sees, beyond the rely's
bound on how the global part moves (`glob_rel`). A settled and defined read needs no more: every
state that successful requests reach gives the same value (`settled_steps`), so which of them the
read sees does not matter. The program logic admits it in unknown code as `readSettled`
(`ViaRunOk.settled`, in `FVM.Core.Memory.ProgUnknown`), which raises an error where the read is
undefined rather than going on from a value that a later request may still define. A read that is
not settled, or one that goes on from the undefined case, must be a request to the handler, ordered
with the other requests on the memory.
-/

namespace FVM.Memory

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err]

/-- A read of the global part whose defined values the rely keeps. -/
def Settled (μ : Type) {Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
    [MemModel μ Blk Loc Cell Info Γ Op Err] {α : Type} (f : Γ → Option α) : Prop :=
  ∀ g g' a, MemModel.GRel (μ := μ) g g' → f g = some a → f g' = some a

/-- Sequences of successful requests, of any result types. -/
inductive Steps : μ → μ → Prop where
  /-- no request -/
  | refl (m : μ) : Steps m m
  /-- a request that succeeds from `m`, then the rest from the state it leaves -/
  | step {β : Type} (o : Op β) {m m' m'' : μ} {v : β} :
      MemModel.run o m = .ok (v, m') → Steps m' m'' → Steps m m''

/-- **A settled read keeps its value across a successful request.** -/
theorem settled_run [LawfulMemModel μ] {α : Type} {f : Γ → Option α} (hf : Settled μ f)
    {β : Type} (o : Op β) {m m' : μ} {v : β} (hwf : MemModel.Wf m)
    (h : MemModel.run o m = .ok (v, m')) {a : α} (ha : f (MemModel.glob m) = some a) :
    f (MemModel.glob m') = some a :=
  hf _ _ a (LawfulMemModel.glob_rel o m m' v hwf h) ha

/-- **A settled read keeps its value across any sequence of successful requests.** -/
theorem settled_steps [LawfulMemModel μ] {α : Type} {f : Γ → Option α} (hf : Settled μ f)
    {m m' : μ} (hs : Steps m m') (hwf : MemModel.Wf m) {a : α}
    (ha : f (MemModel.glob m) = some a) : f (MemModel.glob m') = some a := by
  induction hs with
  | refl => exact ha
  | step o h _ ih =>
    exact ih (LawfulMemModel.wf_run o _ _ _ hwf h) (settled_run hf o hwf h ha)

/-- A constant read is settled. -/
theorem settled_const {α : Type} (a : Option α) : Settled μ (fun _ : Γ => a) :=
  fun _ _ _ _ h => h

/-- A fixed function of a settled read (a field of a settled record) is settled. -/
theorem settled_map {α γ : Type} {f : Γ → Option α} (hf : Settled μ f) (k : α → γ) :
    Settled μ (fun g => (f g).map k) := by
  intro g g' c hr h
  simp only [Option.map_eq_some_iff] at h ⊢
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, hf g g' a hr ha, rfl⟩

/-- A settled read followed by a fixed partial function is settled. -/
theorem settled_bind {α γ : Type} {f : Γ → Option α} (hf : Settled μ f) (k : α → Option γ) :
    Settled μ (fun g => (f g).bind k) := by
  intro g g' c hr h
  simp only at h ⊢
  cases hfg : f g with
  | none => rw [hfg] at h; cases h
  | some a => rw [hfg] at h; rw [hf g g' a hr hfg]; exact h

/-- **A settled read with a default keeps its value where it is defined**: `(f g).getD d` gives the
settled value there, which the rely keeps. Where `f g` is `none` the default is read, and it may
change into a defined value: the read with a default is not settled there. -/
theorem settled_getD {α : Type} {f : Γ → Option α} (hf : Settled μ f) {g g' : Γ}
    (hr : MemModel.GRel (μ := μ) g g') (h : (f g).isSome) (d : α) :
    (f g').getD d = (f g).getD d := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h
  rw [ha, hf g g' a hr ha]

end FVM.Memory
