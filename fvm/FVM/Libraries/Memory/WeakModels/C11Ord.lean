import FVM.Libraries.Concurrency.Model.Modes

/-!
# Five orderings of atomic accesses

Five orderings of an atomic access, relaxed, acquire, release, acquire-release and sequentially
consistent (`C11Ord`), and their classification for the graph models (`ModeClass`; docs: graphs and
models, "Access modes"; weak memory models, "The orderings of C11"). A language whose orderings are
these, or contain them, classifies its modes through this type rather than restating the
classification, and a language with orderings of its own (an ordering with no coherence, a scope)
keeps those beside it and maps the rest onto `C11Ord`.

* **Release** (`C11Ord.rel`): `release`, `acq_rel` and `seq_cst`, on a write, a read-modify-write
  or a fence.
* **Acquire** (`C11Ord.acq`): `acquire`, `acq_rel` and `seq_cst`, on a read, a read-modify-write
  or a fence.
* **Sequentially consistent** (`C11Ord.sc`): `seq_cst`.
* **Atomic**: every ordering. A plain access has no ordering: the modes of a language with plain
  and atomic accesses and these orderings are `Option C11Ord`, plain at `none`, classified by the
  instance on it (`ModeClass (Option C11Ord)`).

A consume ordering, which reads dependencies, is not one of them; a language that admits it maps it
onto `acquire`.

**Credits.** The five orderings and their classification are the memory orders of the C11
standard's atomics, the consume ordering aside (docs: credits, "Weak memory models").
-/

namespace FVM.Memory.WeakModels

open FVM.Concurrency

/-- **The five orderings** of an atomic access. -/
inductive C11Ord where
  /-- `memory_order_relaxed`: atomic, no synchronisation -/
  | relaxed
  /-- `memory_order_acquire` -/
  | acquire
  /-- `memory_order_release` -/
  | release
  /-- `memory_order_acq_rel` -/
  | acqRel
  /-- `memory_order_seq_cst` -/
  | seqCst
  deriving DecidableEq, Repr, Inhabited

namespace C11Ord

/-- Release semantics: `release`, `acq_rel`, `seq_cst`. -/
def rel : C11Ord → Bool
  | release | acqRel | seqCst => true
  | relaxed | acquire => false

/-- Acquire semantics: `acquire`, `acq_rel`, `seq_cst`. -/
def acq : C11Ord → Bool
  | acquire | acqRel | seqCst => true
  | relaxed | release => false

/-- Sequentially consistent: `seq_cst`. -/
def sc : C11Ord → Bool
  | seqCst => true
  | relaxed | acquire | release | acqRel => false

/-- **The orderings classified for the models**: every ordering is atomic; release, acquire and
sequential consistency as listed in the module doc. No two orderings are apart. -/
instance : ModeClass C11Ord where
  atomic _ := true
  rel := rel
  acq := acq
  sc := sc

/-- No two orderings are apart, so apartness is symmetric. -/
instance : ModeClass.ApartSymm C11Ord := .of_noApart fun _ _ => rfl

/-- A sequentially consistent ordering releases. -/
theorem sc_rel {o : C11Ord} (h : ModeClass.sc o = true) : ModeClass.rel o = true := by
  cases o <;> first | rfl | cases h

/-- A sequentially consistent ordering acquires. -/
theorem sc_acq {o : C11Ord} (h : ModeClass.sc o = true) : ModeClass.acq o = true := by
  cases o <;> first | rfl | cases h

/-- A releasing ordering is atomic. -/
theorem rel_atomic {o : C11Ord} (_ : ModeClass.rel o = true) : ModeClass.atomic o = true := rfl

/-- An acquiring ordering is atomic. -/
theorem acq_atomic {o : C11Ord} (_ : ModeClass.acq o = true) : ModeClass.atomic o = true := rfl

/-- **Plain and atomic accesses**: `none` is a plain access, neither atomic nor synchronising;
`some o` is classified as `o`. -/
instance : ModeClass (Option C11Ord) where
  atomic := Option.isSome
  rel m := m.any rel
  acq m := m.any acq
  sc m := m.any sc

/-- No two modes are apart, so apartness is symmetric. -/
instance : ModeClass.ApartSymm (Option C11Ord) := .of_noApart fun _ _ => rfl

/-- A sequentially consistent mode releases. -/
theorem opt_sc_rel {m : Option C11Ord} (h : ModeClass.sc m = true) : ModeClass.rel m = true := by
  cases m with
  | none => cases h
  | some o => exact sc_rel (o := o) h

/-- A sequentially consistent mode acquires. -/
theorem opt_sc_acq {m : Option C11Ord} (h : ModeClass.sc m = true) : ModeClass.acq m = true := by
  cases m with
  | none => cases h
  | some o => exact sc_acq (o := o) h

/-- A releasing mode is atomic. -/
theorem opt_rel_atomic {m : Option C11Ord} (h : ModeClass.rel m = true) :
    ModeClass.atomic m = true := by
  cases m with
  | none => cases h
  | some _ => rfl

/-- An acquiring mode is atomic. -/
theorem opt_acq_atomic {m : Option C11Ord} (h : ModeClass.acq m = true) :
    ModeClass.atomic m = true := by
  cases m with
  | none => cases h
  | some _ => rfl

end C11Ord

end FVM.Memory.WeakModels
