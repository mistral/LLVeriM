import FVM.Core.Machine.Frame
import FVM.Core.IterMorph

/-!
# Changing the monad under a frame semantics (docs: machine layer, "FVM.Core.Machine.Morph")

A monad morphism `φ : m → n` (`IterMorph`, `FVM/Core/IterMorph.lean`) maps a frame semantics over
`m` to one over `n`, componentwise (`FrameSem.map`), and commutes with one machine step, the
machine and the big step (`mstep_map`, `runM_map`, `callBig_map`). Two instances matter:

* **fixing the reader** (`FrameSem.at`): `(runM F s).run r = runM (F.at r) s`, so a theorem proved
  for an arbitrary frame semantics in a reader-free monad holds for `ReaderT ρ m` pointwise in the
  reader value, an oracle for instance (`mstep_run_reader`, `runM_run_reader`,
  `callBig_run_reader`; docs: machine layer, "Fixing the reader");
* **erasure**: a morphism that forgets the stream of a run that never ends (from a base that keeps
  it to the log base `LogBase Ev`, events in the state) carries the machine and the big step over
  the richer monad to those over the poorer one.
-/

open Lean.Order

namespace FVM

variable {C Fr R : Type}

/-- The frame semantics with every primitive mapped by `φ`. -/
def FrameSem.map {m n : Type → Type} (φ : ∀ α, m α → n α) (F : FrameSem m C Fr R) :
    FrameSem n C Fr R where
  init c := φ _ (F.init c)
  fstep fr := φ _ (F.fstep fr)
  resume fr r := φ _ (F.resume fr r)

section Morph
variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
variable [∀ α, CCPO (m α)] [∀ α, CCPO (n α)]
variable {φ : ∀ α, m α → n α}

/-- A monad morphism commutes with `<$>`. -/
theorem IterMorph.map_map (h : IterMorph φ) {α β : Type} (g : α → β) (x : m α) :
    φ β (g <$> x) = g <$> φ α x := by
  rw [← bind_pure_comp, h.map_bind, ← bind_pure_comp]
  congr 1; funext a; exact h.map_pure _


/-- One machine step, mapped, is the mapped semantics' step. -/
theorem mstep_map (h : IterMorph φ) (F : FrameSem m C Fr R) (s : MState C Fr R) :
    φ _ (mstep F s) = mstep (F.map φ) s := by
  match s with
  | .call c st => exact h.map_map _ _
  | .exec fr st => exact h.map_map _ _
  | .ret r [] => exact h.map_pure _
  | .ret r (susp :: st) => exact h.map_map _ _

variable [MonoBind m] [MonoBind n]

/-- **A monad morphism commutes with the machine.** -/
theorem runM_map (h : IterMorph φ) (F : FrameSem m C Fr R) (s : MState C Fr R) :
    φ R (runM F s) = runM (F.map φ) s := by
  unfold runM
  rw [h.map_iter]
  congr 1; funext s; exact mstep_map h F s

/-- **A monad morphism commutes with the big step**, through machine = big step on both sides. -/
theorem callBig_map [BindAdm m] [BindAdm n] (h : IterMorph φ) (F : FrameSem m C Fr R) (c : C) :
    φ R (callBig F c) = callBig (F.map φ) c := by
  rw [← runM_call_nil, runM_map h, runM_call_nil]

end Morph

/-! ## Fixing the reader value -/

section Reader
variable {ρ : Type} {m : Type → Type}

/-- A frame semantics in `ReaderT ρ m`, specialised at one reader value. -/
abbrev FrameSem.at (F : FrameSem (ReaderT ρ m) C Fr R) (r : ρ) : FrameSem m C Fr R :=
  F.map (fun _ x => x.run r)

@[simp] theorem FrameSem.at_init (F : FrameSem (ReaderT ρ m) C Fr R) (r : ρ) (c : C) :
    (F.at r).init c = (F.init c).run r := rfl
@[simp] theorem FrameSem.at_fstep (F : FrameSem (ReaderT ρ m) C Fr R) (r : ρ) (fr : Fr) :
    (F.at r).fstep fr = (F.fstep fr).run r := rfl
@[simp] theorem FrameSem.at_resume (F : FrameSem (ReaderT ρ m) C Fr R) (r : ρ) (fr : Fr) (x : R) :
    (F.at r).resume fr x = (F.resume fr x).run r := rfl

/-- **One machine step at a fixed reader value is the specialisation's step** (`mstep_map`). -/
theorem mstep_run_reader [Monad m] [LawfulMonad m] [∀ α, CCPO (m α)]
    (F : FrameSem (ReaderT ρ m) C Fr R) (r : ρ) (s : MState C Fr R) :
    (mstep F s).run r = mstep (F.at r) s :=
  mstep_map (_root_.ReaderT.run_iterMorph r) F s

variable [Monad m] [LawfulMonad m] [∀ α, CCPO (m α)] [MonoBind m]

/-- **The machine at a fixed reader value is the reader-free machine of the specialisation.** -/
theorem runM_run_reader (F : FrameSem (ReaderT ρ m) C Fr R) (r : ρ) (s : MState C Fr R) :
    (runM F s).run r = runM (F.at r) s :=
  runM_map (_root_.ReaderT.run_iterMorph r) F s

/-- **... and so is the big step.** -/
theorem callBig_run_reader [BindAdm m] (F : FrameSem (ReaderT ρ m) C Fr R) (r : ρ) (c : C) :
    (callBig F c).run r = callBig (F.at r) c :=
  callBig_map (_root_.ReaderT.run_iterMorph r) F c

end Reader

end FVM
