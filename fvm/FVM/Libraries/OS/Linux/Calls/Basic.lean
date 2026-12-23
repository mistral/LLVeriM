import FVM.Libraries.OS.Spec
import FVM.Libraries.OS.Linux.X86_64

/-!
# The calls of x86-64 Linux: what their sections share

A system call of the kernel's table runs as a sequence of kernel critical sections, each one step
of its thread: after a section the call returns, goes on with its next section in a later step,
ends its thread or its process, or reaches a case the library does not model (`Next`). Each call
family names where it is between two sections by a phase of its own, and gives the section of each
phase; the table joins the families' phases into one type and their sections into one
specification (`Spec.select`, `Spec.mapResult`) (docs: operating system, "The kernel's table").
Provisional: a release may change it without an alias (CONTRIBUTING, "Stability tiers").

* **Arguments as the kernel takes them.** The kernel receives each argument as a 64-bit word and
  reads it at its declared type: a 32-bit argument from the word's low half, a signed one in two's
  complement (`unsigned32`, `signed32`, `signed64`).
* **A description's life.** A description's reference count (`Word.referenceCount`) counts its
  references while it lives; the last reference dropped marks it dead (`deadCount`), and the state
  forgets the description (`State.dropDescription`).
* **Shared helpers** for the transitions: a transition with no store, copy or event (`give`), a
  slot's value read as a description (`slotDescription`), and the slot freed (`State.freeSlot`).

The constants are Linux v6.18.66's, as the module `FVM.Libraries.OS.Linux.X86_64` gives them.
-/

namespace FVM.OS

variable {X A P R R' : Type}

/-- The outcome with its result mapped by `f`; its stores, copy and events kept. -/
def Outcome.mapResult (f : R → R') (o : Outcome P R) : Outcome P R' :=
  { result := f o.result, puts := o.puts, copyOut := o.copyOut, events := o.events }

/-- **A transition with nothing besides**: the state `s` and the result `r`, with no store, no
copy out and no event. -/
def give (s : State X) (r : R) : State X × Outcome P R := (s, { result := r })

namespace Spec

/-- **A section with its results mapped** by `f`: the same touches, copies and answers. -/
def mapResult (f : R → R') (sp : Spec X A P R) : Spec X A P R' where
  locks := sp.locks
  peeks := sp.peeks
  copyIn := sp.copyIn
  update := sp.update
  ask := sp.ask
  step a ans seen s := ((sp.step a ans seen s).1, (sp.step a ans seen s).2.mapResult f)
  ready := sp.ready

/-- **A section chosen by its argument**: on argument `a`, the section `pick a`, whose own
argument is spent. The table runs every call through one specification of this form, its argument
the call's phase. -/
def select (pick : A → Spec X Unit P R) : Spec X A P R where
  locks a s := (pick a).locks () s
  peeks a s := (pick a).peeks () s
  copyIn a s vs := (pick a).copyIn () s vs
  update a s vs := (pick a).update () s vs
  ask a s vs := (pick a).ask () s vs
  step a ans seen s := (pick a).step () ans seen s
  ready a s := (pick a).ready () s

/-- Mapping the results keeps the touches fitting. -/
theorem TouchesOk.mapResult {sp : Spec X A P R} (h : sp.TouchesOk) (f : R → R') :
    (sp.mapResult f).TouchesOk :=
  ⟨h.1, h.2.1, fun a ans seen s p hp => h.2.2 a ans seen s p hp⟩

/-- **A section chosen by its argument fits** when each section it chooses fits. -/
theorem TouchesOk.select {pick : A → Spec X Unit P R} (h : ∀ a, (pick a).TouchesOk) :
    (select pick).TouchesOk :=
  ⟨fun a s w hw => (h a).1 () s w hw, fun a s vs u hu => (h a).2.1 () s vs u hu,
    fun a ans seen s p hp => (h a).2.2 () ans seen s p hp⟩

/-- **A section with no lock, no update and no store fits.** -/
theorem TouchesOk.of_quiet {sp : Spec X A P R} (hl : ∀ a s, sp.locks a s = [])
    (hu : ∀ a s vs, sp.update a s vs = none)
    (hp : ∀ a ans seen s, (sp.step a ans seen s).2.puts = []) : sp.TouchesOk :=
  ⟨fun a s w hw => by simp [hl a s] at hw, fun a s vs u h => by simp [hu a s vs] at h,
    fun a ans seen s p h => by simp [hp a ans seen s] at h⟩

end Spec

namespace State

variable {X : Type}

/-- Slot `k` of the descriptor table freed. -/
def freeSlot (s : State X) (k : Nat) : State X := { s with slots := s.slots.set k .free }

/-- **Description `d`'s record replaced by `e`**, if the state has the description; a call
changes a description it found and never makes one. -/
def setDescription (s : State X) (d : Nat) (e : Description) : State X :=
  { s with descriptions := s.descriptions.map fun x => if x.1 = d then (d, e) else x }

/-- **Description `d` forgotten**, once its last reference is dropped. -/
def dropDescription (s : State X) (d : Nat) : State X :=
  { s with descriptions := s.descriptions.filter (·.1 != d) }

/-- The ids of the state's descriptions, in order. -/
def descriptionIds (s : State X) : List Nat := s.descriptions.map (·.1)

@[simp] theorem descriptionIds_freeSlot (s : State X) (k : Nat) :
    (s.freeSlot k).descriptionIds = s.descriptionIds := rfl

@[simp] theorem descriptionIds_setDescription (s : State X) (d : Nat) (e : Description) :
    (s.setDescription d e).descriptionIds = s.descriptionIds := by
  simp only [descriptionIds, setDescription, List.map_map]
  congr 1
  funext x
  by_cases h : x.1 = d <;> simp [h]

/-- Forgetting a description keeps the others' ids, in order. -/
theorem descriptionIds_dropDescription (s : State X) (d : Nat) :
    (s.dropDescription d).descriptionIds.Sublist s.descriptionIds :=
  List.filter_sublist.map _

/-- **State `s'` is kept from state `s`**: the same versions, next id and extension, and no
description whose id `s` did not have. A section whose transitions keep their states so writes
versions only through the runner, takes no id, and makes no description. -/
def KeptFrom (s' s : State X) : Prop :=
  s'.versions = s.versions ∧ s'.next = s.next ∧ s'.extension = s.extension ∧
    s'.descriptionIds.Sublist s.descriptionIds

@[simp] theorem KeptFrom.refl (s : State X) : s.KeptFrom s :=
  ⟨rfl, rfl, rfl, List.Sublist.refl _⟩

@[simp] theorem KeptFrom.freeSlot {s t : State X} (h : s.KeptFrom t) (k : Nat) :
    (s.freeSlot k).KeptFrom t := h

@[simp] theorem KeptFrom.setDescription {s t : State X} (h : s.KeptFrom t) (d : Nat)
    (e : Description) : (s.setDescription d e).KeptFrom t := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [descriptionIds_setDescription]
  exact h.2.2.2

@[simp] theorem KeptFrom.dropDescription {s t : State X} (h : s.KeptFrom t) (d : Nat) :
    (s.dropDescription d).KeptFrom t :=
  ⟨h.1, h.2.1, h.2.2.1, (descriptionIds_dropDescription s d).trans h.2.2.2⟩

end State

namespace Spec

/-- **A section keeps the state's frame**: each transition's state is kept from the state it
starts from (`State.KeptFrom`). -/
def KeepsFrame (sp : Spec X A P R) : Prop :=
  ∀ a ans seen s, (sp.step a ans seen s).1.KeptFrom s

theorem KeepsFrame.mapResult {sp : Spec X A P R} (h : sp.KeepsFrame) (f : R → R') :
    (sp.mapResult f).KeepsFrame := h

theorem KeepsFrame.select {pick : A → Spec X Unit P R} (h : ∀ a, (pick a).KeepsFrame) :
    (select pick).KeepsFrame := fun a ans seen s => h a () ans seen s

/-- **A transition with nothing besides keeps the frame** of a state kept from the start. -/
@[simp] theorem give_keptFrom {s t : State X} (h : s.KeptFrom t) (r : R) :
    (give (P := P) s r).1.KeptFrom t := h

end Spec

/-- **The description a slot's value names**: a slot holds one plus the description's id, `0` when
empty (`State.wordValue`). -/
def slotDescription (v : Int) : Option Nat := if v ≤ 0 then none else some (v.toNat - 1)

@[simp] theorem slotDescription_succ (d : Nat) : slotDescription ((d : Int) + 1) = some d := by
  unfold slotDescription
  split
  · omega
  · congr 1

namespace Linux

/-- **What a call does after a section**, over the call's phases `C`. -/
inductive Next (C : Type) where
  /-- the call returns `r` -/
  | done (r : Result)
  /-- the call goes on with the section of phase `c`, in a later step -/
  | step (c : C)
  /-- the calling thread ends, with exit status `status` -/
  | exitThread (status : Nat)
  /-- the process ends, with exit status `status`: every thread ends -/
  | exitGroup (status : Nat)
  /-- a case the library does not model: the instance answers it as it answers what it does not
  model -/
  | unsupported
  deriving DecidableEq, Repr

namespace Next

variable {C C' : Type}

/-- The call fails with error number `n`. -/
def fail (n : Nat) : Next C := .done (.error ⟨n⟩)

/-- The phases mapped by `f`. -/
def map (f : C → C') : Next C → Next C'
  | done r => done r
  | step c => step (f c)
  | exitThread n => exitThread n
  | exitGroup n => exitGroup n
  | unsupported => unsupported

end Next

/-! ## Arguments as the kernel reads them -/

/-- **A 32-bit unsigned argument**: the low 32 bits of the argument's word. -/
def unsigned32 (w : Nat) : Nat := w % 2 ^ 32

/-- **A 32-bit signed argument**: the low 32 bits of the word, in two's complement. -/
def signed32 (w : Nat) : Int :=
  if w % 2 ^ 32 < 2 ^ 31 then w % 2 ^ 32 else (w % 2 ^ 32 : Int) - 2 ^ 32

/-- **A 64-bit signed argument**: the word, in two's complement. -/
def signed64 (w : Nat) : Int :=
  if w % 2 ^ 64 < 2 ^ 63 then w % 2 ^ 64 else (w % 2 ^ 64 : Int) - 2 ^ 64

/-- **The largest signed 64-bit value**, `2 ^ 63 - 1`: the largest count a call may be asked for
before its sign is tested, and the largest offset of a file (`MAX_LFS_FILESIZE`). -/
def largestSigned : Nat := 2 ^ 63 - 1

/-- **The reference count of a dead description**: Linux keeps the count minus one and marks a
released description `FILE_REF_DEAD`, `0xE000000000000000` (`include/linux/file_ref.h:35`); here
the count itself, that value plus one, read as a signed 64-bit value. A count below `0` is dead: a
lookup's increment that reads it fails, and one that reads `0`, no reference, takes a reference
(`include/linux/file_ref.h:78-108`). -/
def deadCount : Int := -(2 ^ 61) + 1

end Linux

end FVM.OS
