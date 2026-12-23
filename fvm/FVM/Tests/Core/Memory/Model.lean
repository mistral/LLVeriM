import FVM.Tests.Core.Memory.Toy

/-!
# Tests for `FVM.Core.Memory.Model`

On the toy memory of `FVM.Tests.Core.Memory.Toy` (the last item: on any handler):

* concrete runs from an empty state show each law's interesting case and each of the toy's error
  kinds (`kinds_occur`: `ub`, `trap`, `exhausted`; the toy has no `unsupported` error);
* the facts the type classes derive (`CoherentMemModel.fresh`, `ReadDetMemModel.readDet_symm`,
  `ReadDetMemModel.readDet_error`), at toy steps;
* the generic effect facts (`Footprint.empty`, `EffectAgree.of_id`, `EffectAgree.of_sameView`,
  `EffectAgree.of_pre`, `not_created`), at toy steps: the toy's allocation has the empty footprint,
  a load's effects agree with any state's of the same global part, a step that changes only the
  data outside the cells has agreeing effects, the agreement does not see that data, and a store
  creates no cell;
* what the laws cannot see: the all-global view (no cells, no records, `glob := id`, the invariant
  `True` and the rely that admits every move) of any handler satisfies the three type classes
  (`allGlobal_lawful`, `allGlobal_readDet`, `allGlobal_coherent`).
-/

namespace FVM.Tests.Core.Memory.Model

open FVM.Memory FVM.Tests.Core.Memory.Toy MemModel

/-! ## The laws are exercised

Concrete runs from an empty state `m0` (capacity 1, junk data `7`) show each law's interesting
case: a created block, cells created in an existing block under a written record, cells and a
record removed inside the write footprint, a state-dependent footprint, a strict move of the
global part, and each of the toy's error kinds. -/

/-- The empty state: no blocks, junk data, capacity one block. -/
def m0 : TM := ⟨fun _ => none, fun _ _ => 7, 0, 1⟩

/-- After `alloc 2`. -/
def m1 : TM := match TOp.run (.alloc 2) m0 with
  | .ok (_, m) => m
  | .error _ => m0

/-- After `alloc 2; grow 0 3 true`. -/
def m2 : TM := match TOp.run (.grow 0 3 true) m1 with
  | .ok (_, m) => m
  | .error _ => m1

/-- `alloc` creates a block (record and zeroed cells) that did not exist (`create_covered`,
right disjunct; `fresh`), and moves the global part strictly (`glob_rel`). -/
example : (TOp.run (.alloc 2) m0).isOk = true ∧ m0.len 0 = none ∧ m0.cell (0, 1) = none ∧
    m1.len 0 = some 2 ∧ m1.cell (0, 1) = some 0 ∧ m1.cell (0, 2) = none ∧
    (m0.next, m1.next) = (0, 1) := by decide

/-- `grow` writes the record of an existing block and creates cells in it (`create_covered`,
left disjunct: the block's record is in `wrecs`); old cells keep their value (`unchanged`). -/
example : m1.len 0 = some 2 ∧ m2.len 0 = some 5 ∧ m1.cell (0, 3) = none ∧
    m2.cell (0, 3) = some 0 ∧ m2.cell (0, 1) = m1.cell (0, 1) ∧
    (TOp.fp (.grow 0 3 true) m1).wrecs 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩ <;> decide

/-- `free` removes a block's cells and record, all inside its write footprint. -/
example : (match TOp.run (.free 0) m2 with
    | .ok (_, m) => (m.len 0, m.cell (0, 1))
    | .error _ => (some 0, some 0)) = (none, none) := by decide

/-- `loadChecked`'s footprint is state-dependent: in bounds it reads its cell, past the length
it does not. -/
example : (TOp.fp (.loadChecked (0, 1)) m1).reads (0, 1) ∧
    ¬ (TOp.fp (.loadChecked (0, 4)) m1).reads (0, 4) := by
  refine ⟨⟨rfl, 2, by decide, by decide⟩, ?_⟩
  rintro ⟨-, n, hn, hl⟩
  have : n = 2 := by
    have : m1.len 0 = some 2 := by decide
    rw [this] at hn; exact (Option.some.inj hn).symm
  subst this; exact absurd hl (by decide)

/-- **Each of the toy's error kinds occurs** (the toy has no `unsupported` error): a load with no
cell is `ub`, a checked load past the length traps, an allocation at capacity is `exhausted`. -/
theorem kinds_occur :
    (∃ e, TOp.run (.load (0, 0)) m0 = .error e ∧ TErr.kind e = .ub) ∧
    (∃ e, TOp.run (.loadChecked (0, 4)) m1 = .error e ∧ TErr.kind e = .trap) ∧
    (∃ e, TOp.run (.alloc 1) m1 = .error e ∧ TErr.kind e = .exhausted) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-! ## What the type classes derive -/

theorem m0_wf : Wf m0 := fun _ _ => rfl

theorem run_alloc_m0 : MemModel.run (μ := TM) (TOp.alloc 2) m0 = .ok (0, m1) := rfl

/-- `fresh`: the block that `alloc 2` creates in `m0` had no cells. -/
example : ∀ l : Nat × Nat, l.1 = 0 → cell? (μ := TM) m0 l = none :=
  CoherentMemModel.fresh (TOp.alloc 2) m0 m1 0 0 m0_wf run_alloc_m0 rfl rfl

/-- `m0` with other junk data: the same cells (none), the same global part. -/
def m0' : TM := ⟨fun _ => none, fun _ _ => 9, 0, 1⟩

/-- `readDet_error`: a load of a missing cell is `ub` in `m0`, so in every invariant state that
agrees with `m0` on the global part and on the load's read footprint. -/
example : TOp.run (.load (0, 0)) m0' = .error (.ub "load: no cell") :=
  ReadDetMemModel.readDet_error (μ := TM) (TOp.load (0, 0)) m0 m0' m0_wf (fun _ _ => rfl) rfl
    (fun l hl => by subst hl; rfl) (fun _ h => h.elim) _ rfl

/-- `readDet_symm`: the agreement read from the second state; here the footprints of
`alloc 2` at `m0` and `m0'` agree, and so do the responses. -/
example : TOp.fp (.alloc 2) m0 = TOp.fp (.alloc 2) m0' ∧
    OutcomeAgree (μ := TM) (TOp.fp (.alloc 2) m0') m0' m0 (TOp.run (.alloc 2) m0')
      (TOp.run (.alloc 2) m0) :=
  ReadDetMemModel.readDet_symm (μ := TM) (TOp.alloc 2) m0 m0' m0_wf (fun _ _ => rfl) rfl
    (fun _ h => h.elim) (fun _ h => h.elim)

/-! ## The generic effect facts -/

/-- The toy's allocation reads its decision off the global part: the empty footprint. -/
example (n : Nat) (m : TM) : TOp.fp (.alloc n) m = Footprint.empty := rfl

/-- `of_id`: a load changes nothing, so its effects agree with those of the same load in any
state with the same global part. -/
example (l : Nat × Nat) (m m₂ : TM) (hg : glob m = glob m₂) :
    EffectAgree (μ := TM) (TOp.fp (.load l) m) m m m₂ m₂ :=
  EffectAgree.of_id hg (fun _ h => h.elim) (fun _ h => h.elim)

/-- One block `0` of length 1 with data `d`: only `d 0 0` is a cell. -/
def mA (d : Nat → Nat → Nat) : TM := ⟨fun b => if b = 0 then some 1 else none, d, 1, 1⟩

/-- Two such states with the same cell `(0, 0)` have the same cells, whatever the other data. -/
theorem mA_cell {d d' : Nat → Nat → Nat} (h : d 0 0 = d' 0 0) :
    cell? (μ := TM) (mA d) = cell? (mA d') := by
  funext l
  obtain ⟨b, o⟩ := l
  show TM.cell (mA d) (b, o) = TM.cell (mA d') (b, o)
  by_cases hb : b = 0
  · subst hb
    by_cases ho : o < 1
    · obtain rfl : o = 0 := by omega
      simp [TM.cell, mA, h]
    · simp [TM.cell, mA, ho]
  · simp [TM.cell, mA, hb]

/-- `of_sameView`: a step that changes the state, `mA d` to `mA d'`, but only in the data outside
its one cell, keeps every cell and record; under a footprint that writes nothing, its effects agree
with those of any step that ends with the same global part. -/
example {d d' : Nat → Nat → Nat} (h0 : d 0 0 = d' 0 0) (m₂ m₂' : TM)
    (hg : glob (mA d') = glob m₂') :
    EffectAgree (μ := TM) Footprint.empty (mA d) (mA d') m₂ m₂' :=
  EffectAgree.of_sameView (mA_cell h0).symm rfl hg (fun _ h => h) (fun _ h => h)

/-- `of_pre`: agreeing effects do not see the data outside the cells of the pre-state. -/
example (f : Footprint Nat (Nat × Nat)) {d d' : Nat → Nat → Nat} (h0 : d 0 0 = d' 0 0)
    {m₁' a₂ m₂' : TM} (h : EffectAgree (μ := TM) f (mA d) m₁' a₂ m₂') :
    EffectAgree (μ := TM) f (mA d') m₁' a₂ m₂' :=
  h.of_pre (mA_cell h0) rfl (fun _ => rfl) (fun _ => rfl)

/-- A store keeps the lengths, hence which cells exist. -/
theorem store_keeps_cells (m : TM) (l : Nat × Nat) (w : Nat) (k : Nat × Nat) :
    (TM.cell { m with data := fun b o => if b = l.1 ∧ o = l.2 then w else m.data b o } k).isSome =
      (m.cell k).isSome := by
  simp only [TM.cell]
  cases m.len k.1 with
  | none => rfl
  | some n => by_cases hk : k.2 < n <;> simp [hk]

/-- `not_created`: a store creates no cell. -/
example (m : TM) (l k : Nat × Nat) (w : Nat) (h₁ : cell? (μ := TM) m k = none)
    (h₂ : (TM.cell { m with data := fun b o => if b = l.1 ∧ o = l.2 then w else m.data b o }
      k).isSome) : False :=
  not_created (μ := TM) (store_keeps_cells m l w) h₁ h₂


/-! ## The laws see only cells, records and the global part

With no cells, no records and the whole state as its global part (`glob := id`), every
deterministic handler on every state type satisfies the three type classes once the invariant is
`True` and the rely admits every move: read determinism relates each state only to itself, and the
laws on cells, records and coherence have nothing to constrain. This is why an instance keeps in
`glob` only what it cannot separate into cells and records. -/

/-- The all-global view of a handler on a state type `μ`: no cells, no records, the whole state
global, the invariant and the rely trivial, empty footprints. -/
@[reducible] def allGlobal (μ : Type) {Op : Type → Type} {Err : Type}
    (handler : {β : Type} → Op β → μ → Except Err (β × μ)) (s₀ : μ) (cls : Err → ErrKind) :
    MemModel μ Unit Unit Unit Unit μ Op Err where
  blkOf _ := ()
  run := handler
  init := s₀
  cell? _ _ := none
  info? _ _ := none
  glob s := s
  fp _ _ := Footprint.empty
  Wf _ := True
  GRel _ _ := True
  kind := cls

section AllGlobal

variable (μ : Type) {Op : Type → Type} {Err : Type}
  (handler : {β : Type} → Op β → μ → Except Err (β × μ)) (s₀ : μ) (cls : Err → ErrKind)

/-- The all-global view is lawful: no cell or record to keep, and the rely admits every move of
the global part. -/
theorem allGlobal_lawful : @LawfulMemModel μ _ _ _ _ _ _ _ (allGlobal μ handler s₀ cls) :=
  @LawfulMemModel.mk μ _ _ _ _ _ _ _ (allGlobal μ handler s₀ cls) trivial
    (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ hs => by cases hs)
    (fun _ _ _ _ _ _ _ _ hs => by cases hs)
    (fun _ _ _ _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ _ _ => trivial)

/-- **Read determinism is vacuous when `glob` is injective**: two states with the same global part
are the same state, so the law holds for every handler. -/
theorem allGlobal_readDet :
    @ReadDetMemModel μ _ _ _ _ _ _ _ (allGlobal μ handler s₀ cls)
      (allGlobal_lawful μ handler s₀ cls) := by
  letI := allGlobal μ handler s₀ cls
  letI : LawfulMemModel μ := allGlobal_lawful μ handler s₀ cls
  refine ⟨fun o m₁ m₂ _ _ hg _ _ => ?_⟩
  have h : m₁ = m₂ := hg
  subst h
  refine ⟨rfl, ?_⟩
  generalize MemModel.run o m₁ = r
  cases r with
  | error e => exact (rfl : e = e)
  | ok p =>
    obtain ⟨v, m'⟩ := p
    exact ⟨rfl, ⟨rfl, fun _ h => False.elim h, fun _ h => False.elim h,
      fun _ h _ => ⟨h, rfl⟩, fun _ h _ => ⟨h, rfl⟩⟩⟩

/-- The all-global view is coherent: there is no cell. -/
theorem allGlobal_coherent : @CoherentMemModel μ _ _ _ _ _ _ _ (allGlobal μ handler s₀ cls) :=
  @CoherentMemModel.mk μ _ _ _ _ _ _ _ (allGlobal μ handler s₀ cls)
    (fun _ _ _ _ _ _ _ _ hs => by cases hs) (fun _ _ _ hs => by cases hs)

end AllGlobal

end FVM.Tests.Core.Memory.Model
