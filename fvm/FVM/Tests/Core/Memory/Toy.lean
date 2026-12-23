import FVM.Core.Memory.Model

/-!
# A toy lawful instance of the memory interface

The memory model of the memory layer's tests: the laws of `FVM.Core.Memory.Model` are satisfiable
non-vacuously (`lawful`, `readDet`, `coherent`; the invariant holds of `init`, the empty memory),
with a block memory with a load, a bounds-checked load that traps, a store, an allocation that
creates a block and can be exhausted, a `grow` that writes a record and creates cells in an
existing block (the oracle answer `ok` is an argument of the operation), and a `free` that removes
a block's cells and record inside its write footprint. A test-support module:
`FVM.Tests.Core.Memory.Model` runs the toy and exercises each law, `FVM.Tests.Core.Memory.Bridge`
derives the toy's `LocalG` specs.

The toy's `free` erases the block's record. An instance that must own the fact that a block was
freed should keep a tombstone record instead (such as `Info := Option Nat`, `none` = freed); the
frame laws are indifferent to the choice.
-/

namespace FVM.Tests.Core.Memory.Toy

open FVM.Memory

/-! ## The toy

Blocks `b : Nat` with a length record `len b : Option Nat`; the cells of an existing block are the
offsets less than its length; blocks are allocated in order (`next`) up to a capacity `cap`, both in
the global part. -/

/-- The toy state. `data` is total; only offsets less than a block's length are cells. -/
structure TM where
  len : Nat → Option Nat
  data : Nat → Nat → Nat
  next : Nat
  cap : Nat

/-- A cell's content. -/
def TM.cell (m : TM) (l : Nat × Nat) : Option Nat :=
  match m.len l.1 with
  | some n => if l.2 < n then some (m.data l.1 l.2) else none
  | none => none

/-- Toy errors. -/
inductive TErr where
  | ub (why : String)
  | trap
  | oom
  deriving DecidableEq

/-- Toy operations. -/
inductive TOp : Type → Type where
  /-- read a cell; UB if there is none -/
  | load (l : Nat × Nat) : TOp Nat
  /-- read a cell of an existing block; trap past its length -/
  | loadChecked (l : Nat × Nat) : TOp Nat
  /-- write a cell; UB if there is none -/
  | store (l : Nat × Nat) (v : Nat) : TOp Unit
  /-- create block `next` with `n` zero cells; exhausted at capacity -/
  | alloc (n : Nat) : TOp Nat
  /-- grow an existing block by `k` zero cells if the oracle answer `ok` says so -/
  | grow (b k : Nat) (ok : Bool) : TOp Bool
  /-- remove a block, its cells and its record -/
  | free (b : Nat) : TOp Unit

/-- The handler. -/
def TOp.run : {β : Type} → TOp β → TM → Except TErr (β × TM)
  | _, .load l, m =>
    match m.cell l with
    | some x => .ok (x, m)
    | none => .error (.ub "load: no cell")
  | _, .loadChecked l, m =>
    match m.len l.1 with
    | none => .error (.ub "loadChecked: no block")
    | some n => if l.2 < n then .ok (m.data l.1 l.2, m) else .error .trap
  | _, .store l v, m =>
    match m.cell l with
    | some _ => .ok ((), { m with data := fun b o => if b = l.1 ∧ o = l.2 then v else m.data b o })
    | none => .error (.ub "store: no cell")
  | _, .alloc n, m =>
    if m.next < m.cap then
      .ok (m.next, { m with
        len := fun b => if b = m.next then some n else m.len b
        data := fun b o => if b = m.next then 0 else m.data b o
        next := m.next + 1 })
    else .error .oom
  | _, .grow b k ok, m =>
    match m.len b with
    | none => .error (.ub "grow: no block")
    | some n =>
      if ok then
        .ok (true, { m with
          len := fun b' => if b' = b then some (n + k) else m.len b'
          data := fun b' o => if b' = b ∧ n ≤ o then 0 else m.data b' o })
      else .ok (false, m)
  | _, .free b, m =>
    match m.len b with
    | none => .error (.ub "free: no block")
    | some _ => .ok ((), { m with len := fun b' => if b' = b then none else m.len b' })

/-- Footprints. `loadChecked`'s is state-dependent: it reads its cell only when in bounds.
`free`'s writes exactly the existing cells of the block: an absent item can never be covered, so a
footprint naming the block's absent cells would leave `free` with no `Covers`, hence no `SpecAt`,
at any state. `load`'s and `store`'s name their cell at every state, also where it is absent;
there they are undefined behaviour and need no spec. -/
def TOp.fp : {β : Type} → TOp β → TM → Footprint Nat (Nat × Nat)
  | _, .load l, _ => ⟨(· = l), fun _ => False, fun _ => False, fun _ => False⟩
  | _, .loadChecked l, m =>
    ⟨fun k => k = l ∧ ∃ n, m.len l.1 = some n ∧ l.2 < n, fun _ => False, (· = l.1), fun _ => False⟩
  | _, .store l _, _ => ⟨(· = l), (· = l), fun _ => False, fun _ => False⟩
  | _, .alloc _, _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  | _, .grow b _ _, _ => ⟨fun _ => False, fun _ => False, (· = b), (· = b)⟩
  | _, .free b, m =>
    ⟨fun _ => False, fun l => l.1 = b ∧ ∃ n, m.len b = some n ∧ l.2 < n, (· = b), (· = b)⟩

/-- Error kinds. -/
def TErr.kind : TErr → ErrKind
  | .ub _ => .ub
  | .trap => .trap
  | .oom => .exhausted

/-- The toy memory model: global part `(next, cap)`, rely "`next` only grows, `cap` fixed",
invariant "no block numbered `next` or more", initial state the empty memory of capacity 1. -/
instance inst : MemModel TM Nat (Nat × Nat) Nat Nat (Nat × Nat) TOp TErr where
  blkOf l := l.1
  run := TOp.run
  init := ⟨fun _ => none, fun _ _ => 0, 0, 1⟩
  cell? := TM.cell
  info? m b := m.len b
  glob m := (m.next, m.cap)
  fp := TOp.fp
  Wf m := ∀ b, m.next ≤ b → m.len b = none
  GRel g g' := g.1 ≤ g'.1 ∧ g'.2 = g.2
  kind := TErr.kind

/-! ### The toy's laws -/

/-- The toy invariant, unfolded. -/
def TWf (m : TM) : Prop := ∀ b, m.next ≤ b → m.len b = none

theorem cell_isSome {m : TM} {l : Nat × Nat} :
    (m.cell l).isSome ↔ ∃ n, m.len l.1 = some n ∧ l.2 < n := by
  unfold TM.cell
  cases h : m.len l.1 with
  | none => simp
  | some n => by_cases hl : l.2 < n <;> simp [hl]

theorem cell_eq_none {m : TM} {l : Nat × Nat} :
    m.cell l = none ↔ ∀ n, m.len l.1 = some n → n ≤ l.2 := by
  rw [← Option.not_isSome_iff_eq_none, cell_isSome]
  constructor
  · intro h n hn; exact Nat.le_of_not_lt fun hl => h ⟨n, hn, hl⟩
  · rintro h ⟨n, hn, hl⟩; exact absurd hl (Nat.not_lt_of_le (h n hn))

theorem cell_of {m : TM} {l : Nat × Nat} {n : Nat} (h : m.len l.1 = some n) :
    m.cell l = if l.2 < n then some (m.data l.1 l.2) else none := by
  simp [TM.cell, h]

/-- Two states with the same lengths have the same cells where they agree on data. -/
theorem cell_none_of_len {m m' : TM} {l : Nat × Nat} (hlen : m'.len = m.len)
    (h : m.cell l = none) : m'.cell l = none := by
  rw [cell_eq_none] at h ⊢; rw [hlen]; exact h

/-! Successful steps, operation by operation. -/

theorem run_load_ok {l : Nat × Nat} {m m' : TM} {v : Nat}
    (h : TOp.run (.load l) m = .ok (v, m')) : m.cell l = some v ∧ m' = m := by
  cases hc : m.cell l <;> simp [TOp.run, hc] at h
  obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem run_loadChecked_ok {l : Nat × Nat} {m m' : TM} {v : Nat}
    (h : TOp.run (.loadChecked l) m = .ok (v, m')) : m' = m := by
  cases hn : m.len l.1 with
  | none => simp [TOp.run, hn] at h
  | some n =>
    simp only [TOp.run, hn] at h
    split at h
    · cases h; rfl
    · cases h

theorem run_store_ok {l : Nat × Nat} {w : Nat} {m m' : TM} {v : Unit}
    (h : TOp.run (.store l w) m = .ok (v, m')) : (m.cell l).isSome ∧
      m' = { m with data := fun b o => if b = l.1 ∧ o = l.2 then w else m.data b o } := by
  cases hc : m.cell l <;> simp [TOp.run, hc] at h
  exact ⟨rfl, h.symm⟩

theorem run_alloc_ok {n : Nat} {m m' : TM} {v : Nat}
    (h : TOp.run (.alloc n) m = .ok (v, m')) : m.next < m.cap ∧ v = m.next ∧
      m' = { m with
        len := fun b => if b = m.next then some n else m.len b
        data := fun b o => if b = m.next then 0 else m.data b o
        next := m.next + 1 } := by
  simp only [TOp.run] at h
  split at h
  · cases h; exact ⟨‹_›, rfl, rfl⟩
  · cases h

theorem run_grow_ok {b k : Nat} {ok : Bool} {m m' : TM} {v : Bool}
    (h : TOp.run (.grow b k ok) m = .ok (v, m')) : ∃ n, m.len b = some n ∧ v = ok ∧
      m' = (if ok then { m with
          len := fun b' => if b' = b then some (n + k) else m.len b'
          data := fun b' o => if b' = b ∧ n ≤ o then 0 else m.data b' o } else m) := by
  cases hn : m.len b with
  | none => simp [TOp.run, hn] at h
  | some n =>
    refine ⟨n, rfl, ?_⟩
    cases ok <;> simp [TOp.run, hn] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp

theorem run_free_ok {b : Nat} {m m' : TM} {v : Unit}
    (h : TOp.run (.free b) m = .ok (v, m')) : (m.len b).isSome ∧
      m' = { m with len := fun b' => if b' = b then none else m.len b' } := by
  cases hn : m.len b <;> simp [TOp.run, hn] at h
  exact ⟨rfl, h.symm⟩

theorem toy_wf_run {β : Type} (o : TOp β) (m m' : TM) (v : β) (hwf : TWf m)
    (h : TOp.run o m = .ok (v, m')) : TWf m' := by
  cases o with
  | load l => obtain ⟨-, rfl⟩ := run_load_ok h; exact hwf
  | loadChecked l => obtain rfl := run_loadChecked_ok h; exact hwf
  | store l w => obtain ⟨-, rfl⟩ := run_store_ok h; exact hwf
  | alloc n =>
    obtain ⟨-, -, rfl⟩ := run_alloc_ok h
    intro b hb
    have hne : b ≠ m.next := by simp at hb; omega
    simp only [hne, ↓reduceIte]; exact hwf b (by simp at hb; omega)
  | grow b k ok =>
    obtain ⟨n, hn, -, rfl⟩ := run_grow_ok h
    cases ok
    · exact hwf
    · intro b' hb'
      have hne : b' ≠ b := fun he => by subst he; rw [hwf _ hb'] at hn; cases hn
      simp only [hne, ↓reduceIte]; exact hwf b' hb'
  | free b =>
    obtain ⟨-, rfl⟩ := run_free_ok h
    intro b' hb'
    show (if b' = b then none else m.len b') = none
    split
    · rfl
    · exact hwf b' hb'

theorem toy_unchanged {β : Type} (o : TOp β) (m m' : TM) (v : β) (l : Nat × Nat)
    (hwf : TWf m) (h : TOp.run o m = .ok (v, m')) (hw : ¬ (TOp.fp o m).wcells l)
    (hs : (m.cell l).isSome) : m'.cell l = m.cell l := by
  obtain ⟨n, hn, hl⟩ := cell_isSome.1 hs
  cases o with
  | load l0 => obtain ⟨-, rfl⟩ := run_load_ok h; rfl
  | loadChecked l0 => obtain rfl := run_loadChecked_ok h; rfl
  | store l0 w =>
    obtain ⟨-, rfl⟩ := run_store_ok h
    have hne : ¬ (l.1 = l0.1 ∧ l.2 = l0.2) := fun ⟨h1, h2⟩ => hw (Prod.ext h1 h2)
    simp [TM.cell, hn, hl, hne]
  | alloc k =>
    obtain ⟨-, -, rfl⟩ := run_alloc_ok h
    have hne : l.1 ≠ m.next := fun he => by
      have := hwf l.1 (Nat.le_of_eq he.symm); rw [hn] at this; cases this
    simp [TM.cell, hn, hl, hne]
  | grow b k ok =>
    obtain ⟨n', hn', -, rfl⟩ := run_grow_ok h
    cases ok
    · rfl
    · by_cases hb : l.1 = b
      · subst hb; rw [hn] at hn'; cases hn'
        have : ¬ n ≤ l.2 := Nat.not_le_of_lt hl
        simp [TM.cell, hn, hl, this, Nat.lt_add_right k hl]
      · simp [TM.cell, hb]
  | free b =>
    obtain ⟨-, rfl⟩ := run_free_ok h
    have hb : l.1 ≠ b := fun he => hw ⟨he, n, he ▸ hn, hl⟩
    simp [TM.cell, hb]

theorem toy_unchangedRec {β : Type} (o : TOp β) (m m' : TM) (v : β) (b : Nat)
    (hwf : TWf m) (h : TOp.run o m = .ok (v, m')) (hw : ¬ (TOp.fp o m).wrecs b)
    (hs : (m.len b).isSome) : m'.len b = m.len b := by
  cases o with
  | load l0 => obtain ⟨-, rfl⟩ := run_load_ok h; rfl
  | loadChecked l0 => obtain rfl := run_loadChecked_ok h; rfl
  | store l0 w => obtain ⟨-, rfl⟩ := run_store_ok h; rfl
  | alloc k =>
    obtain ⟨-, -, rfl⟩ := run_alloc_ok h
    have hne : b ≠ m.next := fun he => by
      have := hwf b (Nat.le_of_eq he.symm); rw [this] at hs; cases hs
    simp [hne]
  | grow b0 k ok =>
    obtain ⟨n', -, -, rfl⟩ := run_grow_ok h
    have hb : b ≠ b0 := hw
    cases ok
    · rfl
    · simp [hb]
  | free b0 =>
    obtain ⟨-, rfl⟩ := run_free_ok h
    have hb : b ≠ b0 := hw
    simp [hb]

theorem toy_create_covered {β : Type} (o : TOp β) (m m' : TM) (v : β) (l : Nat × Nat)
    (hwf : TWf m) (h : TOp.run o m = .ok (v, m')) (hn : m.cell l = none)
    (hs : (m'.cell l).isSome) : (TOp.fp o m).wrecs l.1 ∨ m.len l.1 = none := by
  cases o with
  | load l0 => obtain ⟨-, rfl⟩ := run_load_ok h; rw [hn] at hs; cases hs
  | loadChecked l0 => obtain rfl := run_loadChecked_ok h; rw [hn] at hs; cases hs
  | store l0 w =>
    obtain ⟨-, rfl⟩ := run_store_ok h
    rw [Option.isSome_iff_ne_none] at hs; exact (hs (cell_none_of_len (m := m) rfl hn)).elim
  | alloc k =>
    obtain ⟨-, -, rfl⟩ := run_alloc_ok h
    right
    by_cases he : l.1 = m.next
    · rw [he]; exact hwf _ (Nat.le_refl _)
    · exfalso
      obtain ⟨n, hn', hl⟩ := cell_isSome.1 hs
      simp only [he, ↓reduceIte] at hn'
      rw [cell_eq_none] at hn; exact absurd hl (Nat.not_lt_of_le (hn n hn'))
  | grow b k ok =>
    obtain ⟨n', -, -, rfl⟩ := run_grow_ok h
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs; rw [hn] at hs; cases hs
    · by_cases hb : l.1 = b
      · left; exact hb
      · exfalso
        obtain ⟨n, hn', hl⟩ := cell_isSome.1 hs
        simp only [hb, ↓reduceIte] at hn'
        rw [cell_eq_none] at hn; exact absurd hl (Nat.not_lt_of_le (hn n hn'))
  | free b =>
    obtain ⟨-, rfl⟩ := run_free_ok h
    exfalso
    obtain ⟨n, hn', hl⟩ := cell_isSome.1 hs
    by_cases hb : l.1 = b
    · simp only [hb, ↓reduceIte] at hn'; cases hn'
    · simp only [hb, ↓reduceIte] at hn'
      rw [cell_eq_none] at hn; exact absurd hl (Nat.not_lt_of_le (hn n hn'))

theorem toy_glob_rel {β : Type} (o : TOp β) (m m' : TM) (v : β)
    (h : TOp.run o m = .ok (v, m')) : m.next ≤ m'.next ∧ m'.cap = m.cap := by
  cases o with
  | load l0 => obtain ⟨-, rfl⟩ := run_load_ok h; exact ⟨Nat.le_refl _, rfl⟩
  | loadChecked l0 => obtain rfl := run_loadChecked_ok h; exact ⟨Nat.le_refl _, rfl⟩
  | store l0 w => obtain ⟨-, rfl⟩ := run_store_ok h; exact ⟨Nat.le_refl _, rfl⟩
  | alloc k => obtain ⟨-, -, rfl⟩ := run_alloc_ok h; exact ⟨Nat.le_succ _, rfl⟩
  | grow b k ok =>
    obtain ⟨n', -, -, rfl⟩ := run_grow_ok h
    cases ok <;> exact ⟨Nat.le_refl _, rfl⟩
  | free b => obtain ⟨-, rfl⟩ := run_free_ok h; exact ⟨Nat.le_refl _, rfl⟩

/-- Building the effect agreement of two toy steps. -/
theorem toyEffect {f : Footprint Nat (Nat × Nat)} {m₁ m₁' m₂ m₂' : TM}
    (hg : m₁'.next = m₂'.next ∧ m₁'.cap = m₂'.cap)
    (hw : ∀ l, f.wcells l → m₁'.cell l = m₂'.cell l)
    (hwr : ∀ b, f.wrecs b → m₁'.len b = m₂'.len b)
    (hc : ∀ l, m₁.cell l = none → (m₁'.cell l).isSome →
      m₂.cell l = none ∧ m₂'.cell l = m₁'.cell l)
    (hcr : ∀ b, m₁.len b = none → (m₁'.len b).isSome →
      m₂.len b = none ∧ m₂'.len b = m₁'.len b) :
    MemModel.EffectAgree (μ := TM) f m₁ m₁' m₂ m₂' where
  glob := by show (m₁'.next, m₁'.cap) = (m₂'.next, m₂'.cap); rw [hg.1, hg.2]
  wcells := hw
  wrecs := hwr
  created := hc
  createdRec := hcr

/-- A step that keeps every length creates nothing. -/
theorem no_created {m m' : TM} {l : Nat × Nat} (h : m.cell l = none)
    (h' : (m'.cell l).isSome) (hlen : m'.len = m.len) : False := by
  rw [Option.isSome_iff_ne_none] at h'; exact h' (cell_none_of_len hlen h)

theorem toy_readDet {β : Type} (o : TOp β) (m₁ m₂ : TM) (_h₁ : TWf m₁) (h₂ : TWf m₂)
    (hg : (m₁.next, m₁.cap) = (m₂.next, m₂.cap))
    (hr : ∀ l, (TOp.fp o m₁).reads l → m₁.cell l = m₂.cell l)
    (hrr : ∀ b, (TOp.fp o m₁).rrecs b → m₁.len b = m₂.len b) :
    TOp.fp o m₂ = TOp.fp o m₁ ∧
      MemModel.OutcomeAgree (μ := TM) (TOp.fp o m₁) m₁ m₂ (TOp.run o m₁) (TOp.run o m₂) := by
  simp only [Prod.mk.injEq] at hg
  obtain ⟨hnx, hcp⟩ := hg
  cases o with
  | load l =>
    have hc := hr l rfl
    refine ⟨rfl, ?_⟩
    simp only [TOp.run]; rw [← hc]
    cases hx : m₁.cell l with
    | none => exact rfl
    | some x =>
      exact ⟨rfl, MemModel.EffectAgree.of_id (show (_, _) = (_, _) by rw [hnx, hcp])
        (fun _ h => h.elim) (fun _ h => h.elim)⟩
  | loadChecked l =>
    have hb := hrr l.1 rfl
    refine ⟨by simp only [TOp.fp, hb], ?_⟩
    simp only [TOp.run]; rw [← hb]
    cases hn : m₁.len l.1 with
    | none => exact rfl
    | some n =>
      by_cases hl : l.2 < n
      · simp only [hl, ↓reduceIte]
        have hc := hr l ⟨rfl, n, hn, hl⟩
        rw [cell_of hn, cell_of (hb ▸ hn)] at hc
        simp only [hl, ↓reduceIte, Option.some.injEq] at hc
        exact ⟨hc, MemModel.EffectAgree.of_id (show (_, _) = (_, _) by rw [hnx, hcp])
          (fun _ h => h.elim) (fun _ h => h.elim)⟩
      · simp only [hl, ↓reduceIte]; exact rfl
  | store l w =>
    have hc := hr l rfl
    refine ⟨rfl, ?_⟩
    simp only [TOp.run]; rw [← hc]
    cases hx : m₁.cell l with
    | none => exact rfl
    | some x =>
      have hself : ∀ m : TM, (m.cell l).isSome →
          TM.cell { m with data := fun b o => if b = l.1 ∧ o = l.2 then w else m.data b o } l
            = some w := by
        intro m hm
        obtain ⟨n, hn, hl⟩ := cell_isSome.1 hm
        simp [TM.cell, hn, hl]
      refine ⟨rfl, toyEffect ⟨hnx, hcp⟩ ?_ (fun _ h => h.elim) ?_ ?_⟩
      · intro k hk; subst hk
        rw [hself _ (by rw [hx]; rfl), hself _ (by rw [← hc, hx]; rfl)]
      · intro k h h'; exact (no_created h h' rfl).elim
      · intro b h h'; rw [h] at h'; cases h'
  | alloc n =>
    refine ⟨rfl, ?_⟩
    simp only [TOp.run, hnx, hcp]
    split
    · rename_i hlt
      refine ⟨rfl, toyEffect ⟨rfl, rfl⟩ (fun _ h => h.elim) (fun _ h => h.elim) ?_ ?_⟩
      · intro k h h'
        by_cases hk : k.1 = m₂.next
        · refine ⟨?_, ?_⟩
          · simp [TM.cell, hk, h₂ m₂.next (Nat.le_refl _)]
          · simp [TM.cell, hk]
        · exfalso
          rw [cell_eq_none] at h
          obtain ⟨n', hn', hl⟩ := cell_isSome.1 h'
          simp only [hk, ↓reduceIte] at hn'
          exact absurd hl (Nat.not_lt_of_le (h n' hn'))
      · intro b h h'
        by_cases hk : b = m₂.next
        · subst hk; exact ⟨h₂ _ (Nat.le_refl _), by simp⟩
        · simp [hk, h] at h'
    · exact rfl
  | grow b k ok =>
    have hb := hrr b rfl
    refine ⟨rfl, ?_⟩
    simp only [TOp.run]; rw [← hb]
    cases hn : m₁.len b with
    | none => exact rfl
    | some n =>
      have hn₂ : m₂.len b = some n := hb ▸ hn
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, MemModel.EffectAgree.of_id (show (_, _) = (_, _) by rw [hnx, hcp])
          (fun _ h => h.elim) (fun b' h => by subst h; exact hb)⟩
      · simp only [↓reduceIte]
        refine ⟨rfl, toyEffect ⟨hnx, hcp⟩ (fun _ h => h.elim) ?_ ?_ ?_⟩
        · intro b' h; subst h; simp
        · intro l h h'
          by_cases hl : l.1 = b
          · have hge : n ≤ l.2 := by
              rw [cell_eq_none] at h; exact h n (hl ▸ hn)
            refine ⟨?_, ?_⟩
            · rw [cell_eq_none]; intro n' hn'; rw [hl, hn₂] at hn'; cases hn'; exact hge
            · simp [TM.cell, hl, hge]
          · exfalso
            rw [cell_eq_none] at h
            obtain ⟨n', hn', hl'⟩ := cell_isSome.1 h'
            simp only [hl, ↓reduceIte] at hn'
            exact absurd hl' (Nat.not_lt_of_le (h n' hn'))
        · intro b' h h'
          have hne : b' ≠ b := fun he => by rw [he, hn] at h; cases h
          simp [hne, h] at h'
  | free b =>
    have hb := hrr b rfl
    refine ⟨by simp only [TOp.fp, hb], ?_⟩
    simp only [TOp.run]; rw [← hb]
    cases hn : m₁.len b with
    | none => exact rfl
    | some n =>
      refine ⟨rfl, toyEffect ⟨hnx, hcp⟩ ?_ ?_ ?_ ?_⟩
      · intro l hl; simp [TM.cell, hl.1]
      · intro b' h; subst h; simp
      · intro l h h'
        exfalso
        rw [cell_eq_none] at h
        obtain ⟨n', hn', hl'⟩ := cell_isSome.1 h'
        by_cases hl : l.1 = b
        · simp [hl] at hn'
        · simp only [hl, ↓reduceIte] at hn'
          exact absurd hl' (Nat.not_lt_of_le (h n' hn'))
      · intro b' h h'
        by_cases hk : b' = b
        · simp [hk] at h'
        · simp [hk, h] at h'

/-- **The toy is lawful.** -/
instance lawful : LawfulMemModel TM where
  wf_init _ _ := rfl
  wf_run o m m' v hwf h := toy_wf_run o m m' v hwf h
  unchanged o m m' v l hwf h hw hs := toy_unchanged o m m' v l hwf h hw hs
  unchangedRec o m m' v b hwf h hw hs := toy_unchangedRec o m m' v b hwf h hw hs
  glob_rel o m m' v _ h := toy_glob_rel o m m' v h
  grel_refl _ := ⟨Nat.le_refl _, rfl⟩
  grel_trans _ _ _ h₁ h₂ := ⟨Nat.le_trans h₁.1 h₂.1, h₂.2.trans h₁.2⟩

/-- **The toy has read determinism.** -/
instance readDet : ReadDetMemModel TM where
  readDet o m₁ m₂ h₁ h₂ hg hr hrr := toy_readDet o m₁ m₂ h₁ h₂ hg hr hrr

/-- **The toy's view is coherent.** -/
instance coherent : CoherentMemModel TM where
  create_covered o m m' v l hwf h hn hs := toy_create_covered o m m' v l hwf h hn hs
  cell_live m l _ hs := by
    obtain ⟨n, hn, -⟩ := cell_isSome.1 hs
    show (m.len l.1).isSome
    rw [hn]; rfl

end FVM.Tests.Core.Memory.Toy
