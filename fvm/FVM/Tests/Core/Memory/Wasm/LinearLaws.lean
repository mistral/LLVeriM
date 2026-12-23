import FVM.Tests.Core.Memory.Wasm.Linear

/-!
# The Wasm linear-memory instance is lawful

This file proves the three type classes of laws of the memory interface for the instance of
`Linear.lean`: `LawfulMemModel Store` (`Wasm.lawful`), `ReadDetMemModel Store`
(`Wasm.readDetInst`) and `CoherentMemModel Store` (`Wasm.coherent`). Structure of the proof:

1. Footprints at a decided bounds check (`fp_load_inb`, …): the state-dependent footprint is
   rewritten once the check `Store.inb` is known.
2. Two effect-agreement builders: `effect_samePages` for every step that keeps all lengths
   (loads, stores, `fill`, `copy`, `size`, failed `grow`), and `effect_grow` /
   `effect_alloc` for the two steps that create cells (grown pages, a new memory).
3. The per-step laws, by cases on the operation: `wasm_wf_run`, `wasm_unchanged`,
   `wasm_unchangedRec`, `wasm_create_covered`, `wasm_glob_rel`.
4. `wasm_readDet`, by cases on the operation and then on the bounds check *in `m₁`*: in bounds,
   the read footprint is the range's cells, agreement on them forces the same check in `m₂`
   (`inb_of_range`: the last cell exists in `m₂`); out of bounds (or an empty range), the read
   footprint is the length record if the memory exists, and the global part with `Wf` of both
   states decides that it does not (`pages_agree`), so `m₂`'s check is the same
   (`inb_of_pages`). The created cells of `grow` are fixed by the length record (in `rrecs`) and
   the global part (the maximum); those of `alloc` by the global part (the allocation count) and
   `Wf` of both states.
5. `fp_exists`: every footprint item exists in the pre-state, without `Wf` (the convention that
   keeps coverage possible; docs: memory layer, "Footprints that name absent items").
6. The laws are packaged as the three type classes: `lawful` (frame laws, with `init` the empty
   store), `readDetInst` (read determinism) and `coherent` (`create_covered`, `cell_live`).
-/

namespace FVM.Tests.Core.Memory.Wasm

open FVM.Memory Store

/-! ## Footprints at a decided bounds check -/

section fp
variable {m : Store} {a ea i n d di s si : Nat} {w : Width}

theorem fp_load_inb (h : m.inb a ea w.bytes = true) : WOp.fp (.load a ea w) m =
    ⟨range a ea w.bytes, fun _ => False, fun _ => False, fun _ => False⟩ := by
  simp [WOp.fp, h]

theorem fp_load_not_inb (h : m.inb a ea w.bytes = false) :
    WOp.fp (.load a ea w) m = recFp (m.lenRec a) := by
  simp [WOp.fp, h]

theorem fp_store_inb {v : BitVec (8 * w.bytes)} (h : m.inb a ea w.bytes = true) :
    WOp.fp (.store a ea w v) m =
      ⟨range a ea w.bytes, range a ea w.bytes, fun _ => False, fun _ => False⟩ := by
  simp [WOp.fp, h]

theorem fp_store_not_inb {v : BitVec (8 * w.bytes)} (h : m.inb a ea w.bytes = false) :
    WOp.fp (.store a ea w v) m = recFp (m.lenRec a) := by
  simp [WOp.fp, h]

theorem fp_fill_inb {b : UInt8} (h : m.inb a i n = true) :
    WOp.fp (.fill a i n b) m = ⟨range a i n, range a i n, fun _ => False, fun _ => False⟩ := by
  simp [WOp.fp, h]

theorem fp_fill_not_inb {b : UInt8} (h : m.inb a i n = false) :
    WOp.fp (.fill a i n b) m = recFp (m.lenRec a) := by
  simp [WOp.fp, h]

theorem fp_copy_inb (h : (m.inb d di n && m.inb s si n) = true) :
    WOp.fp (.copy d di s si n) m =
      ⟨fun l => range d di n l ∨ range s si n l, range d di n, fun _ => False, fun _ => False⟩ := by
  simp only [WOp.fp, h, ↓reduceIte]

theorem fp_copy_not_inb (h : (m.inb d di n && m.inb s si n) = false) :
    WOp.fp (.copy d di s si n) m = recFp (fun b => m.lenRec d b ∨ m.lenRec s b) := by
  simp only [WOp.fp, h]; rfl

end fp

/-- **Every item a footprint names exists in the pre-state** (the view has nothing at an absent
item, so a footprint naming one could never be covered; docs: memory layer, "Footprints that name
absent items"). No `Wf` needed. -/
theorem fp_exists {β : Type} (o : WOp β) (m : Store) :
    (∀ l, (WOp.fp o m).reads l → (m.cell l).isSome) ∧
    (∀ l, (WOp.fp o m).wcells l → (m.cell l).isSome) ∧
    (∀ b, (WOp.fp o m).rrecs b → (m.pages b).isSome) ∧
    (∀ b, (WOp.fp o m).wrecs b → (m.pages b).isSome) := by
  have hrec : ∀ a b, m.lenRec a b → (m.pages b).isSome := fun a b h => h.1 ▸ h.2
  cases o with
  | load a ea w =>
    cases hi : m.inb a ea w.bytes
    · rw [fp_load_not_inb hi]
      exact ⟨fun _ h => False.elim h, fun _ h => False.elim h, hrec a, fun _ h => False.elim h⟩
    · rw [fp_load_inb hi]
      exact ⟨fun _ h => cell_of_inb hi h, fun _ h => False.elim h, fun _ h => False.elim h,
        fun _ h => False.elim h⟩
  | store a ea w x =>
    cases hi : m.inb a ea w.bytes
    · rw [fp_store_not_inb hi]
      exact ⟨fun _ h => False.elim h, fun _ h => False.elim h, hrec a, fun _ h => False.elim h⟩
    · rw [fp_store_inb hi]
      exact ⟨fun _ h => cell_of_inb hi h, fun _ h => cell_of_inb hi h, fun _ h => False.elim h,
        fun _ h => False.elim h⟩
  | size a =>
    exact ⟨fun _ h => False.elim h, fun _ h => False.elim h, hrec a, fun _ h => False.elim h⟩
  | grow a k ok =>
    exact ⟨fun _ h => False.elim h, fun _ h => False.elim h, hrec a, fun b h => hrec a b h.2⟩
  | fill a i n x =>
    cases hi : m.inb a i n
    · rw [fp_fill_not_inb hi]
      exact ⟨fun _ h => False.elim h, fun _ h => False.elim h, hrec a, fun _ h => False.elim h⟩
    · rw [fp_fill_inb hi]
      exact ⟨fun _ h => cell_of_inb hi h, fun _ h => cell_of_inb hi h, fun _ h => False.elim h,
        fun _ h => False.elim h⟩
  | copy d di s si n =>
    cases hi : (m.inb d di n && m.inb s si n)
    · rw [fp_copy_not_inb hi]
      exact ⟨fun _ h => False.elim h, fun _ h => False.elim h,
        fun b h => Or.elim h (hrec d b) (hrec s b), fun _ h => False.elim h⟩
    · obtain ⟨hd, hs⟩ := Bool.and_eq_true_iff.1 hi
      rw [fp_copy_inb hi]
      exact ⟨fun _ h => Or.elim h (cell_of_inb hd) (cell_of_inb hs), fun _ h => cell_of_inb hd h,
        fun _ h => False.elim h, fun _ h => False.elim h⟩
  | alloc t k =>
    exact ⟨fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h,
      fun _ h => False.elim h⟩

theorem eq_zero_of_not_inb {m : Store} {a i n p : Nat} (hp : m.pages a = some p)
    (hb : i + n ≤ p * pageSize) (h : m.inb a i n = false) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    have := inb_iff.2 ⟨p, hp, Nat.succ_pos _, hb⟩
    rw [h] at this; cases this

theorem run_copy_inb {m : Store} {d di s si n : Nat} (hd : m.inb d di n = true)
    (hs : m.inb s si n = true) :
    WOp.run (.copy d di s si n) m = .ok ((), m.write d di n (fun j => m.data s (si + j))) := by
  obtain ⟨pd, hpd, -, hbd⟩ := inb_iff.1 hd
  obtain ⟨ps, hps, -, hbs⟩ := inb_iff.1 hs
  simp [WOp.run, hpd, hps, hbd, hbs]

/-! ## Effect agreement -/

open MemModel in
theorem outcome_ok {β : Type} {F : Footprint Nat (Nat × Nat)} {m₁ m₂ m₁' m₂' : Store} {v₁ v₂ : β}
    (hv : v₁ = v₂) (he : EffectAgree (μ := Store) F m₁ m₁' m₂ m₂') :
    OutcomeAgree (μ := Store) F m₁ m₂ (.ok (v₁, m₁')) (.ok (v₂, m₂')) := ⟨hv, he⟩

open MemModel in
theorem outcome_err {β : Type} {F : Footprint Nat (Nat × Nat)} {m₁ m₂ : Store} (e : WErr) :
    OutcomeAgree (μ := Store) (β := β) F m₁ m₂ (.error e) (.error e) := rfl

/-- A step that keeps every length on both sides creates nothing; its effects agree as soon as
the new global parts and the written cells agree. -/
theorem effect_samePages {F : Footprint Nat (Nat × Nat)} {m₁ m₁' m₂ m₂' : Store}
    (h₁ : m₁'.pages = m₁.pages) (h₂ : m₂'.pages = m₂.pages) (ht : m₁'.types = m₂'.types)
    (hw : ∀ l, F.wcells l → m₁'.cell l = m₂'.cell l)
    (hwr : ∀ b, F.wrecs b → m₁.pages b = m₂.pages b) :
    MemModel.EffectAgree (μ := Store) F m₁ m₁' m₂ m₂' where
  glob := ht
  wcells := hw
  wrecs b hb := by show m₁'.pages b = m₂'.pages b; rw [h₁, h₂]; exact hwr b hb
  created l h h' := by
    exfalso
    have h0 : m₁.cell l = none := h
    have h0' : (m₁'.cell l).isSome := h'
    rw [cell_isSome_of_pages h₁, h0] at h0'; cases h0'
  createdRec b h h' := by
    exfalso
    have h0 : m₁.pages b = none := h
    have h0' : (m₁'.pages b).isSome := h'
    rw [h₁, h0] at h0'; cases h0'

/-- Growing the same memory from the same length on both sides: the length record and the
created zero cells agree. -/
theorem effect_grow {F : Footprint Nat (Nat × Nat)} {m₁ m₂ : Store} {a p k : Nat}
    (hp₁ : m₁.pages a = some p) (hp₂ : m₂.pages a = some p) (ht : m₁.types = m₂.types)
    (hw : ∀ l, ¬ F.wcells l) (hwr : ∀ b, F.wrecs b → b = a) :
    MemModel.EffectAgree (μ := Store) F m₁ (m₁.growTo a p k) m₂ (m₂.growTo a p k) where
  glob := ht
  wcells l hl := (hw l hl).elim
  wrecs b hb := by
    show (m₁.growTo a p k).pages b = (m₂.growTo a p k).pages b
    simp [growTo, hwr b hb]
  created l h h' := by
    have h0 : m₁.cell l = none := h
    have h0' : ((m₁.growTo a p k).cell l).isSome := h'
    by_cases hl : l.1 = a
    · have hn₂ : m₂.cell l = none := by
        rw [cell_eq_none] at h0 ⊢
        intro p' hp'; rw [hl, hp₂] at hp'; cases hp'; exact h0 p (hl ▸ hp₁)
      refine ⟨hn₂, ?_⟩
      show (m₂.growTo a p k).cell l = (m₁.growTo a p k).cell l
      rw [cell_growTo_new hp₂ hl hn₂, cell_growTo_new hp₁ hl h0]
    · rw [cell_growTo_ne hl, h0] at h0'; cases h0'
  createdRec b h h' := by
    have h0 : m₁.pages b = none := h
    have h0' : ((m₁.growTo a p k).pages b).isSome := h'
    by_cases hb : b = a
    · rw [hb, hp₁] at h0; cases h0
    · simp only [growTo, hb, ↓reduceIte, h0] at h0'; cases h0'

/-- Allocating the same memory on both sides (same allocation count): the new record and its
zero cells agree, because neither side had a memory at that address (`Wf`). -/
theorem effect_alloc {F : Footprint Nat (Nat × Nat)} {m₁ m₂ : Store} {t : MemType} {k : Nat}
    (h₂ : WWf m₂) (ht : m₁.types = m₂.types) (hw : ∀ l, ¬ F.wcells l) (hwr : ∀ b, ¬ F.wrecs b) :
    MemModel.EffectAgree (μ := Store) F m₁ (m₁.alloc t k) m₂ (m₂.alloc t k) where
  glob := by show m₁.types ++ [t] = m₂.types ++ [t]; rw [ht]
  wcells l hl := (hw l hl).elim
  wrecs b hb := (hwr b hb).elim
  created l h h' := by
    have h0 : m₁.cell l = none := h
    have h0' : ((m₁.alloc t k).cell l).isSome := h'
    by_cases hl : l.1 = m₁.types.length
    · have hn₂ : m₂.pages l.1 = none := by
        rw [← Option.not_isSome_iff_eq_none, h₂, hl, ht]; exact Nat.lt_irrefl _
      refine ⟨show m₂.cell l = none by simp [cell, hn₂], ?_⟩
      show (m₂.alloc t k).cell l = (m₁.alloc t k).cell l
      rw [cell_alloc_eq (hl.trans (congrArg List.length ht)), cell_alloc_eq hl]
    · rw [cell_alloc_ne hl, h0] at h0'; cases h0'
  createdRec b h h' := by
    have h0 : m₁.pages b = none := h
    have h0' : ((m₁.alloc t k).pages b).isSome := h'
    by_cases hb : b = m₁.types.length
    · have hn₂ : m₂.pages b = none := by
        rw [← Option.not_isSome_iff_eq_none, h₂, hb, ht]; exact Nat.lt_irrefl _
      refine ⟨hn₂, ?_⟩
      show (m₂.alloc t k).pages b = (m₁.alloc t k).pages b
      simp [alloc, hb, ht]
    · simp only [alloc, hb, ↓reduceIte, h0] at h0'; cases h0'

/-! ## The per-step laws -/

theorem wasm_wf_run {β : Type} (o : WOp β) (m m' : Store) (v : β) (hwf : WWf m)
    (h : WOp.run o m = .ok (v, m')) : WWf m' := by
  cases o with
  | load a ea w => rw [run_load_ok h]; exact hwf
  | store a ea w x => obtain ⟨-, rfl⟩ := run_store_ok h; exact hwf
  | size a => obtain ⟨-, rfl⟩ := run_size_ok h; exact hwf
  | grow a k ok =>
    obtain ⟨p, hp, (⟨-, -, -, rfl⟩ | ⟨-, -, rfl⟩)⟩ := run_grow_ok h
    · intro b
      by_cases hb : b = a
      · subst hb
        have := (hwf b).1 (by rw [hp]; rfl)
        simp [growTo, this]
      · simp only [growTo, hb, ↓reduceIte]; exact hwf b
    · exact hwf
  | fill a i n x => obtain ⟨-, -, -, rfl⟩ := run_fill_ok h; exact hwf
  | copy d di s si n => obtain ⟨-, -, -, -, -, -, rfl⟩ := run_copy_ok h; exact hwf
  | alloc t k =>
    obtain ⟨-, rfl⟩ := run_alloc_ok h
    intro b
    show ((if b = m.types.length then some k else m.pages b).isSome ↔
      b < (m.types ++ [t]).length)
    rw [List.length_append, List.length_singleton]
    by_cases hb : b = m.types.length
    · simp [hb]
    · simp only [hb, ↓reduceIte, hwf b]; omega

/-- An existing cell outside the write footprint keeps its value. For a `fill` or `copy` that
succeeds without being in bounds in the `inb` sense, the range is empty (`eq_zero_of_not_inb`). -/
theorem wasm_unchanged {β : Type} (o : WOp β) (m m' : Store) (v : β) (l : Nat × Nat)
    (hwf : WWf m) (h : WOp.run o m = .ok (v, m')) (hw : ¬ (WOp.fp o m).wcells l)
    (hs : (m.cell l).isSome) : m'.cell l = m.cell l := by
  cases o with
  | load a ea w => rw [run_load_ok h]
  | store a ea w x =>
    obtain ⟨hi, rfl⟩ := run_store_ok h
    rw [fp_store_inb hi] at hw
    exact cell_write_out hw
  | size a => obtain ⟨-, rfl⟩ := run_size_ok h; rfl
  | grow a k ok =>
    obtain ⟨p, hp, (⟨-, -, -, rfl⟩ | ⟨-, -, rfl⟩)⟩ := run_grow_ok h
    · exact cell_growTo_old hp hs
    · rfl
  | fill a i n x =>
    obtain ⟨p, hp, hb, rfl⟩ := run_fill_ok h
    apply cell_write_out
    cases hi : m.inb a i n
    · exact not_range_of_not_inb hp hb hi l
    · rw [fp_fill_inb hi] at hw; exact hw
  | copy d di s si n =>
    obtain ⟨pd, ps, hpd, hps, hbd, hbs, rfl⟩ := run_copy_ok h
    apply cell_write_out
    cases hi : (m.inb d di n && m.inb s si n)
    · rintro ⟨-, h1, h2⟩
      have hn : n = 0 := by
        cases hd : m.inb d di n
        · exact eq_zero_of_not_inb hpd hbd hd
        · rw [hd, Bool.true_and] at hi; exact eq_zero_of_not_inb hps hbs hi
      omega
    · rw [fp_copy_inb hi] at hw; exact hw
  | alloc t k =>
    obtain ⟨-, rfl⟩ := run_alloc_ok h
    apply cell_alloc_ne
    intro he
    obtain ⟨p, hp, -⟩ := cell_isSome.1 hs
    have := (hwf l.1).1 (by rw [hp]; rfl)
    omega

theorem wasm_unchangedRec {β : Type} (o : WOp β) (m m' : Store) (v : β) (b : Nat)
    (hwf : WWf m) (h : WOp.run o m = .ok (v, m')) (hw : ¬ (WOp.fp o m).wrecs b)
    (hs : (m.pages b).isSome) : m'.pages b = m.pages b := by
  cases o with
  | load a ea w => rw [run_load_ok h]
  | store a ea w x => obtain ⟨-, rfl⟩ := run_store_ok h; rfl
  | size a => obtain ⟨-, rfl⟩ := run_size_ok h; rfl
  | grow a k ok =>
    obtain ⟨p, hp, (⟨hok, -, -, rfl⟩ | ⟨-, -, rfl⟩)⟩ := run_grow_ok h
    · have hb : b ≠ a := fun he => hw ⟨hok, he, by rw [hp]; rfl⟩
      simp [growTo, hb]
    · rfl
  | fill a i n x => obtain ⟨-, -, -, rfl⟩ := run_fill_ok h; rfl
  | copy d di s si n => obtain ⟨-, -, -, -, -, -, rfl⟩ := run_copy_ok h; rfl
  | alloc t k =>
    obtain ⟨-, rfl⟩ := run_alloc_ok h
    have := (hwf b).1 hs
    have hb : b ≠ m.types.length := by omega
    simp [alloc, hb]

theorem wasm_create_covered {β : Type} (o : WOp β) (m m' : Store) (v : β) (l : Nat × Nat)
    (hwf : WWf m) (h : WOp.run o m = .ok (v, m')) (hn : m.cell l = none)
    (hs : (m'.cell l).isSome) : (WOp.fp o m).wrecs l.1 ∨ m.pages l.1 = none := by
  have keep : ∀ {m'' : Store}, (m''.cell l).isSome → m''.pages = m.pages → False := by
    intro m'' h' hp
    rw [cell_isSome_of_pages hp, hn] at h'; cases h'
  cases o with
  | load a ea w => rw [run_load_ok h] at hs; exact (keep hs rfl).elim
  | store a ea w x => obtain ⟨-, rfl⟩ := run_store_ok h; exact (keep hs rfl).elim
  | size a => obtain ⟨-, rfl⟩ := run_size_ok h; exact (keep hs rfl).elim
  | grow a k ok =>
    obtain ⟨p, hp, (⟨hok, -, -, rfl⟩ | ⟨-, -, rfl⟩)⟩ := run_grow_ok h
    · by_cases hl : l.1 = a
      · exact .inl ⟨hok, hl, by rw [hp]; rfl⟩
      · rw [cell_growTo_ne hl] at hs; exact (keep hs rfl).elim
    · exact (keep hs rfl).elim
  | fill a i n x => obtain ⟨-, -, -, rfl⟩ := run_fill_ok h; exact (keep hs rfl).elim
  | copy d di s si n =>
    obtain ⟨-, -, -, -, -, -, rfl⟩ := run_copy_ok h; exact (keep hs rfl).elim
  | alloc t k =>
    obtain ⟨-, rfl⟩ := run_alloc_ok h
    by_cases hl : l.1 = m.types.length
    · right
      rw [← Option.not_isSome_iff_eq_none, hwf, hl]; exact Nat.lt_irrefl _
    · rw [cell_alloc_ne hl] at hs; exact (keep hs rfl).elim

theorem wasm_glob_rel {β : Type} (o : WOp β) (m m' : Store) (v : β)
    (h : WOp.run o m = .ok (v, m')) : ∃ e, m'.types = m.types ++ e := by
  cases o with
  | load a ea w => rw [run_load_ok h]; exact ⟨[], by simp⟩
  | store a ea w x => obtain ⟨-, rfl⟩ := run_store_ok h; exact ⟨[], by simp [write]⟩
  | size a => obtain ⟨-, rfl⟩ := run_size_ok h; exact ⟨[], by simp⟩
  | grow a k ok =>
    obtain ⟨p, hp, (⟨-, -, -, rfl⟩ | ⟨-, -, rfl⟩)⟩ := run_grow_ok h
    · exact ⟨[], by simp [growTo]⟩
    · exact ⟨[], by simp⟩
  | fill a i n x => obtain ⟨-, -, -, rfl⟩ := run_fill_ok h; exact ⟨[], by simp [write]⟩
  | copy d di s si n =>
    obtain ⟨-, -, -, -, -, -, rfl⟩ := run_copy_ok h; exact ⟨[], by simp [write]⟩
  | alloc t k => obtain ⟨-, rfl⟩ := run_alloc_ok h; exact ⟨[t], rfl⟩

/-! ## Read determinism -/

/-- The hypotheses of `readDet` for `o` from `m₁` and `m₂` (`Wf` aside). -/
structure RDHyp {β : Type} (o : WOp β) (m₁ m₂ : Store) : Prop where
  wf₁ : WWf m₁
  wf₂ : WWf m₂
  glob : m₁.types = m₂.types
  reads : ∀ l, (WOp.fp o m₁).reads l → m₁.cell l = m₂.cell l
  rrecs : ∀ b, (WOp.fp o m₁).rrecs b → m₁.pages b = m₂.pages b

/-- The conclusion of `readDet` for `o` from `m₁` and `m₂`. -/
def RDConcl {β : Type} (o : WOp β) (m₁ m₂ : Store) : Prop :=
  WOp.fp o m₂ = WOp.fp o m₁ ∧
    MemModel.OutcomeAgree (μ := Store) (WOp.fp o m₁) m₁ m₂ (WOp.run o m₁) (WOp.run o m₂)

section readDet
variable {m₁ m₂ : Store}

theorem readDet_load {a ea : Nat} {w : Width} (H : RDHyp (.load a ea w) m₁ m₂) :
    RDConcl (.load a ea w) m₁ m₂ := by
  cases hi : m₁.inb a ea w.bytes with
  | true =>
    have hR : ∀ l, range a ea w.bytes l → m₁.cell l = m₂.cell l :=
      fun l hl => H.reads l (by rw [fp_load_inb hi]; exact hl)
    have hi₂ := inb_of_range hi hR
    refine ⟨by rw [fp_load_inb hi, fp_load_inb hi₂], ?_⟩
    rw [run_load_inb hi, run_load_inb hi₂]
    refine outcome_ok ?_ (effect_samePages rfl rfl H.glob ?_ ?_)
    · apply decodeBV_congr
      intro j hj
      have hl : range a ea w.bytes (a, ea + j) :=
        ⟨rfl, Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩
      exact data_eq_of_cell (hR _ hl) (cell_of_inb hi hl)
    · intro l hl; rw [fp_load_inb hi] at hl; exact (show False from hl).elim
    · intro b hb; rw [fp_load_inb hi] at hb; exact (show False from hb).elim
  | false =>
    have hp : m₁.pages a = m₂.pages a := pages_agree H.wf₁ H.wf₂ H.glob
      (fun hs => H.rrecs a (by rw [fp_load_not_inb hi]; exact ⟨rfl, hs⟩))
    have hi₂ : m₂.inb a ea w.bytes = false := (inb_of_pages hp).trans hi
    refine ⟨by rw [fp_load_not_inb hi, fp_load_not_inb hi₂, lenRec_congr hp], ?_⟩
    rw [run_load_not_inb hi, run_load_not_inb hi₂, hp]
    exact outcome_err _

theorem readDet_store {a ea : Nat} {w : Width} {x : BitVec (8 * w.bytes)}
    (H : RDHyp (.store a ea w x) m₁ m₂) : RDConcl (.store a ea w x) m₁ m₂ := by
  cases hi : m₁.inb a ea w.bytes with
  | true =>
    have hR : ∀ l, range a ea w.bytes l → m₁.cell l = m₂.cell l :=
      fun l hl => H.reads l (by rw [fp_store_inb hi]; exact hl)
    have hi₂ := inb_of_range hi hR
    refine ⟨by rw [fp_store_inb hi, fp_store_inb hi₂], ?_⟩
    rw [run_store_inb hi, run_store_inb hi₂]
    refine outcome_ok rfl (effect_samePages rfl rfl H.glob ?_ ?_)
    · intro l hl
      have hl' : range a ea w.bytes l := by rw [fp_store_inb hi] at hl; exact hl
      show (m₁.write _ _ _ _).cell l = (m₂.write _ _ _ _).cell l
      simp only [cell_write, hl', ↓reduceIte, hR l hl']
    · intro b hb; rw [fp_store_inb hi] at hb; exact (show False from hb).elim
  | false =>
    have hp : m₁.pages a = m₂.pages a := pages_agree H.wf₁ H.wf₂ H.glob
      (fun hs => H.rrecs a (by rw [fp_store_not_inb hi]; exact ⟨rfl, hs⟩))
    have hi₂ : m₂.inb a ea w.bytes = false := (inb_of_pages hp).trans hi
    refine ⟨by rw [fp_store_not_inb hi, fp_store_not_inb hi₂, lenRec_congr hp], ?_⟩
    rw [run_store_not_inb hi, run_store_not_inb hi₂, hp]
    exact outcome_err _

theorem readDet_size {a : Nat} (H : RDHyp (.size a) m₁ m₂) : RDConcl (.size a) m₁ m₂ := by
  have hp : m₁.pages a = m₂.pages a :=
    pages_agree H.wf₁ H.wf₂ H.glob (fun hs => H.rrecs a ⟨rfl, hs⟩)
  refine ⟨by simp only [WOp.fp, lenRec_congr hp], ?_⟩
  simp only [WOp.run]; rw [← hp]
  cases m₁.pages a with
  | none => exact outcome_err _
  | some p =>
    exact outcome_ok rfl (effect_samePages rfl rfl H.glob (fun _ h => (show False from h).elim)
      (fun _ h => (show False from h).elim))

theorem readDet_grow {a k : Nat} {ok : Bool} (H : RDHyp (.grow a k ok) m₁ m₂) :
    RDConcl (.grow a k ok) m₁ m₂ := by
  have hp : m₁.pages a = m₂.pages a :=
    pages_agree H.wf₁ H.wf₂ H.glob (fun hs => H.rrecs a ⟨rfl, hs⟩)
  have hc : m₂.capOf a = m₁.capOf a := by simp only [capOf, H.glob]
  refine ⟨by simp only [WOp.fp, lenRec_congr hp], ?_⟩
  simp only [WOp.run]; rw [← hp, hc]
  cases hpa : m₁.pages a with
  | none => exact outcome_err _
  | some p =>
    have hp₂ : m₂.pages a = some p := hp ▸ hpa
    by_cases hok : ok = true ∧ p + k ≤ m₁.capOf a
    · simp only [hok, and_self, ↓reduceIte]
      exact outcome_ok rfl (effect_grow hpa hp₂ H.glob (fun _ h => h)
        (fun b hb => (show _ ∧ b = a ∧ _ from hb).2.1))
    · simp only [hok, ↓reduceIte]
      refine outcome_ok rfl
        (effect_samePages rfl rfl H.glob (fun _ h => (show False from h).elim) ?_)
      intro b hb
      rw [(show _ ∧ b = a ∧ _ from hb).2.1]; exact hp

theorem readDet_fill {a i n : Nat} {x : UInt8} (H : RDHyp (.fill a i n x) m₁ m₂) :
    RDConcl (.fill a i n x) m₁ m₂ := by
  cases hi : m₁.inb a i n with
  | true =>
    have hR : ∀ l, range a i n l → m₁.cell l = m₂.cell l :=
      fun l hl => H.reads l (by rw [fp_fill_inb hi]; exact hl)
    have hi₂ := inb_of_range hi hR
    refine ⟨by rw [fp_fill_inb hi, fp_fill_inb hi₂], ?_⟩
    obtain ⟨p₁, hp₁, -, hb₁⟩ := inb_iff.1 hi
    obtain ⟨p₂, hp₂, -, hb₂⟩ := inb_iff.1 hi₂
    simp only [WOp.run, hp₁, hp₂, hb₁, hb₂, ↓reduceIte]
    refine outcome_ok rfl (effect_samePages rfl rfl H.glob ?_ ?_)
    · intro l hl
      have hl' : range a i n l := by rw [fp_fill_inb hi] at hl; exact hl
      show (m₁.write _ _ _ _).cell l = (m₂.write _ _ _ _).cell l
      simp only [cell_write, hl', ↓reduceIte, hR l hl']
    · intro b hb; rw [fp_fill_inb hi] at hb; exact (show False from hb).elim
  | false =>
    have hp : m₁.pages a = m₂.pages a := pages_agree H.wf₁ H.wf₂ H.glob
      (fun hs => H.rrecs a (by rw [fp_fill_not_inb hi]; exact ⟨rfl, hs⟩))
    have hi₂ : m₂.inb a i n = false := (inb_of_pages hp).trans hi
    refine ⟨by rw [fp_fill_not_inb hi, fp_fill_not_inb hi₂, lenRec_congr hp], ?_⟩
    simp only [WOp.run]; rw [← hp]
    cases m₁.pages a with
    | none => exact outcome_err _
    | some p =>
      by_cases hb : i + n ≤ p * pageSize
      · simp only [hb, ↓reduceIte]
        refine outcome_ok rfl (effect_samePages rfl rfl H.glob ?_ ?_)
        · intro l hl; rw [fp_fill_not_inb hi] at hl; exact (show False from hl).elim
        · intro b hb; rw [fp_fill_not_inb hi] at hb; exact (show False from hb).elim
      · simp only [hb, ↓reduceIte]; exact outcome_err _

theorem readDet_copy {d di s si n : Nat} (H : RDHyp (.copy d di s si n) m₁ m₂) :
    RDConcl (.copy d di s si n) m₁ m₂ := by
  cases hi : (m₁.inb d di n && m₁.inb s si n) with
  | true =>
    obtain ⟨hd, hs⟩ := Bool.and_eq_true_iff.1 hi
    have hR : ∀ l, (range d di n l ∨ range s si n l) → m₁.cell l = m₂.cell l :=
      fun l hl => H.reads l (by rw [fp_copy_inb hi]; exact hl)
    have hd₂ := inb_of_range hd (fun l hl => hR l (.inl hl))
    have hs₂ := inb_of_range hs (fun l hl => hR l (.inr hl))
    have hi₂ : (m₂.inb d di n && m₂.inb s si n) = true := by rw [hd₂, hs₂]; rfl
    refine ⟨by rw [fp_copy_inb hi, fp_copy_inb hi₂], ?_⟩
    rw [run_copy_inb hd hs, run_copy_inb hd₂ hs₂]
    refine outcome_ok rfl (effect_samePages rfl rfl H.glob ?_ ?_)
    · intro l hl
      have hl' : range d di n l := by rw [fp_copy_inb hi] at hl; exact hl
      show (m₁.write _ _ _ _).cell l = (m₂.write _ _ _ _).cell l
      simp only [cell_write, hl', ↓reduceIte]
      have hsrc : range s si n (s, si + (l.2 - di)) :=
        ⟨rfl, Nat.le_add_right _ _, by obtain ⟨-, h1, h2⟩ := hl'; simp only; omega⟩
      rw [hR l (.inl hl'), data_eq_of_cell (hR _ (.inr hsrc)) (cell_of_inb hs hsrc)]
    · intro b hb; rw [fp_copy_inb hi] at hb; exact (show False from hb).elim
  | false =>
    have hpd : m₁.pages d = m₂.pages d := pages_agree H.wf₁ H.wf₂ H.glob
      (fun hs => H.rrecs d (by rw [fp_copy_not_inb hi]; exact .inl ⟨rfl, hs⟩))
    have hps : m₁.pages s = m₂.pages s := pages_agree H.wf₁ H.wf₂ H.glob
      (fun hs => H.rrecs s (by rw [fp_copy_not_inb hi]; exact .inr ⟨rfl, hs⟩))
    have hi₂ : (m₂.inb d di n && m₂.inb s si n) = false := by
      rw [inb_of_pages hpd, inb_of_pages hps]; exact hi
    refine ⟨by rw [fp_copy_not_inb hi, fp_copy_not_inb hi₂, lenRec_congr hpd,
      lenRec_congr hps], ?_⟩
    simp only [WOp.run]; rw [← hpd, ← hps]
    cases m₁.pages d with
    | none => exact outcome_err _
    | some pd =>
      cases m₁.pages s with
      | none => exact outcome_err _
      | some ps =>
        by_cases hb : di + n ≤ pd * pageSize ∧ si + n ≤ ps * pageSize
        · simp only [hb, and_self, ↓reduceIte]
          refine outcome_ok rfl (effect_samePages rfl rfl H.glob ?_ ?_)
          · intro l hl; rw [fp_copy_not_inb hi] at hl; exact (show False from hl).elim
          · intro b hb; rw [fp_copy_not_inb hi] at hb; exact (show False from hb).elim
        · simp only [hb, ↓reduceIte]; exact outcome_err _

theorem readDet_alloc {t : MemType} {k : Nat} (h₂ : WWf m₂) (H : RDHyp (.alloc t k) m₁ m₂) :
    RDConcl (.alloc t k) m₁ m₂ := by
  refine ⟨rfl, ?_⟩
  simp only [WOp.run]
  exact outcome_ok (by rw [H.glob]) (effect_alloc h₂ H.glob (fun _ h => h) (fun _ h => h))

end readDet

/-- **Read determinism** of the Wasm instance, errors included. -/
theorem wasm_readDet {β : Type} (o : WOp β) (m₁ m₂ : Store) (h₁ : WWf m₁) (h₂ : WWf m₂)
    (hg : m₁.types = m₂.types)
    (hr : ∀ l, (WOp.fp o m₁).reads l → m₁.cell l = m₂.cell l)
    (hrr : ∀ b, (WOp.fp o m₁).rrecs b → m₁.pages b = m₂.pages b) : RDConcl o m₁ m₂ := by
  have H : RDHyp o m₁ m₂ := ⟨h₁, h₂, hg, hr, hrr⟩
  cases o with
  | load a ea w => exact readDet_load H
  | store a ea w x => exact readDet_store H
  | size a => exact readDet_size H
  | grow a k ok => exact readDet_grow H
  | fill a i n x => exact readDet_fill H
  | copy d di s si n => exact readDet_copy H
  | alloc t k => exact readDet_alloc h₂ H

/-- **The Wasm linear-memory instance satisfies the frame laws.** -/
instance lawful : LawfulMemModel Store where
  wf_init := wwf_empty
  wf_run o m m' v hwf h := wasm_wf_run o m m' v hwf h
  unchanged o m m' v l hwf h hw hs := wasm_unchanged o m m' v l hwf h hw hs
  unchangedRec o m m' v b hwf h hw hs := wasm_unchangedRec o m m' v b hwf h hw hs
  glob_rel o m m' v _ h := wasm_glob_rel o m m' v h
  grel_refl g := ⟨[], (List.append_nil g).symm⟩
  grel_trans g₁ g₂ g₃ h₁₂ h₂₃ := by
    obtain ⟨e₁, h₁⟩ := h₁₂
    obtain ⟨e₂, h₂⟩ := h₂₃
    exact ⟨e₁ ++ e₂, by rw [h₂, h₁, List.append_assoc]⟩

/-- **Read determinism** of the Wasm instance. -/
instance readDetInst : ReadDetMemModel Store where
  readDet o m₁ m₂ h₁ h₂ hg hr hrr := wasm_readDet o m₁ m₂ h₁ h₂ hg hr hrr

/-- **Coherence** of the Wasm instance: cells lie in memories that exist; cells are created
only by `grow` (whose length record is written) or `alloc` (a memory that did not exist). -/
instance coherent : CoherentMemModel Store where
  create_covered o m m' v l hwf h hn hs := wasm_create_covered o m m' v l hwf h hn hs
  cell_live m l _ hs := by
    obtain ⟨p, hp, -⟩ := cell_isSome.1 hs
    show (m.pages l.1).isSome
    rw [hp]; rfl

end FVM.Tests.Core.Memory.Wasm
