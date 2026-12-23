import FVM.Core.Memory.Bridge
import FVM.Tests.Core.Memory.Sep

/-!
# Tests for `FVM.Core.Memory.Bridge`

On the toy memory of `FVM.Tests.Core.Memory.Toy` (states and owned parts of
`FVM.Tests.Core.Memory.Sep`):

1. Coverage of the *written* items, in full, is needed for locality (`store_not_localG_half`;
   `free_not_localG_half_record`, even for a block with no cells). Coverage of the *read* items is
   not: a load of a cell the precondition does not own is local (`load_uncovered_localG`). Read
   coverage is needed for `transport` (and so `of_rep`, `frame_outcome_kept`, `induced_det`):
   `transport_needs_reads`. `load_not_localG_uncovered` only refutes an untrue post (see its
   docstring). The induced action uses the strict coverage, so the same local load misses on that
   owned part (`load_local_but_miss`).
2. Requests get their `LocalG` through `LocalG.of_spec`: a store (`store_localG`, **the
   template for an instance's request**), a load (`load_localG`; through a representative state
   and `LocalG.of_rep`: `load_localG_rep`), an allocation, including a block of 0 cells
   (`alloc_localG`), and a free, including of a block of 0 cells (`free_localG`). These are the
   specs the program-logic tests (`FVM.Tests.Core.Memory.ProgBare`, `FVM.Tests.Core.Memory.Prog`)
   use. A `LocalG` without failures runs (`LocalG.run_ok`: the stored value read off the new owned
   part). The load's spec also follows from a canonical representative state, built from the global
   part and the owned cell alone and different from the state at hand (`load_localG_canon`, `ms2`).
3. The frame theorems at toy steps, with the cell `(0, 0)` owned and block `0`'s record as the
   context: the context owns nothing of a block without a record (`frame_none_of_no_record`), nor,
   with the roles swapped, the record of a block that gains a cell (`frame_created_cell`); a store
   composes the context with the new owned part (`frame_property`, `ox_frame_at`) and does what it
   does whatever the data the owned part does not hold (`frame_property`); a load of the whole
   view is, on the cell alone, the same answer (`ox_frame`, `ox_frame_covering`); the trap a
   checked load observes through the record survives a store to the cell
   (`frame_outcome_kept`).
4. Guarded locality and realisation are stated through the view's parts (`InView`, `ViewPart`)
   and unfold to the composition with the view, by definition (`localG_join`,
   `realises_iff_join`).
-/

namespace FVM.Tests.Core.Memory.Bridge

open FVM.Memory FVM.Tests.Core.Memory.Toy FVM.Tests.Core.Memory.Sep MemModel

/-! ## Coverage is needed, and the toy's requests' `LocalG` through `LocalG.of_spec` -/

open MProp

theorem ms_wf : MemModel.Wf ms := fun b hb => by
  show (if b = 0 then some 1 else none) = none
  rw [ite_eq_right_iff.2 (fun h => by simp [ms] at hb; omega)]

theorem join_view_emp (m : TM) : Res.Join (view m) Res.emp (view m) :=
  (Res.Join.emp_left_iff.2 rfl).comm

/-- **An untrue post is refuted** (this does *not* show that read coverage is needed): at `ms`
the cell holds `7`, so the post "the answer is `0`" fails; the same refutation works when the
precondition owns the cell. An uncovered load is local (`load_uncovered_localG`); read coverage is
needed by `transport` (`transport_needs_reads`). -/
theorem load_not_localG_uncovered (G' : Nat → Nat × Nat → Nat × Nat → Prop) :
    ¬ LocalG TM (.load (0, 0)) (fun _ => True) MProp.emp (fun v _ => v = 0) G' (fun _ => True) := by
  intro h
  have := h ms Res.emp (view ms) ms_wf trivial (join_view_emp ms) rfl
  obtain ⟨-, _, h0, -⟩ := this
  cases h0


/-- **An uncovered load is local**: the precondition owns half of block 0's record (length 1),
not the cell `(0, 0)`; the load cannot fail and leaves the owned part as it was. -/
theorem load_uncovered_localG :
    LocalG TM (.load (0, 0)) (fun _ => True) (recPt 0 Perm.half 1)
      (fun _ => recPt 0 Perm.half 1) (fun _ g g' => g' = g) (fun _ => False) := by
  apply LocalG.of_spec_w
  rintro m b c - - hj hpre
  have hlen : m.len 0 = some 1 := Res.info_of_join hj hpre.1
  have hc : m.cell (0, 0) = some (m.data 0 0) := by simp [TM.cell, hlen]
  refine ⟨fun _ h => h.elim, fun _ h => h.elim, ?_⟩
  have hrun : MemModel.run (μ := TM) (TOp.load (0, 0)) m = .ok (m.data 0 0, m) := by
    show TOp.run _ _ = _; simp [TOp.run, hc]
  rw [hrun]
  exact ⟨rfl, by rw [Res.after_self hj]; exact hpre⟩

theorem run_load_ms : MemModel.run (μ := TM) (TOp.load (0, 0)) ms = .ok (7, ms) := rfl

/-- The toy state `ms` with `8` instead of `7` in its only cell. -/
def ms8 : TM := ⟨fun b => if b = 0 then some 1 else none, fun _ _ => 8, 1, 1⟩

theorem ms8_wf : MemModel.Wf ms8 := fun b hb => by
  show (if b = 0 then some 1 else none) = none
  rw [ite_eq_right_iff.2 (fun h => by simp [ms8] at hb; omega)]

theorem run_load_ms8 : MemModel.run (μ := TM) (TOp.load (0, 0)) ms8 = .ok (8, ms8) := rfl

/-- Half of block 0's record, length 1. -/
def bRec : Res Nat (Nat × Nat) Nat Nat :=
  ⟨Frag.emp, fun k => if k = 0 then some (Perm.half, 1) else none⟩

theorem join_bRec (m : TM) (hm : m.len = fun b => if b = 0 then some 1 else none) :
    Res.Join ⟨(view m).cells, bRec.recs⟩ bRec (view m) := by
  refine ⟨fun l => (EJoin.none_right).2 rfl, fun k => ?_⟩
  by_cases hk : k = 0
  · subst hk
    show EJoin (some (Perm.half, 1)) (some (Perm.half, 1)) ((m.len 0).map _)
    rw [hm]
    exact EJoin.half_half
  · show EJoin (if k = 0 then _ else none) (if k = 0 then _ else none) ((m.len k).map _)
    rw [hm]; simp only [hk, ↓reduceIte, Option.map_none]; rfl

/-- **What read coverage is for**: `transport`'s conclusion fails without it. Two invariant
states with the same global part both contain the record-only owned part `bRec`, and a load of
the unowned cell answers `7` in one and `8` in the other. -/
theorem transport_needs_reads :
    MemModel.Wf ms ∧ MemModel.Wf ms8 ∧ MemModel.glob ms = MemModel.glob ms8 ∧
      Res.Join ⟨(view ms).cells, bRec.recs⟩ bRec (view ms) ∧
      Res.Join ⟨(view ms8).cells, bRec.recs⟩ bRec (view ms8) ∧
      ¬ OwnedOutcome bRec ms ms8 (MemModel.run (TOp.load (0, 0)) ms)
        (MemModel.run (TOp.load (0, 0)) ms8) := by
  refine ⟨ms_wf, ms8_wf, rfl, join_bRec ms rfl, join_bRec ms8 rfl, ?_⟩
  rw [run_load_ms, run_load_ms8]
  rintro ⟨h, -⟩
  simp at h

/-- **Write coverage must be full.** Owning half of the cell a store writes (the context holds the
other half) is not enough, whatever the post, the modifies relation and the failures admitted:
the context's half keeps the old value. -/
theorem store_not_localG_half (post : Unit → MProp Nat (Nat × Nat) Nat Nat)
    (G' : Unit → Nat × Nat → Nat × Nat → Prop) (fails : TErr → Prop) :
    ¬ LocalG TM (.store (0, 0) 5) (fun _ => True) (cellPt (0, 0) Perm.half 7) post G' fails := by
  intro h
  let b : Res Nat (Nat × Nat) Nat Nat :=
    ⟨fun l => if l = (0, 0) then some (Perm.half, 7) else none, Frag.emp⟩
  let c : Res Nat (Nat × Nat) Nat Nat :=
    ⟨fun l => if l = (0, 0) then some (Perm.half, 7) else none, (view ms).recs⟩
  have hj : Res.Join c b (view ms) := by
    refine ⟨fun l => ?_, fun k => (EJoin.none_right).2 rfl⟩
    by_cases hl : l = (0, 0)
    · subst hl
      refine ⟨rfl, Perm.full, ?_, rfl⟩
      simp only [Perm.full, Perm.half]; grind
    · have : (view ms).cells l = none := by
        show (TM.cell ms l).map _ = none
        simp only [TM.cell, ms]
        by_cases h0 : l.1 = 0
        · have : ¬ l.2 < 1 := fun h1 => hl (Prod.ext h0 (by omega))
          simp [h0, this]
        · simp [h0]
      simp only [c, b, hl, ↓reduceIte, this]; rfl
  have hpre : cellPt (0, 0) Perm.half 7 b :=
    ⟨rfl, fun k hk => by simp [b, hk], fun _ => rfl⟩
  have := h ms b c ms_wf trivial hj hpre
  revert this
  show (match TOp.run (.store (0, 0) 5) ms with
    | .ok (v, m') => G' v (glob ms) (glob m') ∧ ∃ b', post v b' ∧ Res.Join c b' (view m')
    | .error e => fails e) → False
  simp only [TOp.run]
  rintro ⟨-, b', -, hj'⟩
  have h00 := hj'.1 (0, 0)
  simp only [c, ↓reduceIte] at h00
  revert h00
  cases b'.cells (0, 0) with
  | none =>
    intro h00
    have := congrArg (Option.map Prod.snd) h00
    simp [view, Frag.view, MemModel.cell?, TM.cell, ms] at this
  | some e =>
    obtain ⟨q, w⟩ := e; rintro ⟨-, s, -, h00⟩
    have := congrArg (Option.map Prod.snd) h00
    simp [view, Frag.view, MemModel.cell?, TM.cell, ms] at this

/-- The cell a store writes holds the new value. -/
theorem cell_store_self {m : TM} {l : Nat × Nat} (w : Nat) (hm : (m.cell l).isSome) :
    TM.cell { m with data := fun b o => if b = l.1 ∧ o = l.2 then w else m.data b o } l
      = some w := by
  obtain ⟨n, hn, hl⟩ := cell_isSome.1 hm
  simp [TM.cell, hn, hl]

/-- **Worked use of `LocalG.of_spec`: a store.** Full ownership of the cell, any value before,
the new value after; the global part unchanged; no failure. -/
theorem store_localG (l : Nat × Nat) (x w : Nat) :
    LocalG TM (.store l w) (fun _ => True) (cellPt l Perm.full x) (fun _ => cellPt l Perm.full w)
      (fun _ g g' => g' = g) (fun _ => False) := by
  apply LocalG.of_spec
  rintro m b c - - hj ⟨hl, hother, hrecs⟩
  have hx : m.cell l = some x := Res.cell_of_join hj hl
  refine ⟨⟨fun k hk => by subst hk; rw [hl]; rfl, fun k hk => ⟨x, by subst hk; exact hl⟩,
    fun _ h => h.elim, fun _ h => h.elim⟩, ?_⟩
  have hrun : MemModel.run (μ := TM) (TOp.store l w) m =
      .ok ((), { m with data := fun b o => if b = l.1 ∧ o = l.2 then w else m.data b o }) := by
    show TOp.run _ _ = _; simp [TOp.run, hx]
  rw [hrun]
  refine ⟨rfl, ?_, fun k hk => ?_, fun k => ?_⟩
  · show (Frag.after b.cells (MemModel.cell? m) (MemModel.cell? _)) l = _
    simp only [Frag.after, hl]
    show (TM.cell _ l).map _ = _
    rw [cell_store_self w (by rw [hx]; rfl)]; rfl
  · show (Frag.after b.cells (MemModel.cell? m) (MemModel.cell? _)) k = _
    simp only [Frag.after, hother k hk]
    cases hc : MemModel.cell? m k with
    | some _ => rfl
    | none =>
      have hc' : TM.cell
          { m with data := fun b o => if b = l.1 ∧ o = l.2 then w else m.data b o } k = none :=
        cell_none_of_len (m := m) rfl hc
      show Option.map _ (TM.cell _ k) = none
      rw [hc']; rfl
  · show (Frag.after b.recs (MemModel.info? m) (MemModel.info? _)) k = _
    simp only [Frag.after, hrecs k]
    cases hc : MemModel.info? m k with
    | some _ => rfl
    | none => rfl

/-- A fresh block `v` of `n` cells, all `0`, and its record, owned in full. -/
def blockPt (v n : Nat) : MProp Nat (Nat × Nat) Nat Nat := fun r =>
  r.recs v = some (Perm.full, n) ∧ (∀ k, k ≠ v → r.recs k = none) ∧
    ∀ l, r.cells l = if l.1 = v ∧ l.2 < n then some (Perm.full, 0) else none

/-- **Worked use of `LocalG.of_spec`: an allocation** (creation). From nothing, the new block and
its record are owned in full; the global part moves `next` by one; running out of capacity is the
failure it admits (`exhausted`). -/
theorem alloc_localG (n : Nat) :
    LocalG TM (.alloc n) (fun _ => True) MProp.emp (fun v => blockPt v n)
      (fun v g g' => v = g.1 ∧ g' = (g.1 + 1, g.2)) (fun e => TErr.kind e = .exhausted) := by
  apply LocalG.of_spec
  rintro m b c hwf - hj rfl
  refine ⟨⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩, ?_⟩
  have hnone : m.len m.next = none := hwf _ (Nat.le_refl _)
  by_cases hcap : m.next < m.cap
  · have hrun : MemModel.run (μ := TM) (TOp.alloc n) m = .ok (m.next, { m with
        len := fun b => if b = m.next then some n else m.len b
        data := fun b o => if b = m.next then 0 else m.data b o
        next := m.next + 1 }) := by
      show TOp.run _ _ = _; simp [TOp.run, hcap]
    rw [hrun]
    refine ⟨⟨rfl, rfl⟩, ?_, fun k hk => ?_, fun l => ?_⟩
    · show Frag.after Frag.emp (MemModel.info? m) (MemModel.info? _) m.next = _
      simp only [Frag.after, Frag.emp]
      rw [show MemModel.info? (μ := TM) m m.next = none from hnone]
      show Option.map _ (if m.next = m.next then some n else m.len m.next) = _
      simp
    · show Frag.after Frag.emp (MemModel.info? m) (MemModel.info? _) k = _
      simp only [Frag.after, Frag.emp]
      cases hc : MemModel.info? m k with
      | some _ => rfl
      | none =>
        show Option.map _ (if k = m.next then some n else m.len k) = _
        simp only [hk, ↓reduceIte]; rw [show m.len k = none from hc]; rfl
    · show Frag.after Frag.emp (MemModel.cell? m) (MemModel.cell? _) l = _
      simp only [Frag.after, Frag.emp]
      by_cases hl : l.1 = m.next
      · rw [show MemModel.cell? (μ := TM) m l = none from by
          show TM.cell m l = none; simp [TM.cell, hl, hnone]]
        show Option.map _ (TM.cell _ l) = _
        by_cases hn : l.2 < n <;> simp [TM.cell, hl, hn]
      · have hsame : MemModel.cell? (μ := TM) { m with
            len := fun b => if b = m.next then some n else m.len b
            data := fun b o => if b = m.next then 0 else m.data b o
            next := m.next + 1 } l = MemModel.cell? m l := by
          show TM.cell _ l = TM.cell m l; simp [TM.cell, hl]
        rw [hsame]
        simp only [hl, false_and, ↓reduceIte]
        cases MemModel.cell? m l <;> rfl
  · have hrun : MemModel.run (μ := TM) (TOp.alloc n) m = .error .oom := by
      show TOp.run _ _ = _; simp [TOp.run, hcap]
    rw [hrun]; rfl

/-- A whole block owned in full: its record (length `n`) and each of its `n` cells, any values. -/
def blockOwn (v n : Nat) : MProp Nat (Nat × Nat) Nat Nat := fun r =>
  r.recs v = some (Perm.full, n) ∧ (∀ k, k ≠ v → r.recs k = none) ∧
    ∀ l, (l.1 = v ∧ l.2 < n → ∃ x, r.cells l = some (Perm.full, x)) ∧
      (¬ (l.1 = v ∧ l.2 < n) → r.cells l = none)

/-- **Worked use of `LocalG.of_spec`: `free`** (removal). The whole block, record and cells,
owned in full, is consumed; for `n = 0` the precondition is the record alone. -/
theorem free_localG (v n : Nat) :
    LocalG TM (.free v) (fun _ => True) (blockOwn v n) (fun _ => MProp.emp)
      (fun _ g g' => g' = g) (fun _ => False) := by
  apply LocalG.of_spec
  rintro m b c - - hj ⟨hrec, hrecs, hcells⟩
  have hn : m.len v = some n := Res.info_of_join hj hrec
  refine ⟨⟨fun _ h => h.elim, fun l hl => ?_, fun k hk => by subst hk; rw [hrec]; rfl,
    fun k hk => ⟨n, by subst hk; exact hrec⟩⟩, ?_⟩
  · obtain ⟨h1, n', hn', h2⟩ := hl
    rw [hn] at hn'; cases hn'
    obtain ⟨x, hx⟩ := (hcells l).1 ⟨h1, h2⟩
    exact ⟨x, hx⟩
  have hrun : MemModel.run (μ := TM) (TOp.free v) m =
      .ok ((), { m with len := fun b' => if b' = v then none else m.len b' }) := by
    show TOp.run _ _ = _; simp [TOp.run, hn]
  rw [hrun]
  refine ⟨rfl, ?_⟩
  show Res.mk _ _ = Res.mk _ _
  congr 1
  · funext l
    show Frag.after b.cells (MemModel.cell? m) (MemModel.cell? _) l = none
    have hgone : TM.cell { m with len := fun b' => if b' = v then none else m.len b' } l =
        if l.1 = v then none else m.cell l := by
      by_cases h : l.1 = v <;> simp [TM.cell, h]
    simp only [Frag.after]
    cases hb : b.cells l with
    | some e =>
      obtain ⟨p, x⟩ := e
      have h1 : l.1 = v := Classical.byContradiction fun h1 => by
        rw [(hcells l).2 (fun hh => h1 hh.1)] at hb; cases hb
      show Option.map _ (TM.cell _ l) = none
      rw [hgone]; simp only [h1, ↓reduceIte]; rfl
    | none =>
      cases hc : MemModel.cell? m l with
      | some _ => rfl
      | none =>
        show Option.map _ (TM.cell _ l) = none
        rw [hgone]; split
        · rfl
        · rw [show m.cell l = none from hc]; rfl
  · funext k
    show Frag.after b.recs (MemModel.info? m) (MemModel.info? _) k = none
    simp only [Frag.after]
    by_cases hk : k = v
    · subst hk; rw [hrec]; show Option.map _ (if k = k then none else m.len k) = none; simp
    · rw [hrecs k hk]
      cases hc : MemModel.info? m k with
      | some _ => rfl
      | none =>
        show Option.map _ (if k = v then none else m.len k) = none
        simp only [hk, ↓reduceIte]; rw [show m.len k = none from hc]; rfl

/-- One block `0` with no cells (length 0). -/
def mz : TM := ⟨fun b => if b = 0 then some 0 else none, fun _ _ => 0, 1, 1⟩

/-- **A context cannot keep part of the record of a block being freed**, even when the block has
no cells: with half of the record of the zero-cell block `0` owned (the context holds the other
half), `free 0` is not local, whatever the post, the modifies relation and the failures admitted.
Coverage excludes this case (the record is in `wrecs`, so it must be owned in full); `free_localG`
with `n = 0` is the local spec. -/
theorem free_not_localG_half_record (post : Unit → MProp Nat (Nat × Nat) Nat Nat)
    (G' : Unit → Nat × Nat → Nat × Nat → Prop) (fails : TErr → Prop) :
    ¬ LocalG TM (.free 0) (fun _ => True) (recPt 0 Perm.half 0) post G' fails := by
  intro h
  let b : Res Nat (Nat × Nat) Nat Nat :=
    ⟨Frag.emp, fun k => if k = 0 then some (Perm.half, 0) else none⟩
  have hwf : MemModel.Wf mz := fun k hk => by
    show (if k = 0 then some 0 else none) = none
    rw [ite_eq_right_iff.2 (fun h => by simp [mz] at hk; omega)]
  have hnocell : ∀ l, (view mz).cells l = none := fun l => by
    show (TM.cell mz l).map _ = none
    simp only [TM.cell, mz]
    by_cases h0 : l.1 = 0 <;> simp [h0]
  have hj : Res.Join b b (view mz) := by
    refine ⟨fun l => by rw [hnocell]; rfl, fun k => ?_⟩
    by_cases hk : k = 0
    · subst hk
      refine ⟨rfl, Perm.full, ?_, rfl⟩
      simp only [Perm.full, Perm.half]; grind
    · have : (view mz).recs k = none := by
        show (mz.len k).map _ = none
        simp [mz, hk]
      simp only [b, hk, ↓reduceIte, this]; rfl
  have hpre : recPt 0 Perm.half 0 b := ⟨rfl, fun k hk => by simp [b, hk], fun _ => rfl⟩
  have := h mz b b hwf trivial hj hpre
  revert this
  show (match TOp.run (.free 0) mz with
    | .ok (v, m') => G' v (glob mz) (glob m') ∧ ∃ b', post v b' ∧ Res.Join b b' (view m')
    | .error e => fails e) → False
  simp only [TOp.run, mz]
  rintro ⟨-, b', -, hj'⟩
  have h0 := hj'.2 0
  revert h0
  cases b'.recs 0 with
  | none =>
    intro h0
    have := congrArg Option.isSome h0
    simp [view, Frag.view, MemModel.info?] at this
  | some e =>
    obtain ⟨q, w⟩ := e; rintro ⟨-, s, -, h0⟩
    have := congrArg Option.isSome h0
    simp [view, Frag.view, MemModel.info?] at this

/-- **A load**: any permission on the cell; the answer is its value; nothing changes. -/
theorem load_localG (l : Nat × Nat) (p : Perm) (x : Nat) :
    LocalG TM (.load l) (fun _ => True) (cellPt l p x) (fun v b => v = x ∧ cellPt l p x b)
      (fun _ g g' => g' = g) (fun _ => False) := by
  apply LocalG.of_spec
  rintro m b c - - hj hpre
  have hx : m.cell l = some x := Res.cell_of_join hj hpre.1
  refine ⟨⟨fun k hk => by rw [show k = l from hk, hpre.1]; rfl, fun _ h => h.elim,
    fun _ h => h.elim, fun _ h => h.elim⟩, ?_⟩
  have hrun : MemModel.run (μ := TM) (TOp.load l) m = .ok (x, m) := by
    show TOp.run _ _ = _; simp [TOp.run, hx]
  rw [hrun]
  exact ⟨rfl, rfl, by rw [Res.after_self hj]; exact hpre⟩

/-- **Using a `LocalG` without failures** (`LocalG.run_ok`): the store succeeds at `ms` with the
record as the context, and the cell holds the new value afterwards, read off the new owned part
without unfolding `run`. -/
example : ∃ m', MemModel.run (μ := TM) (TOp.store (0, 0) 5) ms = .ok ((), m') ∧
    cell? (μ := TM) m' (0, 0) = some 5 := by
  obtain ⟨v, m', hr, -, b', hb', hj'⟩ := LocalG.run_ok (μ := TM) (store_localG (0, 0) 7 5) ms_wf
    trivial join_ms ⟨rfl, fun k hk => by simp [cell00, hk], fun _ => rfl⟩
  cases v
  exact ⟨m', hr, Res.cell_of_join hj' hb'.1⟩

/-- **Local, yet a `miss` of the induced action**: the owned part `bRec` (half of block 0's record)
satisfies the precondition of the local load `load_uncovered_localG`, yet the induced action of that
load on `bRec` is a `miss` (strict coverage asks for the read cell), and by `induced_det` never an
answer. -/
theorem load_local_but_miss :
    recPt (Blk := Nat) (Loc := Nat × Nat) (Cell := Nat) 0 Perm.half 1 bRec ∧
      Induced TM (TOp.load (0, 0)) (glob ms) bRec .miss ∧
      ∀ v g' r', ¬ Induced TM (TOp.load (0, 0)) (glob ms) bRec (.ok v g' r') := by
  have hmiss : Induced TM (TOp.load (0, 0)) (glob ms) bRec .miss :=
    ⟨ms, ⟨ms_wf, rfl, _, join_bRec ms rfl⟩, fun h => by
      have := h.reads (0, 0) rfl
      simp [bRec, Frag.emp] at this⟩
  exact ⟨⟨rfl, fun k hk => by simp [bRec, hk], fun _ => rfl⟩, hmiss,
    fun v g' r' h => by cases induced_det (μ := TM) _ hmiss h⟩

/-! ## `LocalG` through a representative state -/

/-- **`of_rep`**: the load's spec, from one representative state per global part and owned part.
The representative here is the state the hypothesis provides; `load_localG_canon`, later in this
module, picks a canonical small state instead. Through `transport`, so through the toy's read
determinism. -/
theorem load_localG_rep (l : Nat × Nat) (p : Perm) (x : Nat) :
    LocalG TM (.load l) (fun _ => True) (cellPt l p x) (fun v b => v = x ∧ cellPt l p x b)
      (fun _ g g' => g' = g) (fun _ => False) := by
  apply LocalG.of_rep
  rintro g b - hpre ⟨m, c, hwf, hg, hj⟩
  have hx : m.cell l = some x := Res.cell_of_join hj hpre.1
  have hrun : MemModel.run (μ := TM) (TOp.load l) m = .ok (x, m) := by
    show TOp.run _ _ = _; simp [TOp.run, hx]
  refine ⟨m, c, hwf, hg, hj, ⟨fun k hk => by rw [show k = l from hk, hpre.1]; rfl,
    fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩, ?_⟩
  rw [hrun]
  exact ⟨rfl, rfl, by rw [Res.after_self hj]; exact hpre⟩

/-- The canonical representative for a load of `l` whose cell holds `x`, at global part `g`:
block `l.1` alone, of length `l.2 + 1`, every datum `x`. It is built from `g`, `l` and `x` only,
not from the state at hand. -/
def loadRep (g l : Nat × Nat) (x : Nat) : TM :=
  ⟨fun b => if b = l.1 then some (l.2 + 1) else none, fun _ _ => x, g.1, g.2⟩

theorem loadRep_cell (g l : Nat × Nat) (x : Nat) : (loadRep g l x).cell l = some x := by
  simp [TM.cell, loadRep]

/-- The representative satisfies the invariant when the cell's block is less than `next`. -/
theorem loadRep_wf {g l : Nat × Nat} {x : Nat} (h : l.1 < g.1) :
    MemModel.Wf (loadRep g l x) := fun b hb => by
  show (if b = l.1 then some (l.2 + 1) else none) = none
  have hb' : g.1 ≤ b := hb
  rw [ite_eq_right (by omega)]

/-- The context of the owned cell in the representative: the rest of its view. -/
def loadRepCtx (g l : Nat × Nat) (x : Nat) : Res Nat (Nat × Nat) Nat Nat :=
  ⟨fun k => if k = l then none else (view (μ := TM) (loadRep g l x)).cells k,
    (view (μ := TM) (loadRep g l x)).recs⟩

/-- The owned cell, in full, is part of the representative's view. -/
theorem join_loadRep {g l : Nat × Nat} {x : Nat} {b : Res Nat (Nat × Nat) Nat Nat}
    (hb : cellPt l Perm.full x b) :
    Res.Join (loadRepCtx g l x) b (view (μ := TM) (loadRep g l x)) := by
  obtain ⟨hl, hother, hrecs⟩ := hb
  refine ⟨fun k => ?_, fun k => ?_⟩
  · by_cases hk : k = l
    · subst hk
      show EJoin (if k = k then none else _) (b.cells k) ((TM.cell (loadRep g k x) k).map _)
      rw [ite_eq_left rfl, hl, loadRep_cell]
      rfl
    · show EJoin (if k = l then none else _) (b.cells k) _
      rw [ite_eq_right hk, hother k hk]
      exact EJoin.none_right.2 rfl
  · show EJoin _ (b.recs k) _
    rw [hrecs k]
    exact EJoin.none_right.2 rfl

/-- **`of_rep` with a canonical representative**: the load's spec at full permission, proved only
at `loadRep g l x`, a state built from the global part and the owned cell alone. Through
`transport`, it holds at every state containing the cell, whatever its other blocks and data. -/
theorem load_localG_canon (l : Nat × Nat) (x : Nat) :
    LocalG TM (.load l) (fun _ => True) (cellPt l Perm.full x)
      (fun v b => v = x ∧ cellPt l Perm.full x b) (fun _ g g' => g' = g) (fun _ => False) := by
  apply LocalG.of_rep
  rintro g b - hpre ⟨m, c, hwf, hg, hj⟩
  -- the cell's block is less than `next`, since `m` has the cell and satisfies the invariant
  have hlt : l.1 < g.1 := by
    have hc : m.cell l = some x := Res.cell_of_join hj hpre.1
    obtain ⟨n, hn, -⟩ := cell_isSome.1 (show (m.cell l).isSome by rw [hc]; rfl)
    have hwf' : ∀ k, m.next ≤ k → m.len k = none := hwf
    have hg1 : m.next = g.1 := congrArg Prod.fst hg
    refine Nat.lt_of_not_le fun hle => ?_
    have := hwf' l.1 (by rw [hg1]; exact hle)
    rw [hn] at this; cases this
  have hj₀ := join_loadRep (g := g) hpre
  refine ⟨loadRep g l x, loadRepCtx g l x, loadRep_wf hlt, rfl, hj₀,
    ⟨fun k hk => by rw [show k = l from hk, hpre.1]; rfl, fun _ h => h.elim, fun _ h => h.elim,
      fun _ h => h.elim⟩, ?_⟩
  have hrun : MemModel.run (μ := TM) (TOp.load l) (loadRep g l x) = .ok (x, loadRep g l x) := by
    show TOp.run _ _ = _; simp [TOp.run, loadRep_cell]
  rw [hrun]
  exact ⟨rfl, rfl, by rw [Res.after_self hj₀]; exact hpre⟩

/-- Blocks `0` and `1`, of length 2, all data `7`: it contains the cell `(0, 0)` holding `7`. -/
def ms2 : TM := ⟨fun b => if b < 2 then some 2 else none, fun _ _ => 7, 2, 2⟩

/-- The representative of `ms2`'s global part is not `ms2`: it has no block `1`. So
`load_localG_canon` reaches `ms2` only through `transport`. -/
example : loadRep (glob ms2) (0, 0) 7 ≠ ms2 := by
  intro h
  have := congrArg (fun m : TM => m.len 1) h
  simp [loadRep, ms2] at this

/-! ## The frame theorems at toy steps

The state `ms` (block `0` of length 1 holding `7`) is the record `rec0` composed with the cell
`cell00` (`join_ms`); the cell is owned, the record is its context. -/

/-- `ms` realises the owned cell. -/
theorem realises_cell00 : Realises (glob ms) cell00 ms := ⟨ms_wf, rfl, rec0, join_ms⟩

/-- `ms` realises its whole view. -/
theorem realises_view : Realises (glob ms) (view (μ := TM) ms) ms :=
  ⟨ms_wf, rfl, Res.emp, Res.Join.emp_left_iff.2 rfl⟩

/-- The cell covers a store to it. -/
theorem cov_store : Covers cell00 (TOp.fp (.store (0, 0) 5) ms) :=
  ⟨fun l hl => by subst hl; rfl, fun l hl => ⟨7, by subst hl; rfl⟩, fun _ h => h.elim,
    fun _ h => h.elim⟩

/-- The cell covers a load of it. -/
theorem cov_load : Covers cell00 (TOp.fp (.load (0, 0)) ms) :=
  ⟨fun l hl => by subst hl; rfl, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩

/-- The record covers a checked load past the end of its block: it reads the record only. -/
theorem cov_check : Covers rec0 (TOp.fp (.loadChecked (0, 1)) ms) :=
  ⟨fun _ ⟨_, n, hn, hlt⟩ => by
      have : n = 1 := Option.some.inj hn.symm
      subst this; exact absurd hlt (by decide),
    fun _ h => h.elim, fun k hk => by subst hk; rfl, fun _ h => h.elim⟩

/-- `ms` after `store (0, 0) 5`. -/
def msSt : TM := { ms with data := fun b o => if b = 0 ∧ o = 0 then 5 else ms.data b o }

theorem run_store_ms : MemModel.run (μ := TM) (TOp.store (0, 0) 5) ms = .ok ((), msSt) := rfl

/-- `ms` after `grow 0 1 true`: the cell `(0, 1)` is created. -/
def msGr : TM :=
  { ms with
    len := fun b => if b = 0 then some 2 else ms.len b
    data := fun b o => if b = 0 ∧ 1 ≤ o then 0 else ms.data b o }

theorem run_grow_ms : MemModel.run (μ := TM) (TOp.grow 0 1 true) ms = .ok (true, msGr) := rfl

/-- `frame_none_of_no_record`: the context owns nothing of block `1`, which has no record. -/
example : rec0.recs 1 = none ∧ ∀ l : Nat × Nat, l.1 = 1 → rec0.cells l = none :=
  frame_none_of_no_record (μ := TM) ms_wf join_ms rfl

/-- `frame_created_cell`: with the record owned (it covers `grow`), the context, here the cell,
does not own the record of block `0`, in which `grow` creates the cell `(0, 1)`. -/
example : cell00.recs 0 = none :=
  frame_created_cell (μ := TM) ms_wf run_grow_ms join_ms.comm
    ⟨fun _ h => h.elim, fun _ h => h.elim, fun k hk => by subst hk; rfl,
      fun k hk => ⟨1, by subst hk; rfl⟩⟩ (l := (0, 1)) rfl rfl

/-- `frame_property`, first part: after the store, the context composes with the cell's new owned
part into the new view. -/
example : Res.Join rec0 (cell00.after ms msSt) (view (μ := TM) msSt) :=
  (frame_property (TOp.store (0, 0) 5) ms_wf join_ms cov_store).1 () msSt run_store_ms

/-- `ms` with other data outside its only cell. -/
def msJ : TM := ⟨fun b => if b = 0 then some 1 else none, fun b o => if b = 0 ∧ o = 0 then 7 else 3,
  1, 1⟩

theorem msJ_wf : MemModel.Wf msJ := fun b hb => by
  show (if b = 0 then some 1 else none) = none
  rw [ite_eq_right_iff.2 (fun h => by simp [msJ] at hb; omega)]

/-- `msJ` has the view of `ms`. -/
theorem view_msJ : view (μ := TM) msJ = view (μ := TM) ms := by
  have hc : cell? (μ := TM) msJ = cell? (μ := TM) ms := by
    funext l
    obtain ⟨b, o⟩ := l
    show TM.cell msJ (b, o) = TM.cell ms (b, o)
    by_cases hb : b = 0
    · subst hb
      by_cases ho : o < 1
      · obtain rfl : o = 0 := by omega
        rfl
      · simp [TM.cell, msJ, ms, ho]
    · simp [TM.cell, msJ, ms, hb]
  show Res.mk _ _ = Res.mk _ _
  rw [hc]; rfl

/-- `frame_property`, second part: the store's response seen from the cell (answer, new global
part, new owned part) is the same in `msJ`, whose data outside the cell differ. -/
example : OwnedOutcome cell00 ms msJ (MemModel.run (μ := TM) (TOp.store (0, 0) 5) ms)
    (MemModel.run (μ := TM) (TOp.store (0, 0) 5) msJ) :=
  (frame_property (TOp.store (0, 0) 5) ms_wf join_ms cov_store).2 msJ rec0 msJ_wf rfl
    (show Res.Join rec0 cell00 (view msJ) from view_msJ ▸ join_ms)

/-- `ox_frame_at`: at `ms`, the whole view covers the store, and its success composes the record
with the cell's new owned part into the view's. -/
example : ∀ v m', MemModel.run (μ := TM) (TOp.store (0, 0) 5) ms = .ok (v, m') →
    Res.Join rec0 (cell00.after ms m') ((view (μ := TM) ms).after ms m') := by
  rcases (ox_frame_at (TOp.store (0, 0) 5) join_ms realises_view).2 with h | h
  · exact absurd cov_store h
  · exact h.2

/-- The induced action of a load of `(0, 0)` on the whole view: the answer `7`. -/
theorem induced_view_load :
    Induced TM (TOp.load (0, 0)) (glob ms) (view (μ := TM) ms)
      (.ok 7 (glob ms) ((view (μ := TM) ms).after ms ms)) :=
  ⟨ms, ms, realises_view, Covers.of_join join_ms cov_load, rfl, rfl, rfl⟩

/-- `ox_frame`: on the cell alone, the load misses or gives the same answer, the record composing
with the cell's new owned part. -/
example : Induced TM (TOp.load (0, 0)) (glob ms) cell00 .miss ∨
    ∃ b', Induced TM (TOp.load (0, 0)) (glob ms) cell00 (.ok 7 (glob ms) b') ∧
      Res.Join rec0 b' ((view (μ := TM) ms).after ms ms) :=
  ox_frame (TOp.load (0, 0)) join_ms induced_view_load

/-- `ox_frame_covering`: the cell covers the load at `ms`, so it does not miss: the same answer. -/
example : ∃ b', Induced TM (TOp.load (0, 0)) (glob ms) cell00 (.ok 7 (glob ms) b') ∧
    Res.Join rec0 b' ((view (μ := TM) ms).after ms ms) :=
  ox_frame_covering (TOp.load (0, 0)) realises_cell00 cov_load join_ms induced_view_load

/-- `frame_outcome_kept`: the store to the cell keeps the global part, so the trap that a checked
load past the end observes through the record is still there after it. -/
example : MemModel.run (μ := TM) (TOp.loadChecked (0, 1)) msSt = .error .trap := by
  have h := frame_outcome_kept (TOp.loadChecked (0, 1)) ms_wf run_store_ms rfl join_ms cov_store
    cov_check
  rw [show MemModel.run (μ := TM) (TOp.loadChecked (0, 1)) ms = .error .trap from rfl] at h
  revert h
  cases MemModel.run (μ := TM) (TOp.loadChecked (0, 1)) msSt with
  | error e => intro h; cases h; rfl
  | ok r => obtain ⟨_, _⟩ := r; exact fun h => h.elim

/-! ## Stated through the view's parts, by definition -/

/-- **Guarded locality is the composition with the view**, by definition: a `LocalG` without
failures runs from a raw composition with the view, and ends in one (`LocalG.run_ok`). -/
theorem localG_join {β : Type} {o : TOp β} {G : Nat × Nat → Prop}
    {pre : MProp Nat (Nat × Nat) Nat Nat} {post : β → MProp Nat (Nat × Nat) Nat Nat}
    {G' : β → Nat × Nat → Nat × Nat → Prop} (h : LocalG TM o G pre post G' fun _ => False)
    {m : TM} {b c : Res Nat (Nat × Nat) Nat Nat} (hwf : Wf m) (hG : G (glob m))
    (hj : Res.Join c b (view m)) (hpre : pre b) :
    ∃ v m', MemModel.run o m = .ok (v, m') ∧ G' v (glob m) (glob m') ∧
      ∃ b', post v b' ∧ Res.Join c b' (view m') :=
  LocalG.run_ok h hwf hG hj hpre

/-- **Realisation unfolds to the composition with the view**, by definition. -/
theorem realises_iff_join (g : Nat × Nat) (r : Res Nat (Nat × Nat) Nat Nat) (m : TM) :
    Realises g r m ↔ Wf m ∧ glob m = g ∧ ∃ d, Res.Join d r (view m) :=
  Iff.rfl

end FVM.Tests.Core.Memory.Bridge
