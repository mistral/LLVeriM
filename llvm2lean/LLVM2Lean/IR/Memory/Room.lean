import LLVM2Lean.IR.Memory.Addr

/-!
# Room for a new block

(docs: pointers, "What a proof can use about addresses")

An allocation fails with `oom` exactly when no address below the target's bound is admissible
(`Mem.alloc_oom`): the oracle chooses each block's address, so the alive blocks may be scattered
anywhere below the bound. This module gives a sufficient condition for room that does not depend
on where they are: **few and small alive blocks leave room for a small new one**, whatever the
layout the oracle drew.

**The pigeonhole** (`Layout.exists_admissible`): take the candidate addresses `D·1, D·2, …,
D·(n+1)`, spaced `D = align · (size + S + 1)` apart. A block of at most `S` bytes overlaps a new
block of `size` bytes at `x` only when `x` lies in an open interval of length `size + S < D`
around it, which holds at most one candidate; a block of size `0` overlaps nothing. So `n` alive
blocks of positive size rule out at most `n` of the `n + 1` candidates, and the one left is
admissible as soon as the last candidate fits below the bound.

**The precondition a proof discharges** (`Mem.AliveWithin n S m`): at most `n` alive blocks of
positive size, and every alive block of at most `S` bytes. Allocations of at most `S` bytes keep it
with `n + 1` (`AliveWithin.alloca`, `AliveWithin.alloc`); stores, frame pushes and charges keep it
(`AliveWithin.of_blocks`); frame pops, stack ends and frees keep it (`AliveWithin.freeAll`,
`AliveWithin.endAll`, `AliveWithin.popFrame`); code blocks (`allocFunc`, size `0`) keep it
(`AliveWithin.allocFunc`).
A program whose live blocks stay bounded (no recursion, or recursion whose depth a measure bounds,
each activation with boundedly many `alloca`s) carries `AliveWithin` in its invariants, and each
`alloca`'s `oom` branch closes by `Mem.alloca_ok_of_aliveWithin`, under the arithmetic side
condition `max align 1 * (size + S + 1) * (n + 1) + size < layout.top` (`layout.top = 2 ^ 47` on
x86-64).
-/

namespace LLVM2Lean.IR
open FVM

namespace Layout

/-- A range overlaps a new block of `size` bytes at `x` (`Disjoint` fails). -/
theorem blocks_iff {x size : Nat} {r : Range} :
    ¬ Disjoint x size r ↔ size ≠ 0 ∧ r.size ≠ 0 ∧ r.base < x + size ∧ x < r.base + r.size := by
  unfold Disjoint Range.stop; omega

/-- **A range of at most `S` bytes overlaps at most one candidate** `D * j` for a new block of
`size` bytes, when `size + S < D`. -/
theorem blocks_unique {D size S j₁ j₂ : Nat} {r : Range} (hD : size + S < D) (hr : r.size ≤ S)
    (h₁ : ¬ Disjoint (D * j₁) size r) (h₂ : ¬ Disjoint (D * j₂) size r) : j₁ = j₂ := by
  rw [blocks_iff] at h₁ h₂
  rcases Nat.lt_trichotomy j₁ j₂ with hj | hj | hj
  · have : D * j₁ + D ≤ D * j₂ := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left D hj
    omega
  · exact hj
  · have : D * j₂ + D ≤ D * j₁ := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left D hj
    omega

/-- A duplicate-free list whose elements are all equal has at most one element. -/
theorem length_le_one_of_eq {C : List Nat} (hC : C.Nodup) (h : ∀ a ∈ C, ∀ b ∈ C, a = b) :
    C.length ≤ 1 := by
  cases C with
  | nil => simp
  | cons a t =>
    have : (a :: t) ⊆ [a] := fun b hb => by simp [h b hb a (by simp)]
    simpa using hC.length_le_of_subset this

/-- **The pigeonhole**: among more duplicate-free candidates than ranges of positive size, each
range of at most `S` bytes, some candidate overlaps none of them. -/
theorem exists_free {D size S : Nat} (hD : size + S < D) :
    ∀ (occ : List Range) (C : List Nat), C.Nodup → (∀ r ∈ occ, r.size ≤ S) →
      (occ.filter (·.size ≠ 0)).length < C.length →
      ∃ j ∈ C, ∀ r ∈ occ, Disjoint (D * j) size r := by
  intro occ
  induction occ with
  | nil =>
    intro C _ _ hlen
    cases C with
    | nil => simp at hlen
    | cons j _ => exact ⟨j, by simp, by simp⟩
  | cons r occ ih =>
    intro C hC hS hlen
    let C' := C.filter fun j => decide (Disjoint (D * j) size r)
    have hsplit := List.length_eq_countP_add_countP (fun j => decide (Disjoint (D * j) size r))
      (l := C)
    simp only [List.countP_eq_length_filter, Bool.decide_eq_true, decide_not] at hsplit
    have hbad : (C.filter fun j => !decide (Disjoint (D * j) size r)).length ≤ 1 := by
      refine length_le_one_of_eq (hC.sublist List.filter_sublist) fun a ha b hb => ?_
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at ha hb
      exact blocks_unique hD (hS r (by simp)) ha.2 hb.2
    have hlen' : (occ.filter (·.size ≠ 0)).length < C'.length := by
      simp only [ne_eq] at hlen ⊢
      by_cases hz : r.size = 0
      · have hall : C' = C := List.filter_eq_self.mpr fun j _ => by
          simp [Disjoint, hz]
        simp only [List.filter_cons, hz, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte] at hlen
        rw [hall]; exact hlen
      · simp only [List.filter_cons, hz, not_false_eq_true, decide_true, ↓reduceIte,
          List.length_cons] at hlen
        show _ < (C.filter _).length
        have : (C.filter fun j => decide (Disjoint (D * j) size r)).length +
            (C.filter fun j => !decide (Disjoint (D * j) size r)).length = C.length := hsplit.symm
        omega
    obtain ⟨j, hj, hfree⟩ := ih C' (hC.sublist List.filter_sublist)
      (fun r' hr' => hS r' (by simp [hr'])) hlen'
    simp only [C', List.mem_filter, decide_eq_true_eq] at hj
    exact ⟨j, hj.1, fun r' hr' => by
      simp only [List.mem_cons] at hr'
      rcases hr' with rfl | hr'
      · exact hj.2
      · exact hfree r' hr'⟩

/-- **Room for a new block**: when at most `n` ranges have positive size, each of at most `S`
bytes, a block of `size` bytes aligned to `align` has an admissible address as soon as
`align * (size + S + 1) * (n + 1) + size < L.top`, wherever the ranges lie. -/
theorem exists_admissible {L : Cfg} {occ : List Range} {size align S n : Nat} (ha : 0 < align)
    (hS : ∀ r ∈ occ, r.size ≤ S) (hn : (occ.filter (·.size ≠ 0)).length ≤ n)
    (hroom : align * (size + S + 1) * (n + 1) + size < L.top) :
    ∃ x, Admissible L occ size align x := by
  have hD : size + S < align * (size + S + 1) := by
    have := Nat.mul_le_mul_right (size + S + 1) ha; omega
  obtain ⟨j, hj, hfree⟩ := exists_free hD occ (List.range' 1 (n + 1)) List.nodup_range' hS
    (by simp only [List.length_range']; omega)
  simp only [List.mem_range'_1] at hj
  refine ⟨align * (size + S + 1) * j, ⟨⟨?_, ?_, ?_⟩, hfree⟩⟩
  · exact Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega))
  · rw [Nat.mul_assoc]; exact Nat.mul_mod_right _ _
  · have := Nat.mul_le_mul_left (align * (size + S + 1)) (show j ≤ n + 1 by omega); omega

end Layout

namespace Mem

/-- **Few and small alive blocks**: at most `n` alive blocks of positive size, and every alive block
of at most `S` bytes. Blocks of size `0` (code blocks, zero-size `alloca`s) overlap nothing, so
they are not counted. -/
structure AliveWithin (n S : Nat) (m : Mem) : Prop where
  count : (m.occupied.filter (·.size ≠ 0)).length ≤ n
  small : ∀ r ∈ m.occupied, r.size ≤ S

/-- The rivals of a new block are some of the alive blocks. -/
theorem rivals_sublist (m : Mem) (l : Live) : List.Sublist (m.rivals l) m.occupied := by
  unfold rivals; split
  · exact List.Sublist.refl _
  · exact List.nil_sublist _

/-- **An allocation finds an address** when the alive blocks are few and small
(`Layout.exists_admissible`): it never ends in `oom`. -/
theorem alloc_ne_error_of_aliveWithin {m : Mem} {n S size align c : Nat} {kind : Kind}
    {live : Live} {u l : Bool} {sp : AddrSpace} {r : Region} {cp : Bool} {e : Outcome}
    (h : m.AliveWithin n S)
    (hroom : max align 1 * (size + S + 1) * (n + 1) + size < layout.top) :
    m.alloc size align kind live c u l sp r cp ≠ .error e := by
  intro he
  obtain ⟨-, hno⟩ := alloc_oom he
  have hsub := rivals_sublist m live
  obtain ⟨x, hx⟩ := Layout.exists_admissible (L := layout) (occ := m.rivals live)
    (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_right _ _))
    (fun r hr => h.small r (hsub.subset hr))
    (Nat.le_trans (hsub.filter _).length_le h.count) hroom
  exact hno x hx

/-- **An `alloca` in a function frame, below `2 ^ 63` bytes, succeeds** when the alive blocks are
few and small. This closes the `oom` branch of an `alloca`'s VCs. -/
theorem alloca_ok_of_aliveWithin {m : Mem} {n S size align c : Nat} {sd : Bool}
    (hfr : m.frames ≠ []) (hsz : size < maxAlloc) (h : m.AliveWithin n S)
    (hroom : max align 1 * (size + S + 1) * (n + 1) + size < layout.top) :
    ∃ p m', m.alloca size align sd c = .ok (p, m') := by
  unfold alloca
  match hf : m.frames with
  | [] => exact absurd hf hfr
  | fr :: frs =>
    simp only [Nat.not_le.mpr hsz, ↓reduceIte, bind, Except.bind]
    cases ha : m.alloc size align .stack (if sd then .dead else .alive) c with
    | error e => exact absurd ha (alloc_ne_error_of_aliveWithin h hroom)
    | ok r => exact ⟨_, _, rfl⟩

/-- The same as a VC: an `alloca` in a function frame, below `2 ^ 63` bytes, does not fail. -/
theorem alloca_ne_error_of_aliveWithin {m : Mem} {n S size align c : Nat} {sd : Bool}
    {e : Outcome} (hfr : m.frames ≠ []) (hsz : size < maxAlloc) (h : m.AliveWithin n S)
    (hroom : max align 1 * (size + S + 1) * (n + 1) + size < layout.top) :
    m.alloca size align sd c ≠ .error e := by
  obtain ⟨p, m', hok⟩ := alloca_ok_of_aliveWithin (sd := sd) (c := c) hfr hsz h hroom
  rw [hok]; exact fun h => by cases h

/-! ## What keeps `AliveWithin` -/

/-- The alive blocks after appending a block. -/
theorem occupied_push (m : Mem) (k : BlockMeta) (mk : Nat) :
    ({ m with blocks := m.blocks.push k, mark := mk } : Mem).occupied =
      m.occupied ++ (if k.live = .alive then [k.range] else []) := by
  simp only [occupied, Array.toList_push, List.filter_append, List.map_append, List.filter_cons,
    List.filter_nil, decide_eq_true_eq]
  split <;> simp

theorem AliveWithin.mono {n n' S S' : Nat} {m : Mem} (h : m.AliveWithin n S) (hn : n ≤ n')
    (hS : S ≤ S') : m.AliveWithin n' S' :=
  ⟨Nat.le_trans h.count hn, fun r hr => Nat.le_trans (h.small r hr) hS⟩

/-- **What only changes the contents, the frames or the stack accounting keeps it**: stores,
frame pushes, charges. -/
theorem AliveWithin.of_blocks {n S : Nat} {m m' : Mem} (h : m.AliveWithin n S)
    (hb : m'.blocks = m.blocks) : m'.AliveWithin n S := by
  have : m'.occupied = m.occupied := by simp only [occupied, hb]
  exact ⟨this ▸ h.count, this ▸ h.small⟩

/-- Fewer alive blocks keep it. -/
theorem AliveWithin.of_sublist {n S : Nat} {m m' : Mem} (h : m.AliveWithin n S)
    (hs : List.Sublist m'.occupied m.occupied) : m'.AliveWithin n S :=
  ⟨Nat.le_trans (hs.filter _).length_le h.count, fun r hr => h.small r (hs.subset hr)⟩

/-- **A new block of at most `S` bytes** takes one more. -/
theorem AliveWithin.push {n S : Nat} {m : Mem} (h : m.AliveWithin n S) (k : BlockMeta) (mk : Nat)
    (hk : k.size ≤ S) :
    ({ m with blocks := m.blocks.push k, mark := mk } : Mem).AliveWithin (n + 1) S := by
  refine ⟨?_, ?_⟩ <;> rw [occupied_push]
  · rw [List.filter_append, List.length_append]
    have := h.count
    have : (List.filter (fun r => decide (r.size ≠ 0)) (if k.live = .alive then [k.range] else [])).length ≤ 1 := by
      split
      · simp only [List.filter_cons, List.filter_nil]; split <;> simp
      · simp
    omega
  · intro r hr
    simp only [List.mem_append] at hr
    rcases hr with hr | hr
    · exact h.small r hr
    · split at hr
      · simp only [List.mem_singleton] at hr; subst hr; exact hk
      · cases hr

/-- A new block of size `0` takes nothing that counts. -/
theorem AliveWithin.push_zero {n S : Nat} {m : Mem} (h : m.AliveWithin n S) (k : BlockMeta)
    (mk : Nat) (hk : k.size = 0) :
    ({ m with blocks := m.blocks.push k, mark := mk } : Mem).AliveWithin n S := by
  refine ⟨?_, ?_⟩ <;> rw [occupied_push]
  · rw [List.filter_append, List.length_append]
    have : (List.filter (fun r => decide (r.size ≠ 0)) (if k.live = .alive then [k.range] else [])).length = 0 := by
      split <;> simp [BlockMeta.range, hk]
    have := h.count
    omega
  · intro r hr
    simp only [List.mem_append] at hr
    rcases hr with hr | hr
    · exact h.small r hr
    · split at hr
      · simp only [List.mem_singleton] at hr; subst hr; simp [BlockMeta.range, hk]
      · cases hr

theorem AliveWithin.alloc {n S size align c : Nat} {kind : Kind} {live : Live} {u l : Bool}
    {sp : AddrSpace} {r : Region} {cp : Bool} {m m' : Mem} {p : Ptr} (h : m.AliveWithin n S)
    (hsz : size ≤ S) (ha : m.alloc size align kind live c u l sp r cp = .ok (p, m')) :
    m'.AliveWithin (n + 1) S := by
  obtain ⟨x, -, -, rfl⟩ := alloc_eq_ok ha
  exact h.push _ _ hsz

/-- **An `alloca` of at most `S` bytes** takes one more. -/
theorem AliveWithin.alloca {n S size align c : Nat} {sd : Bool} {m m' : Mem} {p : Ptr}
    (h : m.AliveWithin n S) (hsz : size ≤ S) (ha : m.alloca size align sd c = .ok (p, m')) :
    m'.AliveWithin (n + 1) S := by
  obtain ⟨fr, frs, x, -, -, -, -, rfl⟩ := alloca_eq_ok ha
  exact (h.push _ m.hwm hsz).of_blocks rfl

/-- A code block (`allocFunc`, size `0`) takes nothing that counts. -/
theorem AliveWithin.allocFunc {n S c : Nat} {u l : Bool} {m m' : Mem} {p : Ptr}
    (h : m.AliveWithin n S) (ha : m.allocFunc c u l = .ok (p, m')) : m'.AliveWithin n S := by
  obtain ⟨x, -, -, rfl⟩ := alloc_eq_ok ha
  exact h.push_zero _ _ rfl

/-- Changing a block's record without moving, resizing or reviving it gives fewer alive blocks. -/
theorem occupied_modifyMeta_sublist (m : Mem) (b : BlockId) {f : BlockMeta → BlockMeta}
    (hf : ∀ k, (f k).range = k.range ∧ ((f k).live = .alive → k.live = .alive)) :
    List.Sublist (m.modifyMeta b f).occupied m.occupied := by
  simp only [occupied, modifyMeta, Array.toList_modify]
  generalize m.blocks.toList = l
  induction l generalizing b with
  | nil => simp
  | cons k t ih =>
    cases b with
    | zero =>
      simp only [List.modify_zero_cons, List.filter_cons, decide_eq_true_eq]
      by_cases hk : (f k).live = .alive
      · simp only [hk, (hf k).2 hk, ↓reduceIte, List.map_cons, (hf k).1]
        exact List.Sublist.refl _
      · simp only [hk, ↓reduceIte]
        split
        · exact List.sublist_cons_self _ _
        · exact List.Sublist.refl _
    | succ b =>
      simp only [List.modify_succ_cons, List.filter_cons, decide_eq_true_eq]
      split
      · exact (ih b).cons_cons _
      · exact ih b

/-- **Freeing blocks** gives fewer alive blocks. -/
theorem occupied_freeAll_sublist (m : Mem) (bs : List BlockId) :
    List.Sublist (m.freeAll bs).occupied m.occupied := by
  induction bs generalizing m with
  | nil => exact List.Sublist.refl _
  | cons b bs ih =>
    rw [freeAll_cons]
    exact (ih _).trans (occupied_modifyMeta_sublist m b fun k => ⟨rfl, fun h => by cases h⟩)

theorem AliveWithin.freeAll {n S : Nat} {m : Mem} (h : m.AliveWithin n S) (bs : List BlockId) :
    (m.freeAll bs).AliveWithin n S :=
  h.of_sublist (occupied_freeAll_sublist m bs)

/-- **Ending blocks** (dead, a stack end) gives fewer alive blocks. -/
theorem occupied_endAll_sublist (m : Mem) (bs : List BlockId) :
    List.Sublist (m.endAll bs).occupied m.occupied := by
  induction bs generalizing m with
  | nil => exact List.Sublist.refl _
  | cons b bs ih =>
    rw [endAll_cons]
    exact (ih _).trans (occupied_modifyMeta_sublist m b fun k => ⟨rfl, fun h => by cases h⟩)

theorem AliveWithin.endAll {n S : Nat} {m : Mem} (h : m.AliveWithin n S) (bs : List BlockId) :
    (m.endAll bs).AliveWithin n S :=
  h.of_sublist (occupied_endAll_sublist m bs)

/-- **The frame pop of a `ret`** ends the frame's blocks (dead, not freed). -/
theorem AliveWithin.popFrame {n S : Nat} {m m' : Mem} (h : m.AliveWithin n S)
    (hp : m.popFrame = .ok m') : m'.AliveWithin n S := by
  unfold Mem.popFrame at hp
  split at hp
  · cases hp
  · rename_i fr frs _
    cases hp
    exact (h.endAll fr.blks).of_blocks rfl

/-- The empty memory: only the null block, of size `0`. -/
theorem aliveWithin_empty : empty.AliveWithin 0 0 :=
  ⟨by decide, by intro r hr; simp [empty, occupied, BlockMeta.null, BlockMeta.range] at hr; simp [hr]⟩

end Mem

end LLVM2Lean.IR
