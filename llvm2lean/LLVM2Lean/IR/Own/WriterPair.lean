import LLVM2Lean.IR.Own.Writers
import LLVM2Lean.IR.Own.Policy
import LLVM2Lean.IR.Own.PolicyCall

/-!
# Writers with two arrays: a noted destination and a source read

A writer that copies from one array into another (B2 `copy`, `void copy(int *restrict dst, const int
*restrict src, int n)`) owns two arrays: the destination, written, whatever it held before (a
fresh `alloca`'s cells hold nothing), and the source, read and given back unchanged. Its
destination is `writeonly`, so its activation notes each write (`Act.noteWrite`): the access policy
changes its state at a store.

- **A noted write keeps the writer's invariant**: the policy passes it to the state after the
  note (`polPass_noted`, `IR/Own/Policy.lean`). The writer's invariant inside its call
  (`WriterInvN`: the blocks' records kept, the reads through the source passing, the writes
  through the destination noted) holds again after a noted write (`InCallG.noteWriteAt`,
  `WriterInvN.polW`) and after an owned store (`WriterInvN.keep`).
- **The destination's slots** (`ownSlots q n zs`): the `n` `i32` slots at `q`, owned in full with
  the block's record whatever they hold (`ownOut`, `IR/Own/Bytes.lean`), the first `|zs|` holding
  the data bytes of `zs`. From a whole-state destination with its write checks (`IntArrU`, not
  empty) and nothing written (`own_ownSlotsG_of_intArrU`); the store of the next element
  (`ltripleL_storeInt32S`, `llvm_lvcgen`'s form); all written, the data bytes (`ownSlots_full`).
- **The two arrays owned together** (`own_sep_blockPt`; two arrays of one block, the second by its
  cells alone: `own_sep_cells`), and **the two-array reading**
  (`triple_of_ltripleL_writer2`): a native contract over the destination's cells and a precise
  source, which it gives back unchanged, read as a whole-state triple whose call writes only the
  destination's range (`Mem.WritesOnly`); the source is part of the frame (`frame_of_precise`,
  `triple_of_ltripleL_writerS`, `IR/Own/Bridge.lean`). A writer's original then reads its stack
  and its result off its own contract (B2 `copy`'s `copy_rel`: `St.WritesOnlyR`, `IntArrW`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

/-! ## A noted write -/

section
variable {w : Who}

/-- **A noted write keeps the state inside the call** (`InCallG`): only the top activation's
record of written bytes changes (`ArgNoteR.noteWriteAt_tail`), the caller's activations are
kept. -/
theorem InCallG.noteWriteAt {f : FnId} {s₀ s : St} (h : InCallG f s₀ s) {i : Nat} {p : Ptr}
    (hn : ArgNoteR i p s) {q : Ptr} (hb : q.blk = p.blk) (n : Nat) :
    InCallG f s₀ (s.noteWriteAt q n) := by
  obtain ⟨hm, ha, ht, hnx⟩ := noteWriteAt_fields s q n
  exact h.of_acts_tail hm ha ht hnx (hn.noteWriteAt_tail hb n)

end

section
variable [Who]

/-- **A two-array writer's invariant inside its call**: inside the call of `g` from `s₀` with the
caller's blocks kept (`InCallG`), the reads through `q` (parameter `j`) passing the activations
(`ArgPassR`), the writes through `d` (parameter `i`) noted by the top activation alone
(`ArgNoteR`: a `writeonly` parameter). -/
structure WriterInvN (g : FnId) (s₀ : St) (i : Nat) (d : Ptr) (j : Nat) (q : Ptr) (s : St) :
    Prop where
  inG : InCallG g s₀ s
  passR : ArgPassR j false q s
  note : ArgNoteR i d s

end

section
variable {w : Who}
variable {g : FnId} {s₀ : St} {i j : Nat} {d q : Ptr} {s : St}

theorem WriterInvN.top (h : WriterInvN g s₀ i d j q s) : TopFrameEmpty s.mem := h.inG.frame

/-- The loads through the rooted `q` pass the policy with the state unchanged. -/
theorem WriterInvN.polR (h : WriterInvN g s₀ i d j q s) (k n : Nat) :
    PolPass (WriterInvN g s₀ i d j q) s (q.add k) n false :=
  polPass_of_passesPtr h n (h.passR.passesPtr rfl rfl)

/-- **The stores through the rooted `d` pass the policy, noted**, to a state where the invariant
holds again. -/
theorem WriterInvN.polW (h : WriterInvN g s₀ i d j q s) (k n : Nat) :
    PolPass (WriterInvN g s₀ i d j q) s (d.add k) n true := by
  obtain ⟨hA, q', hρ, hadm⟩ := h.note.effectNoted (ρ := #[.ptr (.val (d.add k))]) (lvl := 0) rfl
    (Ptr.add_tags d k) rfl
  cases hρ
  have hρ' : (#[.ptr (.val (d.add k))] : Env)[0]? = some (.ptr (.val (d.add k))) := rfl
  refine polPass_noted n hA hadm ⟨h.inG.noteWriteAt h.note (q := d.add k) rfl n, ?_, ?_⟩
  · rw [← noteWriteVia_single]; exact h.passR.noteWriteVia h.note hρ' rfl n
  · rw [← noteWriteVia_single]; exact h.note.noteWriteVia hρ' rfl n

/-- The caller's guards hold inside the call. -/
theorem WriterInvN.kept {m₀ : Mem} (h : WriterInvN g s₀ i d j q s) (hK₀ : GuardsKept m₀ s₀.mem) :
    GuardsKept m₀ s.mem :=
  hK₀.trans (.of_blocks h.inG.blocks)

/-- Room to element `k` of a guarded `i32` array inside the call (`getelementptr`). -/
theorem WriterInvN.room32 {m₀ : Mem} {p : Ptr} {al L : Nat} {acc : Mem.Access}
    (h : WriterInvN g s₀ i d j q s) (hK₀ : GuardsKept m₀ s₀.mem) (hA : IntsOK m₀ 32 p al L acc)
    {k : BitVec 64} (hk : k.toNat < L) : Room s.mem p (k.toNat * 4) :=
  (h.kept hK₀).room (hA.room (Nat.mul_le_mul_right _ (Nat.le_of_lt hk)))

/-- An owned store keeps the invariant: it keeps the global part. -/
theorem WriterInvN.keep (g : FnId) (s₀ : St) (i : Nat) (d : Ptr) (j : Nat) (q : Ptr) :
    ∀ s m, WriterInvN g s₀ i d j q s → glob m = glob (stL.get s) →
      WriterInvN g s₀ i d j q (stL.set m s) :=
  fun _ _ h hg =>
    have hb := congrArg Glob.blocks hg
    ⟨h.inG.of_glob hg, h.passR.congr rfl (kind_of_globBlocks hb _),
      h.note.congr rfl rfl (kind_of_globBlocks hb _)⟩

end

/-! ## The destination's slots -/

section
variable [Who]

/-- **`n` `i32` slots at `q`, the first `|zs|` written**: the cells `[q, q + 4n)` owned in full with
the block's record, alive, whatever they hold (`ownOut`), the first `4|zs|` holding the data bytes
of `zs`, the others whatever they hold (absent included: a fresh `alloca`'s). Where `ownOut` names
the cells, a loop's slots name only the part written so far. -/
def ownSlots (q : Ptr) (n : Nat) (zs : List (BitVec 32)) : LProp :=
  fun r => ∃ f : BlockId × Nat → Option Byte,
    (∀ k < zs.length * 4, f (q.blk, q.off.toNat + k) = (intBytes 32 zs)[k]?) ∧
    ownOut q (n * 4) f r

/-- **Guarded slots**: `ownSlots` with the write guards of the `n` slots off the snapshot `m₀`. -/
def ownSlotsG (m₀ : Mem) (q : Ptr) (n : Nat) (zs : List (BitVec 32)) : LProp :=
  fun r => IntsOK m₀ 32 q 4 n .write ∧ ownSlots q n zs r

end

attribute [lvcgen_unfold] ownSlotsG

section
variable {w : Who}

/-- **Slots all written are the data bytes** of what was written. -/
theorem ownSlots_full {q : Ptr} {n : Nat} {zs : List (BitVec 32)} (hn : zs.length = n)
    {r : MemInst.LRes} (h : ownSlots q n zs r) : ownInts 32 q Perm.full zs r := by
  obtain ⟨f, hf, hb⟩ := h
  show blockPt (cellsIn q.blk q.off.toNat (intBytes 32 zs).length) Perm.full
    (arrCells q (intBytes 32 zs)) q.blk Perm.full .alive r
  rw [length_intBytes, show (Ty.int 32).storeSize = 4 from rfl, hn]
  refine blockPt_congr hb fun l ⟨h1, h2, h3⟩ => ?_
  obtain ⟨b, o⟩ := l
  simp only at h1 h2 h3
  subst h1
  have := hf (o - q.off.toNat) (by omega)
  rw [show q.off.toNat + (o - q.off.toNat) = o by omega] at this
  rw [this]; rfl

/-- **Two full owners of different blocks own their separating conjunction.** -/
theorem own_sep_blockPt {m : Mem} {S₁ S₂ : BlockId × Nat → Prop} [DecidablePred S₁]
    [DecidablePred S₂] {f₁ f₂ : BlockId × Nat → Option Byte} {k₁ k₂ : BlockId} {lv₁ lv₂ : Live}
    (hk : k₁ ≠ k₂) (hS : ∀ l, S₁ l → ¬ S₂ l)
    (h₁ : own (blockPt S₁ Perm.full f₁ k₁ Perm.full lv₁) m)
    (h₂ : own (blockPt S₂ Perm.full f₂ k₂ Perm.full lv₂) m) :
    own (blockPt S₁ Perm.full f₁ k₁ Perm.full lv₁ ∗ blockPt S₂ Perm.full f₂ k₂ Perm.full lv₂) m := by
  classical
  obtain ⟨b₁, c₁, hj₁, hb₁⟩ := h₁
  obtain ⟨b₂, c₂, hj₂, hb₂⟩ := h₂
  have e₁ := blockPt_view hj₁ hb₁
  have e₂ := blockPt_view hj₂ hb₂
  refine own_part (fun l => S₁ l ∨ S₂ l) (fun k => k = k₁ ∨ k = k₂) ⟨b₁, b₂, ⟨fun l => ?_,
    fun k => ?_⟩, hb₁, hb₂⟩
  · rw [e₁, e₂]
    by_cases h1 : S₁ l
    · simp only [h1, hS l h1, ite_true, ite_false, true_or]
      exact EJoin.none_right.2 rfl
    · by_cases h2 : S₂ l
      · simp only [h1, h2, ite_true, ite_false, or_true]
        exact EJoin.none_left.2 rfl
      · simp only [h1, h2, ite_false, or_self]
        exact EJoin.none_left.2 rfl
  · rw [e₁, e₂]
    by_cases h1 : k = k₁
    · subst h1
      simp only [hk, ite_true, ite_false, true_or]
      exact EJoin.none_right.2 rfl
    · by_cases h2 : k = k₂
      · subst h2
        simp only [h1, ite_true, ite_false, or_true]
        exact EJoin.none_left.2 rfl
      · simp only [h1, h2, ite_false, or_self]
        exact EJoin.none_left.2 rfl

/-- **Two full owners of one block, the second by its cells**: from the view owning a block's
cells `S₁` with its record and the same block's cells `S₂` (disjoint) with its record, it owns
the first beside the second's cells alone. -/
theorem own_sep_cells {m : Mem} {S₁ S₂ : BlockId × Nat → Prop} [DecidablePred S₁]
    [DecidablePred S₂] {f₁ f₂ : BlockId × Nat → Option Byte} {k : BlockId} {lv₁ lv₂ : Live}
    (hS : ∀ l, S₁ l → ¬ S₂ l)
    (h₁ : own (blockPt S₁ Perm.full f₁ k Perm.full lv₁) m)
    (h₂ : own (blockPt S₂ Perm.full f₂ k Perm.full lv₂) m) :
    own (blockPt S₁ Perm.full f₁ k Perm.full lv₁ ∗ ownPt S₂ (fun _ => Perm.full) f₂) m := by
  classical
  obtain ⟨b₁, c₁, hj₁, hb₁⟩ := h₁
  obtain ⟨b₂, c₂, hj₂, hb₂⟩ := h₂
  have e₁ := blockPt_view hj₁ hb₁
  have e₂ := blockPt_view hj₂ hb₂
  refine own_part (fun l => S₁ l ∨ S₂ l) (fun k' => k' = k)
    ⟨b₁, ⟨b₂.cells, fun _ => none⟩, ⟨fun l => ?_, fun k' => ?_⟩, hb₁,
      ⟨fun l hl => hb₂.1 l hl, fun l hl => hb₂.2.1 l hl, fun _ => rfl⟩⟩
  · rw [e₁, e₂]
    by_cases h1 : S₁ l
    · simp only [h1, hS l h1, ite_true, ite_false, true_or]
      exact EJoin.none_right.2 rfl
    · by_cases h2 : S₂ l
      · simp only [h1, h2, ite_true, ite_false, or_true]
        exact EJoin.none_left.2 rfl
      · simp only [h1, h2, ite_false, or_self]
        exact EJoin.none_left.2 rfl
  · rw [e₁]
    by_cases h1 : k' = k
    · simp only [h1, ite_true]
      exact EJoin.none_right.2 rfl
    · simp only [h1, ite_false]
      exact EJoin.none_left.2 rfl

/-- **A whole-state destination nothing written, owned**: `n` writable `i32` slots (`IntArrU`, not
empty) give their cells owned in full, whatever they hold, with the block's record (the write
guards are `IntArrU.intsOK`'s). -/
theorem own_cells_of_intArrU {m : Mem} {q : Ptr} {n : Nat} (h : IntArrU m 32 4 4 q n)
    (hne : 0 < n) : own (blockPt (cellsIn q.blk q.off.toNat (n * 4)) Perm.full
      (fun l => m.contents[l]?) q.blk Perm.full .alive) m := by
  obtain ⟨hroom, hc⟩ := h
  obtain ⟨-, k, hk, h1, -⟩ := id hroom
  obtain ⟨k', hck⟩ := hc 0 hne
  obtain ⟨-, hk', -, -, hw, -⟩ := Mem.check_eq_ok_iff.mp hck
  simp only [Ptr.add_blk, hk] at hk'
  cases hk'
  exact own_ownOut hk (hw rfl).1 h1

/-- The write guards of `n` writable `i32` slots (`IntArrU`). -/
theorem IntArrU.intsOK {m : Mem} {q : Ptr} {n : Nat} (h : IntArrU m 32 4 4 q n) :
    IntsOK m 32 q 4 n .write :=
  ⟨h.1, fun i hi => by obtain ⟨k₁, hc₁⟩ := h.2 i hi; exact AccessOK.of_check hc₁⟩

/-- **A whole-state destination nothing written, its slots owned with their write guards**
(`ownSlotsG`, nothing written), from `n` writable `i32` slots (`IntArrU`, not empty). -/
theorem own_ownSlotsG_of_intArrU {m : Mem} {q : Ptr} {n : Nat} (h : IntArrU m 32 4 4 q n)
    (hne : 0 < n) : own (ownSlotsG m q n []) m :=
  own_mono (fun _ hr => ⟨IntArrU.intsOK h, _, fun _ h' => absurd h' (by simp), hr⟩)
    (own_cells_of_intArrU h hne)

/-- **The store of the next `i32` into guarded slots** (full permission, write guards;
`llvm_lvcgen`'s form, keyed on the byte offset `j` of the slot `|zs|`): of any operand value `v`
that is a defined `i32` (`hv`), the slots then hold `zs ++ [i32D v]`; `F` and `Φ` are kept; no
error. -/
theorem ltripleL_storeInt32S {m₀ : Mem} {a : Ptr} {n : Nat} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s))
    (zs : List (BitVec 32)) (j : Nat) (v : Val) (F : LProp) (QE : OwnQE) (D : DivPost Event)
    (hj : zs.length = j / 4) (hj4 : j % 4 = 0) (hn : j / 4 < n)
    (hv : v = .int 32 (.val (i32D v))) :
    LTriple stL (memWrite (·.store (.int 32) (.val (a.add j)) v 4) : M Unit)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 32 a 4 n .write ∧ (ownSlots a n zs ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ IntsOK m₀ 32 a 4 n .write ∧
        (ownSlots a n (zs ++ [i32D v]) ∗ F) r) QE D := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i * 4 := ⟨j / 4, by omega⟩
  have hi4 : i * 4 / 4 = i := by omega
  rw [hi4] at hj hn
  subst hj
  suffices key : ∀ f, (∀ k < zs.length * 4, f (a.blk, a.off.toNat + k) = (intBytes 32 zs)[k]?) →
      LTriple stL (memWrite (·.store (.int 32) (.val (a.add (zs.length * 4))) v 4) : M Unit)
      (fun _ s _ r => (Φ s ∧ IntsOK m₀ 32 a 4 n .write) ∧
        (blockPt (cellsIn a.blk a.off.toNat (n * 4)) Perm.full f a.blk Perm.full .alive ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ IntsOK m₀ 32 a 4 n .write ∧
        (ownSlots a n (zs ++ [i32D v]) ∗ F) r) QE D by
    refine (LTriple.exists (A := BlockId × Nat → Option Byte) fun f =>
      LTriple.pure_pre fun hf => key f hf).pre fun _ _ _ _ ⟨hΦ, hok, hr⟩ => ?_
    obtain ⟨f, hr⟩ := SepTactic.exists_sep.mp hr
    obtain ⟨hf, hr⟩ := SepTactic.pure_sep.mp hr
    exact ⟨f, hf, ⟨hΦ, hok⟩, hr⟩
  intro f hf
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun hok => ?_
  have h4 : (Ty.int 32).storeSize = 4 := rfl
  have hlt := hok.lt
  rw [h4] at hlt
  have ho : (a.add (zs.length * 4)).off.toNat = a.off.toNat + zs.length * 4 :=
    Ptr.add_off_toNat a (by omega)
  rw [memWrite_store_eq]
  refine ((LTriple.memOp (QE := fun _ _ _ _ => False)
    (store_localG_sub (.int 32) (a.add (zs.length * 4)) v 4 (by decide) (by rw [hv]; rfl)
      (cellsIn a.blk a.off.toNat (n * 4)) ?_ Perm.full f)
    (fun _ s _ => Φ s ∧ IntsOK m₀ 32 a 4 n .write) (fun _ _ s _ => Φ s ∧ IntsOK m₀ 32 a 4 n .write)
    (fun _ s _ h => (h.2.kept (hK s h.1)).2 zs.length hn)
    (fun _ _ s _ m' h hg => ⟨hkeep s m' h.1 hg, h.2⟩) (fun _ he => he.elim)).frame F).conseq
    ?_ ?_ ?_
  · rintro l ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [ho] at h2; omega, by
      rw [ho, h4] at h3
      show l.2 < a.off.toNat + n * 4
      omega⟩
  · rintro o s hi res ⟨hg, a', b, hjn, ha, hb⟩
    exact ⟨b, a', hjn.comm, hb, hg, ha⟩
  · rintro _ o s hi res ⟨a', b, hjn, ha, hg, hb⟩
    refine ⟨hg.1, hg.2, b, a', hjn.comm, ⟨_, fun k hk => ?_, hb⟩, ha⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hk
    simp only [Ptr.add_blk, ho]
    have hib : intBytes 32 (zs ++ [i32D v]) = intBytes 32 zs ++ encode (.int 32) v := by
      rw [hv]; simp [intBytes]
    have hlz : (intBytes 32 zs).length = zs.length * 4 := length_intBytes 32 zs
    rw [hib]
    by_cases hc : k < zs.length * 4
    · have hnc : ¬ cellsIn a.blk (a.off.toNat + zs.length * 4) (Ty.int 32).storeSize
          (a.blk, a.off.toNat + k) := fun ⟨_, h2, _⟩ => by simp at h2; omega
      rw [ite_eq_right hnc, hf k hc, List.getElem?_append_left (by omega)]
    · have hc' : cellsIn a.blk (a.off.toNat + zs.length * 4) (Ty.int 32).storeSize
          (a.blk, a.off.toNat + k) := ⟨rfl, by simp; omega, by simp [Ty.storeSize_int]; omega⟩
      rw [ite_eq_left hc', List.getElem?_append_right (by omega), hlz]
      congr 1; omega
  · rintro e s hi res h
    exact (sep_elim_right h fun _ h => h).elim

end

/-! ## The two-array reading -/

section
variable {w : Who}

/-- **A two-array writer's native contract read as a whole-state triple**: its precondition pure
facts `A`, the destination's cells `[d, d + n)` owned in full whatever they hold (`dst`), and a
precise source `S`; its postcondition pure facts `B`, the destination again (`R`, which owns the
block's record alive), and `S` given back. Each start state of `Φ` gives `Mem.Wf`, `A` and the
owned destination and source; at the return, `B` gives the global records kept, and then `Ψ`
follows from the end memory's `Mem.Wf`, `R` owned, and the start memory written only in
`[d, d + n)` (`Mem.WritesOnly`): the source is part of the frame (`frame_of_precise`). -/
theorem triple_of_ltripleL_writer2 {α : Type} {x : M α} {A : SemM.Assn St Event}
    {B : α → SemM.Assn St Event} {d : Ptr} {n : Nat} {S R : LProp} {D : DivPost Event}
    (h : LTriple stL x (fun o s hi r => A o s hi ∧
        ((fun r => ∃ f, blockPt (cellsIn d.blk d.off.toNat n) Perm.full f d.blk Perm.full .alive r)
          ∗ S) r)
      (fun v o s hi r => B v o s hi ∧ (R ∗ S) r) (fun _ _ _ _ => False) D)
    (hS : ∀ r r', S r → S r' → r = r')
    (hR : ∀ r, R r → ∃ π', r.recs d.blk = some (π', .alive))
    {Φ : SemM.Assn St Event} {Ψ : α → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop}
    (hP : ∀ o s hi, Φ o s hi → s.mem.Wf ∧ A o s hi ∧ own
      ((fun r => ∃ f, blockPt (cellsIn d.blk d.off.toNat n) Perm.full f d.blk Perm.full .alive r)
        ∗ S) s.mem)
    (hQ : ∀ o s hi, Φ o s hi → ∀ v o' s' hi', B v o' s' hi' →
      (globOf s'.mem).blocks = (globOf s.mem).blocks ∧
      (s'.mem.Wf → own R s'.mem →
        Mem.WritesOnly [(d.blk, d.off.toNat, n)] s.mem s'.mem → Ψ v o' s' hi')) :
    Triple x Φ Ψ (EΦ, D) :=
  triple_of_ltripleL_writerS h (fun _ ⟨f, hf⟩ => ⟨Perm.full, f, hf⟩) hS hR hP hQ

end

end LLVM2Lean.IR.Own
