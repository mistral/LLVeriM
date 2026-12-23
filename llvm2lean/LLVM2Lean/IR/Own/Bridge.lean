import LLVM2Lean.IR.Own.Ret
import LLVM2Lean.IR.Own.Force
import LLVM2Lean.IR.Own.StoredBytes
import FVM.Core.Memory.Concrete
import LLVM2Lean.IR.Spec.Modifies
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# From a native contract back to the whole-state statement

A native contract is a local triple through `stL` (`LTriple`): from every state whose memory is
well-formed (`Mem.Wf`) and owns its precondition's resource, framed. A whole-state contract
(`⦃P⦄ x ⦃Q; E⦄`) speaks of every state meeting `P`. This module reads the first as the second.

- **The reading** (`triple_of_ltripleL`, `triple_of_ltripleL_pure`): a whole-state precondition
  that gives `Mem.Wf` and the owned resource, a postcondition that the owned resource at the
  return gives.
- **`Mem.Wf` at entry** is a hypothesis of the reading: a local triple says nothing of a memory
  outside the invariant. Every state a run reaches has it: a whole-program run (`runAt`) starts
  from the empty memory (`Mem.Wf.empty`), and every call and every whole program keeps it at its
  returns (`Module.call_wf`, `Module.run_wf`, `runAt_wf`).
- **The caller's state** (`St.Kept`): a call contract's local triple frames the owned memory; the
  facts on the rest of the state are pure facts of its postcondition. The `ret` of a body that kept
  the state inside its call gives them (`ltripleL_popFrame_keptU`, the unrooted form of
  `ltripleL_popFrame_kept`); the `ret` of a body inside a call that writes only `W` gives
  `St.WritesOnlyR W s₀` from `InCallWR f W s₀` (`ltripleL_popFrame_wr`: the exit of a reader that
  exposed a block, `IR/Own/PtrToInt.lean`).
- **A whole-state array's bytes, owned** (`IR/Own/StoredBytes.lean`): an integer array as loads
  see it (`IntArr`) gives its stored bytes, owned and read as its values, for a reader's native
  contract.
- **A writer's bytes outside what it owns** (`triple_of_ltripleL_writerP`, an owned part of any
  shape, cells among `S` in the blocks `K`, as a struct and its buffer in two blocks;
  `triple_of_ltripleL_writerS`, one range, and its cases: one array, `triple_of_ltripleL_writer`
  and `triple_of_ltripleL_writerE`, two arrays, `triple_of_ltripleL_writer2`): read at a start
  state, the frame of a writer's contract is exact, so at the return the call wrote only inside
  the cells it owns and kept every block's record (`Mem.WritesOnly`, `writesOnly_of_frame_part`).
- **The tactic `llvm_from_native`**: an original statement from its native contract, the reading
  (`triple_of_ltripleL_at`, `spec_of_contract_rel_total`, a writer's `triple_of_writer32R` over its
  array by its values, `triple_of_writer32` over data bytes, or `triple_of_writerR` over an array
  of any width by its values) and each
  side fact found: `Mem.Wf` and the pure facts in the precondition, the owned resource (owning
  nothing; an `i8` or `i32` array's stored bytes), the caller's state and arrays at the return
  (`St.Kept`, `St.KeptR`, `IntArr.congr`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable {w : Who}

/-! ## A local triple as a whole-state triple -/

/-- **A native contract read as a whole-state triple**: each start state of `Φ` gives `Mem.Wf` and
the owned precondition, and an end state's `Mem.Wf` and owned postcondition give `Ψ` (the error
assertion `EΦ`). -/
theorem triple_of_ltripleL {α : Type} {x : M α}
    {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : α → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (h : LTriple stL x P Q QE D) {Φ : SemM.Assn St Event} {Ψ : α → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop}
    (hP : ∀ o s hi, Φ o s hi → s.mem.Wf ∧ own (P o s hi) s.mem)
    (hQ : ∀ o s hi, Φ o s hi → ∀ v o' s' hi', s'.mem.Wf → own (Q v o' s' hi') s'.mem →
      Ψ v o' s' hi')
    (hE : ∀ o s hi, Φ o s hi → ∀ e s' hi', s'.mem.Wf → own (QE e s' hi') s'.mem → EΦ e s' hi') :
    Triple x Φ Ψ (EΦ, D) :=
  ⟨fun o s hi hΦ => wp_mono (fun v o' s' hi' ⟨hw, ho⟩ => hQ o s hi hΦ v o' s' hi' hw ho)
    (fun e s' hi' ⟨hw, ho⟩ => hE o s hi hΦ e s' hi' hw ho)
    (h.toTriple.le_wp o s hi (hP o s hi hΦ))⟩

/-- **A native contract of the usual shape** (pure facts `A` and an owned resource `R` before, pure
facts `B` and an owned resource after, no outcome) as a whole-state triple: the caller gives
`Mem.Wf`, `A` and the owned `R`; the pure facts `B` at the return give `Ψ`. -/
theorem triple_of_ltripleL_pure {α : Type} {x : M α} {A : SemM.Assn St Event}
    {R : MProp BlockId (BlockId × Nat) (Option Byte) Live} {B : α → SemM.Assn St Event}
    {S : α → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event} {D : DivPost Event}
    (h : LTriple stL x (fun o s hi r => A o s hi ∧ R r)
      (fun v o s hi r => B v o s hi ∧ S v o s hi r) (fun _ _ _ _ => False) D)
    {Φ : SemM.Assn St Event} {Ψ : α → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop}
    (hP : ∀ o s hi, Φ o s hi → s.mem.Wf ∧ A o s hi ∧ own R s.mem)
    (hQ : ∀ o s hi, Φ o s hi → ∀ v o' s' hi', B v o' s' hi' → Ψ v o' s' hi') :
    Triple x Φ Ψ (EΦ, D) :=
  triple_of_ltripleL h
    (fun o s hi hΦ => by
      obtain ⟨hw, hA, hR⟩ := hP o s hi hΦ
      exact ⟨hw, own_mono (fun _ hr => ⟨hA, hr⟩) hR⟩)
    (fun o s hi hΦ v o' s' hi' _ ho => hQ o s hi hΦ v o' s' hi' (own_elim ho fun _ h => h.1))
    (fun _ _ _ _ _ _ _ _ ho => own_elim ho fun _ h => h.elim)

/-! ## The caller's state at the `ret` -/

/-- The frame pop of a call whose body kept the state inside it, unrooted, gives the caller its
state back (`InCall.exit`). -/
theorem triple_popFrame_keptU (s₀ : St) (D : DivPost Event) :
    Triple (IR.popFrame : M Unit) (fun _ s _ => InCall s₀ s ∧ TopFrameEmpty s.mem)
      (fun _ _ s _ => St.Kept s₀ s) (fun _ _ _ => True, D) := by
  refine ⟨fun o s h ⟨hs, ht⟩ => ?_⟩
  obtain ⟨m', hm⟩ := popFrame_ok_of_empty ht
  apply (Spec.popFrame (fun _ _ s _ => St.Kept s₀ s) (fun _ _ _ => True, D)).le_wp
  show wp (liftExcept s.mem.popFrame >>= setMem) _ _ o s h
  rw [hm, M.wp_of_run (s' := s.setMem m') (a := ()) rfl]
  exact hs.exit ht hm

/-- **The `ret`'s frame pop of an unrooted call, as a local triple carrying `St.Kept`**: from a
state where a fact `Φ` gives the state inside the call from `s₀` (`InCall`) and an innermost frame
owning no block, the owned frame `F` passes the pop and the caller's state comes back
(`St.Kept s₀`); never fails. -/
theorem ltripleL_popFrame_keptU (s₀ : St) (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → InCall s₀ s ∧ TopFrameEmpty s.mem) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (IR.popFrame : M Unit) (fun _ s _ r => Φ s ∧ F r)
      (fun _ _ s _ r => St.Kept s₀ s ∧ F r) QE D :=
  ((lspec_popFrame F QE D).andTriple (D' := D) (triple_popFrame_keptU s₀ D)).conseq
    (fun _ s _ _ ⟨hΦ', hF⟩ => ⟨⟨(hΦ s hΦ').2, hF⟩, hΦ s hΦ'⟩)
    (fun _ _ _ _ _ ⟨hF, hk⟩ => ⟨hk, hF⟩) (fun _ _ _ _ h => h)

/-- The frame pop of a call inside a writing call of `W`, its frame owning no block, gives the
caller `St.WritesOnlyR W` (`InCallWR.exit`): the exit of a reader that exposed a caller block
(`IR/Own/PtrToInt.lean`), or of any call that writes only `W`. -/
theorem triple_popFrame_wr {f : FnId} {W : WSet} (s₀ : St) (D : DivPost Event) :
    Triple (IR.popFrame : M Unit) (fun _ s _ => InCallWR f W s₀ s ∧ TopFrameEmpty s.mem)
      (fun _ _ s _ => St.WritesOnlyR W s₀ s) (fun _ _ _ => True, D) := by
  refine ⟨fun o s h ⟨hs, ht⟩ => ?_⟩
  obtain ⟨m', hm⟩ := popFrame_ok_of_empty ht
  apply (Spec.popFrame (fun _ _ s _ => St.WritesOnlyR W s₀ s) (fun _ _ _ => True, D)).le_wp
  show wp (liftExcept s.mem.popFrame >>= setMem) _ _ o s h
  rw [hm, M.wp_of_run (s' := s.setMem m') (a := ()) rfl]
  exact hs.exit ht hm

/-- **The `ret`'s frame pop inside a call that writes only `W`, as a local triple**: from a fact
`Φ` that gives `InCallWR f W s₀` and an empty top frame, the owned frame passes and the caller gets
`St.WritesOnlyR W s₀`; never fails. -/
theorem ltripleL_popFrame_wr {f : FnId} {W : WSet} (s₀ : St) (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → InCallWR f W s₀ s ∧ TopFrameEmpty s.mem) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (IR.popFrame : M Unit) (fun _ s _ r => Φ s ∧ F r)
      (fun _ _ s _ r => St.WritesOnlyR W s₀ s ∧ F r) QE D :=
  ((lspec_popFrame F QE D).andTriple (D' := D) (triple_popFrame_wr (f := f) s₀ D)).conseq
    (fun _ s _ _ ⟨hΦ', hF⟩ => ⟨⟨(hΦ s hΦ').2, hF⟩, hΦ s hΦ'⟩)
    (fun _ _ _ _ _ ⟨hF, hk⟩ => ⟨hk, hF⟩) (fun _ _ _ _ h => h)

/-! ## A contract with a parameter, read at each start state -/

/-- **A family of native contracts read as a whole-state triple**: at each start state of `Φ`, a
parameter `b` (the caller's state, the stored bytes of an array) for which the contract `h b`
applies there (`Mem.Wf`, its pure facts `A b`, its owned resource `R b`) and whose pure facts at
the return give `Ψ`. With one parameter for all states, `triple_of_ltripleL_pure`. -/
theorem triple_of_ltripleL_at {β α : Type} {x : M α} {A : β → SemM.Assn St Event}
    {R : β → MProp BlockId (BlockId × Nat) (Option Byte) Live} {B : β → α → SemM.Assn St Event}
    {S : β → α → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event} {D : DivPost Event}
    (h : ∀ b, LTriple stL x (fun o s hi r => A b o s hi ∧ R b r)
      (fun v o s hi r => B b v o s hi ∧ S b v o s hi r) (fun _ _ _ _ => False) D)
    {Φ : SemM.Assn St Event} {Ψ : α → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop}
    (hP : ∀ o s hi, Φ o s hi → ∃ b, (s.mem.Wf ∧ A b o s hi ∧ own (R b) s.mem) ∧
      ∀ v o' s' hi', B b v o' s' hi' → Ψ v o' s' hi') :
    Triple x Φ Ψ (EΦ, D) :=
  ⟨fun o s hi hΦ => by
    obtain ⟨b, hpre, hpost⟩ := hP o s hi hΦ
    exact (triple_of_ltripleL_pure (h b) (Φ := fun o' s' hi' => o' = o ∧ s' = s ∧ hi' = hi)
      (EΦ := EΦ) (fun _ _ _ ⟨ho, hs, hh⟩ => by subst ho hs hh; exact hpre)
      (fun _ _ _ _ v o' s' hi' hB => hpost v o' s' hi' hB)).le_wp o s hi ⟨rfl, rfl, rfl⟩⟩

/-! ## A writer's contract: the bytes outside its array

A native writer's contract owns its array and frames everything else. Read at a start state, the
frame is exact: the context `c` of the owned array in the start's view (`InView c b s.mem`) is
framed through the contract (`LTriple.frame`), and at the return it is still a part of the view,
each cell and record with its start value (`cell_of_frame`, `info_of_frame`). Outside the array the
context is the whole view (`frame_cell_of_blockPt`, `frame_info_of_blockPt`: an owned part of a
block owns its cells and its record), so the call wrote only the array's range
(`writesOnly_of_frame_cells`, `Mem.WritesOnly`): the cells of the start's blocks outside it keep
their bytes (out of a block's bounds both memories hold none, `Mem.Wf`), and the blocks' records are
kept (their global part by the caller's relation, their lifecycle by the frame, the array's alive at
both ends). A precise part the contract gives back as it was (a source array) is part of the frame
(`frame_of_precise`). One reading covers every writer (`triple_of_ltripleL_writerS`); one array,
its end bytes named or not (`triple_of_ltripleL_writer`, `triple_of_ltripleL_writerE`), and two
arrays, a source given back (`triple_of_ltripleL_writer2`, `IR/Own/WriterPair.lean`), are its
cases. -/

/-- A cell the frame holds has its value in the end state. -/
theorem cell_of_frame {c : Memory.Res BlockId (BlockId × Nat) (Option Byte) Live} {R : LProp}
    {m' : Mem}
    (h : own (R ∗ fun r => r = c) m') {l : BlockId × Nat} {p : Perm} {x : Option Byte}
    (hc : c.cells l = some (p, x)) : cellOf m' l = some x := by
  obtain ⟨b', d, hj, b1, b2, hJ, -, rfl⟩ := h
  obtain ⟨e, he⟩ := ViewPart.of_join hJ.comm ⟨d, hj⟩
  exact Res.cell_of_join (μ := Mem) he hc

/-- A record the frame holds has its value in the end state. -/
theorem info_of_frame {c : Memory.Res BlockId (BlockId × Nat) (Option Byte) Live} {R : LProp}
    {m' : Mem}
    (h : own (R ∗ fun r => r = c) m') {k : BlockId} {p : Perm} {x : Live}
    (hc : c.recs k = some (p, x)) : infoOf m' k = some x := by
  obtain ⟨b', d, hj, b1, b2, hJ, -, rfl⟩ := h
  obtain ⟨e, he⟩ := ViewPart.of_join hJ.comm ⟨d, hj⟩
  exact Res.info_of_join (μ := Mem) he hc

/-- The part the frame's other side owns is owned in the end state. -/
theorem own_left_of_frame {c : Memory.Res BlockId (BlockId × Nat) (Option Byte) Live} {R : LProp}
    {m' : Mem} (h : own (R ∗ fun r => r = c) m') : own R m' := by
  obtain ⟨b', d, hj, b1, b2, hJ, hR, -⟩ := h
  obtain ⟨e, he⟩ := ViewPart.of_join hJ ⟨d, hj⟩
  exact ⟨b1, e, he, hR⟩

/-- **The memory outside an owned part of a block is the frame's**: in `InView c b m` with `b`
owning the cells `S` of block `k` and its record (`blockPt`; an owned array's `ownArr` is one), the
context holds every cell of `m` outside `S` and every record but `k`'s, with their values. -/
theorem frame_cell_of_blockPt {m : Mem}
    {b c : Memory.Res BlockId (BlockId × Nat) (Option Byte) Live} {S : BlockId × Nat → Prop}
    {π π' : Perm} {f : BlockId × Nat → Option Byte} {k : BlockId} {lv : Live} (hj : InView c b m)
    (hb : blockPt S π f k π' lv b) {l : BlockId × Nat} (hl : ¬ S l) :
    c.cells l = (cellOf m l).map (Perm.full, ·) := by
  have h := hj.1 l
  rw [hb.2.1 l hl] at h
  exact (EJoin.none_right.mp h).symm

theorem frame_info_of_blockPt {m : Mem}
    {b c : Memory.Res BlockId (BlockId × Nat) (Option Byte) Live} {S : BlockId × Nat → Prop}
    {π π' : Perm} {f : BlockId × Nat → Option Byte} {k : BlockId} {lv : Live} (hj : InView c b m)
    (hb : blockPt S π f k π' lv b) {k' : BlockId} (hk : k' ≠ k) :
    c.recs k' = (infoOf m k').map (Perm.full, ·) := by
  have h := hj.2 k'
  rw [hb.2.2.2 k' hk] at h
  exact (EJoin.none_right.mp h).symm

/-- Two records with the same global part (`normLive`) and the same lifecycle are equal. -/
theorem eq_of_normLive {k k' : BlockMeta} (h : normLive k' = normLive k) (hl : k'.live = k.live) :
    k' = k := by
  cases k; cases k'
  simp only [normLive, BlockMeta.mk.injEq] at h hl ⊢
  try exact ⟨h.1, hl, h.2.2.1, h.2.2.2⟩

/-- **A writer wrote only its cells, an owned part of any shape**: from a start memory `m` whose
view is the owned part `b` (cells only among `S`, records only of the blocks `K`, each of them
alive) and its context `c`, to an end memory `m'` that owns a part holding the records of `K`
alive, framed by `c`, with the same global records, both well-formed, the cells of `m`'s blocks
change only in `W` (which covers `S`) and the blocks' records are kept. -/
theorem writesOnly_of_frame_part {m m' : Mem}
    {b c : Memory.Res BlockId (BlockId × Nat) (Option Byte) Live}
    {S : BlockId × Nat → Prop} {K : BlockId → Prop} {W : WSet} {R : LProp}
    (hwf : m.Wf) (hwf' : m'.Wf) (hj : InView c b m)
    (hbS : ∀ l, ¬ S l → b.cells l = none) (hbK : ∀ k, ¬ K k → b.recs k = none)
    (hbA : ∀ k, K k → ∃ π, b.recs k = some (π, .alive))
    (hSW : ∀ k o, S (k, o) → W.covers k o = true)
    (h' : own (R ∗ fun r => r = c) m') (hR : ∀ r, R r → ∀ k, K k → ∃ π', r.recs k = some (π', .alive))
    (hblk : (globOf m').blocks = (globOf m).blocks) :
    Mem.WritesOnly W m m' := by
  have hmeta : ∀ k kb, m.meta? k = some kb →
      ∃ k', m'.meta? k = some k' ∧ normLive k' = normLive kb := by
    intro k kb hk
    have hg : (globOf m').blocks[k]? = some (normLive kb) := by
      rw [hblk]; simp only [globOf, Array.getElem?_map]
      rw [show m.blocks[k]? = some kb from hk]; rfl
    simp only [globOf, Array.getElem?_map] at hg
    obtain ⟨k', hk', hn⟩ := Option.map_eq_some_iff.mp hg
    exact ⟨k', hk', hn⟩
  -- outside the owned part, the context is the view
  have hcell : ∀ l, ¬ S l → c.cells l = (cellOf m l).map (Perm.full, ·) := fun l hl => by
    have h := hj.1 l
    rw [hbS l hl] at h
    exact (EJoin.none_right.mp h).symm
  have hinfo : ∀ k, ¬ K k → c.recs k = (infoOf m k).map (Perm.full, ·) := fun k hk => by
    have h := hj.2 k
    rw [hbK k hk] at h
    exact (EJoin.none_right.mp h).symm
  refine ⟨fun k kb hk => ?_, fun k o hk hcov => ?_⟩
  · obtain ⟨k', hk', hn⟩ := hmeta k kb hk
    refine ⟨k', hk', Or.inl (eq_of_normLive hn ?_)⟩
    by_cases hkq : K k
    · -- the block is alive at both ends
      obtain ⟨π, hb⟩ := hbA k hkq
      have hq : infoOf m k = some .alive := Res.info_of_join (μ := Mem) hj hb
      have hq' : infoOf m' k = some .alive := by
        obtain ⟨r, d, hjr, hr⟩ := own_left_of_frame h'
        obtain ⟨π', hrec⟩ := hR r hr k hkq
        exact Res.info_of_join (μ := Mem) hjr hrec
      simp only [infoOf, hk, hk', Option.map_some, Option.some.injEq] at hq hq'
      rw [hq, hq']
    · have hc := hinfo k hkq
      simp only [infoOf, hk, Option.map_some] at hc
      have := info_of_frame h' hc
      simp only [infoOf, hk', Option.map_some, Option.some.injEq] at this
      exact this
  · obtain ⟨kb, hkb⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨k', hk', hn⟩ := hmeta k kb hkb
    have hsz : k'.size = kb.size := by
      have := congrArg (fun x => x.fixed.size) hn
      simpa [normLive] using this
    have hl : ¬ S (k, o) := fun h => by rw [hSW k o h] at hcov; cases hcov
    by_cases ho : o < kb.size
    · have hc := hcell _ hl
      simp only [cellOf, hkb, ho, ite_true, Option.map_some] at hc
      have := cell_of_frame h' hc
      simp only [cellOf, hk', hsz, ho, ite_true, Option.some.injEq] at this
      simp only [Mem.byteAt, Std.ExtTreeMap.getD_eq_getD_getElem?, this]
    · have hn0 : m.contents[(k, o)]? = none := by
        cases hc : m.contents[(k, o)]? with
        | none => rfl
        | some y =>
          obtain ⟨k₁, hk₁, ho₁⟩ := hwf.contents k o
            (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [hc]))
          rw [hkb] at hk₁; cases hk₁; exact absurd ho₁ ho
      have hn0' : m'.contents[(k, o)]? = none := by
        cases hc : m'.contents[(k, o)]? with
        | none => rfl
        | some y =>
          obtain ⟨k₁, hk₁, ho₁⟩ := hwf'.contents k o
            (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [hc]))
          rw [hk'] at hk₁; cases hk₁; exact absurd (hsz ▸ ho₁) ho
      simp only [Mem.byteAt, Std.ExtTreeMap.getD_eq_getD_getElem?, hn0, hn0']

/-- **A writer wrote only its cells**: from a start memory `m` whose view is the owned part `b`
(the cells `[q, q + n)` of `q`'s block, whatever they hold, with the block's record, alive) and its
context `c`, to an end memory `m'` that owns a part holding the block's record alive, framed by `c`,
with the same global records, both well-formed, the cells of `m`'s blocks change only in
`[q, q + n)` and the blocks' records are kept (`writesOnly_of_frame_part` at one block). -/
theorem writesOnly_of_frame_cells {m m' : Mem}
    {b c : Memory.Res BlockId (BlockId × Nat) (Option Byte) Live}
    {q : Ptr} {π : Perm} {n : Nat} {f : BlockId × Nat → Option Byte} {R : LProp}
    (hwf : m.Wf) (hwf' : m'.Wf) (hj : InView c b m)
    (hb : blockPt (cellsIn q.blk q.off.toNat n) π f q.blk π .alive b)
    (h' : own (R ∗ fun r => r = c) m') (hR : ∀ r, R r → ∃ π', r.recs q.blk = some (π', .alive))
    (hblk : (globOf m').blocks = (globOf m).blocks) :
    Mem.WritesOnly [(q.blk, q.off.toNat, n)] m m' :=
  writesOnly_of_frame_part (K := (· = q.blk)) hwf hwf' hj hb.2.1 hb.2.2.2
    (fun k hk => ⟨π, hk ▸ hb.2.2.1⟩)
    (fun k o ⟨h1, h2, h3⟩ => by simp only at h1 h2 h3; simp [WSet.covers, h1, h2, h3])
    h' (fun r hr k hk => hk ▸ hR r hr) hblk

/-- **A precise resource given back as it was is part of the frame**: from a start view `c • (b₁ •
b₂)` with `S b₂`, `S` precise, and an end memory owning `(R ∗ S) ∗ (= c)`, the end memory owns
`R ∗ (= c')` where `c' = b₂ • c` is the context of `b₁` at the start. -/
theorem frame_of_precise {m m' : Mem} {b b₁ b₂ c : MemInst.LRes} {S R : LProp}
    (hS : ∀ r r', S r → S r' → r = r') (hj : InView c b m) (hb : Res.Join b₁ b₂ b) (h₂ : S b₂)
    (h' : own ((R ∗ S) ∗ fun r => r = c) m') :
    ∃ c', InView c' b₁ m ∧ own (R ∗ fun r => r = c') m' := by
  obtain ⟨c', hc', hjc⟩ := Res.Join.assoc hb hj.comm
  refine ⟨c', hjc.comm, ?_⟩
  obtain ⟨x, d, hjx, y, z, hyz, ⟨y1, y2, hy, hR1, hS2⟩, rfl⟩ := h'
  have e : y2 = b₂ := hS _ _ hS2 h₂
  subst e
  obtain ⟨u, hu, hyu⟩ := Res.Join.assoc hy hyz
  have e' : u = c' := Res.Join.unique hu hc'
  subst e'
  exact ⟨x, d, hjx, y1, u, hyu, hR1, rfl⟩

/-- **A writer's native contract read as a whole-state triple, the one frame argument**: its
precondition pure facts `A`, an owned part `P` whose cells lie among `S` and whose records are those
of the blocks `K`, alive (`hP'`: the cells of one block's range, or of several blocks), and a precise
`T`; its postcondition pure facts `B`, an owned `R` that holds the records of `K` alive (`hR`), and
`T` given back. Each start state of `Φ` gives `Mem.Wf`, `A` and `P ∗ T` owned; at the return, `B`
gives the global records kept, and then `Ψ` follows from the end memory's `Mem.Wf`, `R` owned, and
the start memory written only in `W`, which covers `S` (`Mem.WritesOnly`): the frame of the
contract at the start's view is exact (`writesOnly_of_frame_part`), `T` part of it
(`frame_of_precise`). One range is `triple_of_ltripleL_writerS`; a struct and its buffer in two
blocks, `LLVM2Lean/Tests/CaseStudies/Ported/F3/RingBuffer.lean`. -/
theorem triple_of_ltripleL_writerP {α : Type} {x : M α} {A : SemM.Assn St Event}
    {B : α → SemM.Assn St Event} {S : BlockId × Nat → Prop} {K : BlockId → Prop} {W : WSet}
    {P T R : LProp} {D : DivPost Event}
    (h : LTriple stL x (fun o s hi r => A o s hi ∧ (P ∗ T) r)
      (fun v o s hi r => B v o s hi ∧ (R ∗ T) r) (fun _ _ _ _ => False) D)
    (hP' : ∀ r, P r → (∀ l, ¬ S l → r.cells l = none) ∧ (∀ k, ¬ K k → r.recs k = none) ∧
      ∀ k, K k → ∃ π, r.recs k = some (π, .alive))
    (hSW : ∀ k o, S (k, o) → W.covers k o = true)
    (hT : ∀ r r', T r → T r' → r = r')
    (hR : ∀ r, R r → ∀ k, K k → ∃ π', r.recs k = some (π', .alive))
    {Φ : SemM.Assn St Event} {Ψ : α → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop}
    (hP : ∀ o s hi, Φ o s hi → s.mem.Wf ∧ A o s hi ∧ own (P ∗ T) s.mem)
    (hQ : ∀ o s hi, Φ o s hi → ∀ v o' s' hi', B v o' s' hi' →
      (globOf s'.mem).blocks = (globOf s.mem).blocks ∧
      (s'.mem.Wf → own R s'.mem → Mem.WritesOnly W s.mem s'.mem → Ψ v o' s' hi')) :
    Triple x Φ Ψ (EΦ, D) := by
  refine ⟨fun o s hi hΦ => ?_⟩
  obtain ⟨hw, hA, b, c, hj, b₁, b₂, hb, hp₁, hb₂⟩ := hP o s hi hΦ
  obtain ⟨hbS, hbK, hbA⟩ := hP' b₁ hp₁
  refine (triple_of_ltripleL (h.frame fun r => r = c)
    (Φ := fun o' s' hi' => o' = o ∧ s' = s ∧ hi' = hi) (EΦ := EΦ)
    (fun o₁ s₁ hi₁ hx => ?_) (fun o₁ s₁ hi₁ hx v o' s' hi' hw' ho' => ?_)
    (fun _ _ _ _ _ _ _ _ ho' => ?_)).le_wp o s hi ⟨rfl, rfl, rfl⟩
  · obtain ⟨ho, hs, hh⟩ := hx
    subst o₁ s₁ hi₁
    refine ⟨hw, FVM.Memory.view s.mem, Res.emp, Res.Join.emp_left_iff.mpr rfl, ?_⟩
    rw [MProp.sep_comm]
    exact ⟨b, c, hj.comm, ⟨hA, b₁, b₂, hb, hp₁, hb₂⟩, rfl⟩
  · obtain ⟨ho, hs, hh⟩ := hx
    subst o₁ s₁ hi₁
    rw [MProp.sep_comm] at ho'
    have hB : B v o' s' hi' := own_elim ho' fun _ hr => sep_elim_left hr fun _ h => h.1
    obtain ⟨hblk, hΨ⟩ := hQ o s hi hΦ v o' s' hi' hB
    have ho'' : own ((R ∗ T) ∗ fun r => r = c) s'.mem := own_mono (fun _ hr => by
      obtain ⟨a1, a2, hJ, ⟨_, h1⟩, h2⟩ := hr
      exact ⟨a1, a2, hJ, h1, h2⟩) ho'
    obtain ⟨c', hjc, hown⟩ := frame_of_precise hT hj hb hb₂ ho''
    exact hΨ hw' (own_left_of_frame hown)
      (writesOnly_of_frame_part hw hw' hjc hbS hbK hbA hSW hown hR hblk)
  · obtain ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩ := ho'

/-- **A writer's native contract read as a whole-state triple, one range**: its precondition pure
facts `A`, an owned part `P` that owns the cells `[d, d + n)` of `d`'s block whatever they hold
with its record alive (`hP'`), and a precise `S`; its postcondition pure facts `B`, an owned `R`
that holds the block's record alive (`hR`), and `S` given back (`triple_of_ltripleL_writerP` at one
block). One array is the case `S := emp` (`triple_of_ltripleL_writerE`, `triple_of_ltripleL_writer`),
two arrays the case of a source given back (`triple_of_ltripleL_writer2`,
`IR/Own/WriterPair.lean`). -/
theorem triple_of_ltripleL_writerS {α : Type} {x : M α} {A : SemM.Assn St Event}
    {B : α → SemM.Assn St Event} {d : Ptr} {n : Nat} {P S R : LProp} {D : DivPost Event}
    (h : LTriple stL x (fun o s hi r => A o s hi ∧ (P ∗ S) r)
      (fun v o s hi r => B v o s hi ∧ (R ∗ S) r) (fun _ _ _ _ => False) D)
    (hP' : ∀ r, P r → ∃ π f, blockPt (cellsIn d.blk d.off.toNat n) π f d.blk π .alive r)
    (hS : ∀ r r', S r → S r' → r = r')
    (hR : ∀ r, R r → ∃ π', r.recs d.blk = some (π', .alive))
    {Φ : SemM.Assn St Event} {Ψ : α → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop}
    (hP : ∀ o s hi, Φ o s hi → s.mem.Wf ∧ A o s hi ∧ own (P ∗ S) s.mem)
    (hQ : ∀ o s hi, Φ o s hi → ∀ v o' s' hi', B v o' s' hi' →
      (globOf s'.mem).blocks = (globOf s.mem).blocks ∧
      (s'.mem.Wf → own R s'.mem →
        Mem.WritesOnly [(d.blk, d.off.toNat, n)] s.mem s'.mem → Ψ v o' s' hi')) :
    Triple x Φ Ψ (EΦ, D) :=
  triple_of_ltripleL_writerP (S := cellsIn d.blk d.off.toNat n) (K := (· = d.blk)) h
    (fun r hr => let ⟨π, _, hb⟩ := hP' r hr; ⟨hb.2.1, hb.2.2.2, fun k hk => ⟨π, hk ▸ hb.2.2.1⟩⟩)
    (fun k o ⟨h1, h2, h3⟩ => by simp only at h1 h2 h3; simp [WSet.covers, h1, h2, h3])
    hS (fun r hr k hk => hk ▸ hR r hr) hP hQ

/-- **A writer's native contract read as a whole-state triple, its end bytes unnamed**: its
precondition pure facts `A` and the array at `q` owned in full, holding `bs`; its postcondition
pure facts `B` and an end resource `R` that owns the array in full with some bytes, everything
else framed (`triple_of_ltripleL_writerS` with nothing given back). Each start state of `Φ` gives
`Mem.Wf`, `A` and the owned array; at the return, `B` gives the global records kept, and then `Ψ`
follows from the end memory's `Mem.Wf`, `R` owned, and the start memory written only in the
array's range (`Mem.WritesOnly`). -/
theorem triple_of_ltripleL_writerE {α : Type} {x : M α} {A : SemM.Assn St Event}
    {B : α → SemM.Assn St Event} {q : Ptr} {bs : List Byte} {R : LProp} {D : DivPost Event}
    (h : LTriple stL x (fun o s hi r => A o s hi ∧ ownArr q Perm.full bs r)
      (fun v o s hi r => B v o s hi ∧ R r) (fun _ _ _ _ => False) D)
    (hR : ∀ r, R r → ∃ bs', ownArr q Perm.full bs' r)
    {Φ : SemM.Assn St Event} {Ψ : α → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop}
    (hP : ∀ o s hi, Φ o s hi → s.mem.Wf ∧ A o s hi ∧ own (ownArr q Perm.full bs) s.mem)
    (hQ : ∀ o s hi, Φ o s hi → ∀ v o' s' hi', B v o' s' hi' →
      (globOf s'.mem).blocks = (globOf s.mem).blocks ∧
      (s'.mem.Wf → own R s'.mem →
        Mem.WritesOnly [(q.blk, q.off.toNat, bs.length)] s.mem s'.mem → Ψ v o' s' hi')) :
    Triple x Φ Ψ (EΦ, D) :=
  triple_of_ltripleL_writerS (P := ownArr q Perm.full bs) (S := MProp.emp)
    (h.conseq (fun _ _ _ _ ⟨hA, hr⟩ => ⟨hA, by rwa [MProp.sep_emp] at hr⟩)
      (fun _ _ _ _ _ ⟨hB, hr⟩ => ⟨hB, by rwa [MProp.sep_emp]⟩) (fun _ _ _ _ h => h))
    (fun _ h => ⟨Perm.full, _, h⟩) (fun _ _ h h' => h.trans h'.symm)
    (fun r h => let ⟨_, hb⟩ := hR r h; ⟨Perm.full, hb.2.2.1⟩)
    (fun o s hi hΦ => by rw [MProp.sep_emp]; exact hP o s hi hΦ) hQ

/-- **A writer's native contract read as a whole-state triple**: its precondition pure facts `A`
and the array at `q` owned in full, holding `bs`; its postcondition pure facts `B` and the array
holding `bs'`, everything else framed. Each start state of `Φ` gives `Mem.Wf`, `A` and the owned
array; at the return, `B` gives the global records kept (`KeptG`'s), and then `Ψ` follows from
the end memory's `Mem.Wf`, the array's new bytes owned, and the start memory written only in the
array's range (`Mem.WritesOnly`; `triple_of_ltripleL_writerE` at `ownArr q Perm.full bs'`). -/
theorem triple_of_ltripleL_writer {α : Type} {x : M α} {A : SemM.Assn St Event}
    {B : α → SemM.Assn St Event} {q : Ptr} {bs bs' : List Byte} {D : DivPost Event}
    (h : LTriple stL x (fun o s hi r => A o s hi ∧ ownArr q Perm.full bs r)
      (fun v o s hi r => B v o s hi ∧ ownArr q Perm.full bs' r) (fun _ _ _ _ => False) D)
    {Φ : SemM.Assn St Event} {Ψ : α → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop}
    (hP : ∀ o s hi, Φ o s hi → s.mem.Wf ∧ A o s hi ∧ own (ownArr q Perm.full bs) s.mem)
    (hQ : ∀ o s hi, Φ o s hi → ∀ v o' s' hi', B v o' s' hi' →
      (globOf s'.mem).blocks = (globOf s.mem).blocks ∧
      (s'.mem.Wf → own (ownArr q Perm.full bs') s'.mem →
        Mem.WritesOnly [(q.blk, q.off.toNat, bs.length)] s.mem s'.mem → Ψ v o' s' hi')) :
    Triple x Φ Ψ (EΦ, D) :=
  triple_of_ltripleL_writerE h (fun _ h => ⟨bs', h⟩) hP hQ

end

/-! ## The reading as a tactic

`llvm_from_native h` proves a whole-state triple from the native contract `h`:
- `⦃Φ⦄ x ⦃Ψ; E⦄`, with `Mem.Wf` among `Φ`'s conjuncts, from `h` or from a family `h : ∀ b, …`
  (`triple_of_ltripleL_at`: the parameter is found at each start state, as the caller's state
  `s₀` of a contract carrying `St.Kept s₀`);
- the relational form of a call contract, `Triple x (P ⊓ fun o s _ => ∀ s' h', Rel s s' → Q R o
  s' h') Q (EU, DivPost.total)`, from a family over the caller's state `h : ∀ s₀, …`
  (`spec_of_contract_rel_total`);
- a writer's original (`St.WritesOnlyR` over its array and `IntArrW` of the result) from its
  contract over a guarded `i32` array, by its values (`triple_of_writer32R`, `IR/Own/Writers.lean`)
  or over data bytes (`triple_of_writer32`, `IR/Own/StoredInts.lean`), then over a guarded array of
  any width by its values (`triple_of_writerR`, `IR/Own/Writers.lean`: a 64-bit or `double`
  writer), each tried when its module is imported.

The relational form is taken when the goal and `h` have its shape, then the writer's form, the plain
form otherwise. The
precondition's conjunctions are taken apart and its equations between variables substituted;
each side fact left (`Mem.Wf`, `A`'s conjuncts, the owned resource, `Ψ`'s conjuncts from `B`'s)
is closed by `llvm_native_leaf`. `using t, …` adds facts to the context first. A side fact no
closer proves is left as a goal, in either form. -/

/-- One side fact of `llvm_from_native`: a hypothesis, a reflexive equation, `True`, owning
nothing, or an extension. A module adds its closers with `macro_rules`; the last one added is tried
first, so a module that imports this one and adds closers tries them before this module's: it
tries `assumption` first itself when a closer of its own could fix a metavariable a hypothesis
should fix. -/
syntax "llvm_native_leaf" : tactic

-- a component of the caller's state that the callee kept
macro_rules | `(tactic| llvm_native_leaf) => `(tactic|
  first
  | exact (‹St.Kept _ _›).blocks | exact (‹St.Kept _ _›).contents
  | exact (‹St.Kept _ _›).frames | exact (‹St.Kept _ _›).acts
  | exact (‹St.Kept _ _›).active | exact (‹St.Kept _ _›).tagged
  | exact (‹St.Kept _ _›).used
  | exact (‹St.KeptR _ _›).blocks | exact (‹St.KeptR _ _›).contents)
-- the caller's `i8` array as owned stored bytes read as its values, and its range readable
-- (`IR/Own/StoredBytes.lean`), the array non-empty by a fact of the context (`using`)
macro_rules | `(tactic| llvm_native_leaf) => `(tactic|
  first
  | exact (own_storedBytes_of_intArr ‹_› ‹_› ‹_›).2
  | exact (own_storedBytes_of_intArr ‹_› ‹_› ‹_›).1
  | exact rangeOK_of_intArr ‹_› ‹_›)
-- the caller's arrays at the return: the callee kept their blocks and contents
macro_rules | `(tactic| llvm_native_leaf) => `(tactic|
  first
  | exact IntArr.congr ‹_› (‹St.KeptR _ _›).blocks (‹St.KeptR _ _›).contents
  | exact IntArr.congr ‹_› (‹St.Kept _ _›).blocks (‹St.Kept _ _›).contents
  | exact IntArrW.congr ‹_› (‹St.KeptR _ _›).blocks (‹St.KeptR _ _›).contents
  | exact IntArrW.congr ‹_› (‹St.Kept _ _›).blocks (‹St.Kept _ _›).contents)
-- the cheap closers, declared last in this module so that they are tried before its other ones
macro_rules | `(tactic| llvm_native_leaf) => `(tactic| exact own_emp _)
macro_rules | `(tactic| llvm_native_leaf) => `(tactic| exact True.intro)
macro_rules | `(tactic| llvm_native_leaf) => `(tactic| rfl)
macro_rules | `(tactic| llvm_native_leaf) => `(tactic| assumption)

/-- **`llvm_from_native h (using t, …)?`**: a whole-state triple from the native contract `h`,
through `triple_of_ltripleL_at` (a family `h`, or one contract), for the relational form of
a call contract `spec_of_contract_rel_total`, or, for a writer, `triple_of_writer32R` over its array
by its values (`IR/Own/Writers.lean`), then `triple_of_writer32` over data bytes
(`IR/Own/StoredInts.lean`), then `triple_of_writerR` over an array of any width by its values
(`IR/Own/Writers.lean`), each when imported. See the section's doc. -/
syntax (name := llvmFromNative) "llvm_from_native " term (" using " term,+)? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| llvm_from_native $h $[using $ts,*]?) => do
    if let some ts := ts then
      for t in ts.getElems do
        evalTactic (← `(tactic| have := $t))
    let saved ← saveState
    -- the relational form when the goal and `h` have its shape, then the writer form, otherwise
    -- the plain form. Only the shape falls back: a side fact left is a goal in every form.
    try
      evalTactic (← `(tactic| refine spec_of_contract_rel_total (fun s₀ => ?_) _ _))
      evalTactic (← `(tactic| refine triple_of_ltripleL_at (fun (_ : Unit) => $h s₀) ?_))
    catch _ =>
      saved.restore
      let saved ← saveState
      try
        -- a writer's contract over a guarded `i32` array, by its values (`IR/Own/Writers.lean`) or
        -- over data bytes (`IR/Own/StoredInts.lean`), then over a guarded array of any width by its
        -- values (`IR/Own/Writers.lean`), when imported
        let ws := [`LLVM2Lean.IR.Own.triple_of_writer32R, `LLVM2Lean.IR.Own.triple_of_writer32,
          `LLVM2Lean.IR.Own.triple_of_writerR]
        let ws ← ws.filterM fun w => return (← getEnv).contains w
        if ws.isEmpty then throwError "llvm_from_native: no writer form"
        let saved ← saveState
        let mut done := false
        for w in ws do
          unless done do
            try
              evalTactic (← `(tactic| refine $(mkIdent w) _ $h ?_))
              done := true
            catch _ => saved.restore
        unless done do throwError "llvm_from_native: no writer form applies"
      catch _ =>
        saved.restore
        let saved ← saveState
        try
          evalTactic (← `(tactic| refine triple_of_ltripleL_at $h ?_))
        catch _ =>
          saved.restore
          evalTactic (← `(tactic| refine triple_of_ltripleL_at (fun (_ : Unit) => $h) ?_))
    Sides.closeMain (← `(tactic| llvm_native_leaf))

end LLVM2Lean.IR.Own
