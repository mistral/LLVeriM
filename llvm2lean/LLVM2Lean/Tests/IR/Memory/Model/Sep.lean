import FVM.Core.Memory.Prog
import LLVM2Lean.IR.Memory.Model.Sep
import LLVM2Lean.IR.Spec.MemModel.Lens
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# The guarded `LocalG`s of `IR/Memory/Model/Sep.lean`, chained through the program logic

`two_allocas_store_load`: two `alloca`s, a store into the first block, then a load of it, on
LLVM2Lean's state through `memOp`, proved from `alloca_localG`, `store_localG` and `load_localG` by
`LTriple.memOp`, `LTriple.frame` and `LTriple.bind`, without unfolding `run`. The guards chain
through `alloca`'s exact move of the global part (`AllocaG`): a frame still exists after the first
`alloca` (`AllocaG.frames_ne_nil`), the new block passes the access guard
(`AllocaG.accessOK_new`) and keeps it across the second `alloca` (`AllocaG.accessOK_old`).
An `example` applies `free_localG` through the lens: a heap block's record goes to `freed`.
-/

namespace LLVM2Lean.Tests.IR.Memory.Model.Sep

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst FVM.SemM FVM.Memory MemModel MProp

abbrev t32 : Ty := .int 32

/-- The error assertion of the chain: only an `alloca` fails, with `oom`. -/
abbrev QEo : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event :=
  fun e _ _ _ => e = .oom

/-- A fact beside an owned part, as the owned part beside the fact with nothing owned. -/
theorem sep_fact_emp {F : LProp} {C : Prop} {r : LRes} (hc : C) (hF : F r) :
    (F ∗ fun r => C ∧ MProp.emp r) r :=
  ⟨r, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, hF, hc, rfl⟩

/-- Swap which owned part carries the fact. -/
theorem sep_fact_swap {F G : LProp} {C : Prop} {r : LRes} (h : (F ∗ fun r => C ∧ G r) r) :
    (G ∗ fun r => C ∧ F r) r := by
  obtain ⟨a, b, hj, hF, hc, hG⟩ := h
  exact ⟨b, a, hj.comm, hG, hc, hF⟩

/-- The fact of a separating conjunction. -/
theorem sep_fact_elim {F G : LProp} {C : Prop} {r : LRes} (h : (F ∗ fun r => C ∧ G r) r) : C := by
  obtain ⟨-, -, -, -, hc, -⟩ := h
  exact hc

/-- A triple with error assertion `QEo`, framed: the frame is dropped from the error assertion. -/
theorem framed {α : Type} {x : M α} {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : α → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event} {D : DivPost Event}
    (F : LProp) (h : LTriple stL x P Q QEo D) :
    LTriple stL x (fun o s hi => F ∗ P o s hi) (fun v o s hi => F ∗ Q v o s hi) QEo D :=
  LTriple.conseq (h.frame F) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ ⟨_, _, _, _, he⟩ => he)

/-- Two `alloca`s of 4 bytes, a store of `x` into the first block, a load of it. -/
def prog (c₁ c₂ : Nat) (x : BitVec 32) : M Val := do
  let p ← (memOp stL id (Op.alloca 4 4 false c₁) : M Ptr)
  let _ ← (memOp stL id (Op.alloca 4 4 false c₂) : M Ptr)
  (memOp stL id (Op.store {} t32 (.val p) (.int 32 (.val x)) 4) : M Unit)
  (memOp stL id (Op.load {} t32 (.val p) 4) : M Val)

/-- **Two `alloca`s, a store, a load**: in a function (a frame exists), from nothing owned, the
load returns the stored value; the only failure is an `alloca`'s `oom`. -/
theorem two_allocas_store_load (c₁ c₂ : Nat) (x : BitVec 32) (D : DivPost Event) :
    LTriple stL (prog c₁ c₂ x)
      (fun _ s _ r => (globOf s.mem).frames ≠ [] ∧ MProp.emp r)
      (fun w _ _ _ _ => w = .int 32 (.val x)) QEo D := by
  have ht : t32.storable = true := by decide
  have hv : t32.admits (.int 32 (.val x)) = true := by simp [Ty.admits]
  have hs : (4 : Nat) < Mem.maxAlloc := by decide
  have hn : t32.storeSize ≤ 4 := by decide
  -- the first `alloca`: a frame is left, and the new block passes the write guard
  have hA1 := LTriple.memOp (L := stL) (ι := id) (QE := QEo) (D := D)
    (alloca_localG 4 4 c₁ false hs)
    (fun _ (s : St) _ => (globOf s.mem).frames ≠ [])
    (fun p _ (s : St) _ => ((globOf s.mem).frames ≠ [] ∧
      AccessOK (globOf s.mem) p t32.storeSize 4 .write) ∧ p.off = 0)
    (fun _ _ _ h => h)
    (fun _ _ _ _ _ _ hg => ⟨⟨hg.frames_ne_nil, hg.accessOK_new .write hn (by decide) rfl⟩,
      by rw [hg.1]⟩)
    (fun _ he _ _ _ _ _ _ => he)
  -- the second `alloca`, the first block framed: its guard is kept
  have hA2 : ∀ p : Ptr, LTriple stL (memOp stL id (Op.alloca 4 4 false c₂) : M Ptr)
      (fun _ s _ r => (((globOf s.mem).frames ≠ [] ∧
        AccessOK (globOf s.mem) p t32.storeSize 4 .write) ∧ p.off = 0) ∧
        newBlockPt p.blk 4 .alive r)
      (fun q _ s _ => newBlockPt p.blk 4 .alive ∗ fun r =>
        (AccessOK (globOf s.mem) p t32.storeSize 4 .write ∧ p.off = 0) ∧
          newBlockPt q.blk 4 .alive r) QEo D := fun p =>
    LTriple.conseq (framed (newBlockPt p.blk 4 .alive) (LTriple.memOp (L := stL) (ι := id)
        (QE := QEo) (D := D) (alloca_localG 4 4 c₂ false hs)
        (fun _ (s : St) _ => ((globOf s.mem).frames ≠ [] ∧
          AccessOK (globOf s.mem) p t32.storeSize 4 .write) ∧ p.off = 0)
        (fun _ _ (s : St) _ => AccessOK (globOf s.mem) p t32.storeSize 4 .write ∧ p.off = 0)
        (fun _ _ _ h => h.1.1)
        (fun _ _ _ _ _ h hg => ⟨hg.accessOK_old h.1.2, h.2⟩)
        (fun _ he _ _ _ _ _ _ => he)))
      (fun _ _ _ _ h => sep_fact_emp h.1 h.2) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  -- the store into the first block, the second framed
  have hSt : ∀ p q : Ptr, LTriple stL
      (memOp stL id (Op.store {} t32 (.val p) (.int 32 (.val x)) 4) : M Unit)
      (fun _ s _ => newBlockPt p.blk 4 .alive ∗ fun r =>
        (AccessOK (globOf s.mem) p t32.storeSize 4 .write ∧ p.off = 0) ∧
          newBlockPt q.blk 4 .alive r)
      (fun _ _ s _ => newBlockPt q.blk 4 .alive ∗ fun r =>
        AccessOK (globOf s.mem) p t32.storeSize 4 .write ∧
          blockPt (cellsIn p.blk p.off.toNat t32.storeSize) Perm.full
            (fun l => (encode t32 (.int 32 (.val x)))[l.2 - p.off.toNat]?) p.blk Perm.full
            .alive r) QEo D := fun p q =>
    LTriple.conseq (framed (newBlockPt q.blk 4 .alive) (LTriple.memOp (L := stL) (ι := id)
        (QE := QEo) (D := D)
        (store_localG t32 p (.int 32 (.val x)) 4 ht hv Perm.full (fun _ => none))
        (fun _ (s : St) _ => AccessOK (globOf s.mem) p t32.storeSize 4 .write)
        (fun _ _ (s : St) _ => AccessOK (globOf s.mem) p t32.storeSize 4 .write)
        (fun _ _ _ h => h) (fun _ _ s _ m' h hg => by
          change globOf m' = globOf s.mem at hg
          change AccessOK (globOf m') p t32.storeSize 4 .write
          rw [hg]; exact h)
        (fun _ h => h.elim)))
      (fun _ _ _ _ h => by
        have h' := sep_fact_swap h
        obtain ⟨a, b, hj, hq, ⟨hg, h0⟩, hp⟩ := h'
        refine ⟨a, b, hj, hq, hg, ?_⟩
        have := newBlockPt.toBlockPt hp
        simpa [h0] using this)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  -- the load of the first block
  have hLd : ∀ p q : Ptr, LTriple stL (memOp stL id (Op.load {} t32 (.val p) 4) : M Val)
      (fun _ s _ => newBlockPt q.blk 4 .alive ∗ fun r =>
        AccessOK (globOf s.mem) p t32.storeSize 4 .write ∧
          blockPt (cellsIn p.blk p.off.toNat t32.storeSize) Perm.full
            (fun l => (encode t32 (.int 32 (.val x)))[l.2 - p.off.toNat]?) p.blk Perm.full
            .alive r)
      (fun w _ _ _ _ => w = .int 32 (.val x)) QEo D := fun p q =>
    LTriple.conseq (framed (newBlockPt q.blk 4 .alive) (LTriple.memOp (L := stL) (ι := id)
        (QE := QEo) (D := D)
        (load_localG t32 p 4 ht Perm.full Perm.full
          (fun l => (encode t32 (.int 32 (.val x)))[l.2 - p.off.toNat]?) .alive (by decide))
        (fun _ (s : St) _ => AccessOK (globOf s.mem) p t32.storeSize 4 .write)
        (fun w _ _ _ => w = .int 32 (.val x))
        (fun _ _ _ h => ⟨h.toRead, LoadOK.of_int_val (loadAns_encode _ t32 p _ ht hv)⟩)
        (fun _ _ _ _ _ _ hg => by rw [hg.2]; exact loadAns_encode _ t32 p _ ht hv)
        (fun _ h => h.elim)))
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => sep_fact_elim h) (fun _ _ _ _ h => h)
  unfold prog
  refine LTriple.bind hA1 fun p => ?_
  refine LTriple.bind (hA2 p) fun q => ?_
  exact LTriple.bind (hSt p q) fun _ => hLd p q

/-- **`free` of a heap block**, through the lens: the record in full goes from `alive` to `freed`,
the global part's record of the block says `freed` (`freedGlob`), the activations are kept. -/
example (fam : Fam) (r : Ptr) (hr : r ≠ Ptr.null) (h0 : r.off = 0) (A : List Act)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (memOp stL id (Op.free fam (.val r)) : M Unit)
      (fun _ s _ res => ((∃ k, (globOf s.mem).blocks[r.blk]? = some k ∧ k.kind = .heap fam) ∧
        s.acts = A) ∧ recPt r.blk Perm.full .alive res)
      (fun _ _ s _ res => ((∃ k, (globOf s.mem).blocks[r.blk]? = some k ∧ k.live = .freed) ∧
        s.acts = A) ∧ recPt r.blk Perm.full .freed res) QE D :=
  LTriple.memOpF (L := stL) (ι := id) (free_localG fam r hr h0 .alive (by decide))
    (φ := fun g => ∃ k, g.blocks[r.blk]? = some k ∧ k.kind = .heap fam)
    (ψ := fun _ g => ∃ k, g.blocks[r.blk]? = some k ∧ k.live = .freed)
    (memIndep_acts A) (fun _ h => h)
    (fun _ g g' ⟨k, hk, _⟩ hg' => by
      refine ⟨{ k with live := .freed }, ?_, rfl⟩
      subst hg'
      simp [freedGlob, Array.getElem?_modify, hk])
    (fun _ h => h.elim)

/-! ## The guard of an access a `llvm.ptrmask` anchor aligns -/

/-- **An anchored access passes the guard**: a pointer 64 bytes into a block aligned to 16, which
`llvm.ptrmask` aligned to 64 (`Root.mask 64 64`), passes `AccessOK` at alignment 64: the block's
alignment does not divide 64, the anchor aligns the address instead (`Ptr.maskAligns`). -/
example {g : Glob} {b : BlockId} {k : BlockMeta} (h0 : b ≠ 0) (hk : g.blocks[b]? = some k)
    (hh : k.hidden = false) (ha : k.align = 16) (hs : 72 ≤ k.size) :
    AccessOK g ⟨b, 64, [.mask 64 64]⟩ 8 64 .read := by
  have hm : Ptr.maskAligns ⟨b, 64, [.mask 64 64]⟩ 64 = true := by
    first | (simp only [Ptr.maskAligns]; decide) | simp [Ptr.maskAligns]
  unfold AccessOK
  refine ⟨h0, k, hk, hh, (fun h => nomatch h), ?_, ⟨by omega, .inr hm⟩, .inr hm⟩
  simpa using hs

/-- Without the anchor the same access fails the guard: the block's alignment, 16, does not divide
64. -/
example {g : Glob} {b : BlockId} {k : BlockMeta} (hk : g.blocks[b]? = some k) (ha : k.align = 16) :
    ¬ AccessOK g ⟨b, 64, []⟩ 8 64 .read := by
  unfold AccessOK
  intro hA
  obtain ⟨-, k', hk', -, -, -, ⟨-, h | h⟩, -⟩ := hA
  · rw [hk] at hk'; cases hk'; rw [ha] at h; exact absurd h (by decide)
  · simp at h

end LLVM2Lean.Tests.IR.Memory.Model.Sep
