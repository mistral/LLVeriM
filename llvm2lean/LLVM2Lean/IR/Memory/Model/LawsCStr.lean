import LLVM2Lean.IR.Memory.Model.Steps
import LLVM2Lean.IR.Memory.Model.Effects

/-!
# The read of a C string as one operation: read determinism

`cStr` (`Mem.readCStr`) changes nothing, so the frame laws hold as for the other observers
(`Model.Laws`). Its footprint is the string's record and every cell of its block: a function of the
global part that covers every byte the read may reach, since the read stops at the end of the
block. Two memories with the same global part, the same record and the same cells in that block
read the same string (`readCStr_congr`): every byte is an `i8` load in the block (`load_congr`),
and the test of an uninitialised byte reads the cell and the record (`uninitAt_congr`).
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory MemModel

/-- A byte outside its block was never written (`Mem.Wf.contents`). -/
theorem contents_none_outside {m : Mem} (hw : m.HWf) {b : BlockId} {o : Nat} {k : BlockMeta}
    (hk : m.meta? b = some k) (ho : ¬ o < k.size) : m.contents[(b, o)]? = none := by
  apply ExtTreeMap.getElem?_eq_none
  intro hm
  obtain ⟨k', hk', hlt⟩ := hw.contents b o hm
  rw [hk] at hk'
  cases hk'
  exact ho hlt

/-- The test of a provably uninitialised byte reads the cell and the record. -/
theorem uninitAt_congr {m₁ m₂ : Mem} (hw₁ : m₁.HWf) (hw₂ : m₂.HWf) {b : BlockId} {o : Nat}
    (hk : m₁.meta? b = m₂.meta? b)
    (hc : (cellOf m₁ (b, o)).isSome → cellOf m₁ (b, o) = cellOf m₂ (b, o)) :
    m₁.uninitAt b o = m₂.uninitAt b o := by
  have hcont : m₁.contents[(b, o)]? = m₂.contents[(b, o)]? := by
    cases hm : m₁.meta? b with
    | none =>
      rw [getElem?_eq_none_of_meta?_none hw₁ hm, getElem?_eq_none_of_meta?_none hw₂ (hk ▸ hm)]
    | some k =>
      by_cases ho : o < k.size
      · have h := hc (cellOf_isSome.mpr ⟨k, hm, ho⟩)
        simp only [cellOf, hm, ← hk, ho, ite_true, Option.some.injEq] at h
        exact h
      · rw [contents_none_outside hw₁ hm ho, contents_none_outside hw₂ (hk ▸ hm) ho]
  simp only [Mem.uninitAt, ExtTreeMap.contains_eq_isSome_getElem?, hcont, hk]

/-- **The string read agrees**: the same global part, the same record of the string's block and
the same cells in it give the same string. -/
theorem readCStr_congr {m₁ m₂ : Mem} (hw₁ : m₁.HWf) (hw₂ : m₂.HWf) (hg : globOf m₁ = globOf m₂)
    {q : Ptr} (hk : m₁.meta? q.blk = m₂.meta? q.blk)
    (hc : ∀ l, l.1 = q.blk → (cellOf m₁ l).isSome → cellOf m₁ l = cellOf m₂ l)
    (max : Option Nat) : m₁.readCStr (.val q) max = m₂.readCStr (.val q) max := by
  have hgo : ∀ left fuel i acc,
      Mem.readCStr.go m₁ q left fuel i acc = Mem.readCStr.go m₂ q left fuel i acc := by
    intro left fuel
    induction fuel with
    | zero => intro i acc; rfl
    | succ fuel ih =>
      intro i acc
      have hl : m₁.loadU (.int 8) (.val { q with off := q.off + BitVec.ofNat 64 i }) 1 =
          m₂.loadU (.int 8) (.val { q with off := q.off + BitVec.ofNat 64 i }) 1 :=
        loadU_congr hg hk fun l hl hs => hc l hl.1 hs
      have hu : m₁.uninitAt q.blk (q.off + BitVec.ofNat 64 i).toNat =
          m₂.uninitAt q.blk (q.off + BitVec.ofNat 64 i).toNat :=
        uninitAt_congr hw₁ hw₂ hk fun hs => hc _ rfl hs
      simp only [Mem.readCStr.go, hl, hu, ih]
  have hck : m₂.check q 1 1 .read = m₁.check q 1 1 .read := Mem.check_congr _ _ _ hk.symm (occupied_eq_of_glob hg).symm
  have hh : m₁.hiddenAt q.blk = m₂.hiddenAt q.blk := by simp only [Mem.hiddenAt, hk]
  simp only [Mem.readCStr, Mem.deref, bind, Except.bind, hck, hk, hgo, hh]

theorem fp_cStr_val (q : Ptr) (max : Option Nat) (m : Mem) :
    MemInst.fp (Op.cStr (.val q) max) m =
      ⟨fun l => l.1 = q.blk ∧ (globOf m).inBlock l, fun _ => False,
        fun b => b = q.blk ∧ (globOf m).hasBlock b, fun _ => False⟩ := rfl

/-- **(7) for `cStr`**: the record and the cells of the string's block (`readCStr_congr`). -/
theorem cStr_readDet {p : PPtr} {max : Option Nat} {m₁ m₂ : Mem} (hw₁ : m₁.HWf) (hw₂ : m₂.HWf)
    (hg : globOf m₁ = globOf m₂)
    (hr : ∀ l, (MemInst.fp (Op.cStr p max) m₁).reads l → cellOf m₁ l = cellOf m₂ l)
    (hrr : ∀ b, (MemInst.fp (Op.cStr p max) m₁).rrecs b → infoOf m₁ b = infoOf m₂ b) :
    OutcomeAgree (μ := Mem) (MemInst.fp (Op.cStr p max) m₁) m₁ m₂
      (MemInst.run (Op.cStr p max) m₁) (MemInst.run (Op.cStr p max) m₂) := by
  show OutcomeAgree _ m₁ m₂ (withMem m₁ (m₁.readCStr p max)) (withMem m₂ (m₂.readCStr p max))
  have hs : m₁.readCStr p max = m₂.readCStr p max := by
    cases p with
    | val q =>
      have hk : m₁.meta? q.blk = m₂.meta? q.blk := meta?_eq_of_glob' hg fun hs =>
        hrr q.blk (by rw [fp_cStr_val]; exact ⟨rfl, (hasBlock_glob m₁ q.blk).mpr hs⟩)
      exact readCStr_congr hw₁ hw₂ hg hk (fun l hl hs =>
        hr l (by rw [fp_cStr_val]; exact ⟨hl, (inBlock_glob m₁ l).mpr hs⟩)) max
    | noprov a => rfl
    | poison => rfl
  rw [hs]
  cases p <;> exact agree_withMem hg (fun _ h => h) (fun _ h => h) _

end LLVM2Lean.IR.MemInst
