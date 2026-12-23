import LLVM2Lean.IR.Memory.Model.LawsBulk
import LLVM2Lean.IR.Memory.Model.LawsMeta
import LLVM2Lean.IR.Memory.Model.LawsStack
import LLVM2Lean.IR.Memory.Model.LawsRealloc
import LLVM2Lean.IR.Memory.Model.LawsInit
import LLVM2Lean.IR.Memory.Model.LawsCStr

/-!
# LLVM's memory is a lawful generic memory

`instLawful : LawfulMemModel Mem` (frame laws and `wf_init`), `instReadDet : ReadDetMemModel Mem`
and `instCoherent : CoherentMemModel Mem`: the seven laws of the generic layer (docs: what LLVM2Lean
takes from FVM, "The laws of LLVM's memory") for the instance of `Model.Instance` over LLVM2Lean's
`Mem`, unchanged, assembled from `Model.Steps`, `Model.Bulk`, `Model.Stack` (`load`, `store`,
`alloca`, `malloc`, `free`, `lifetime`, `memcpy`, `charge`, `pushFrame`, `popFrame`,
`setFrameHidden`, `alloc`), the per-operation files `Model.LawsBulk` (`memset`, `memmove`),
`Model.LawsMeta` (`escape`, `setHidden`, the poison writes; `LawsBulk` also has the observers
`check`, `byvalBytes`), `Model.LawsCStr` (`cStr`), this file (the record reads `fixedOf`, `liveOf`
and the activation mark `actMark`, observers), `Model.LawsStack` (`stacksave`, `stackrestore`),
`Model.LawsAlloc` and `Model.LawsRealloc` (`allocCopy`, `calloc`, `realloc`, `freeCopy`),
`Model.LawsInit` (`alloc`'s flags, `initGlobal`), and LLVM2Lean's memory laws
(`IR/Memory/Laws.lean`):

| law | how (LLVM2Lean lemma used) |
|---|---|
| `wf_run` | `Mem.Wf.store`, `Mem.Wf.alloca`, `Mem.Wf.malloc`, `Mem.Wf.free`, … one per operation (`IR/Memory/Wf.lean`); `allocCopy` needs its guard; `freeCopy` ends a block, owned or not (`Mem.Wf.setLive_dead`) |
| `unchanged` | `store_eq_ok`, `getElem?_writeList`, `length_encode`; `alloca_eq_ok`/`alloc_eq_ok` + `Array.getElem?_push`; `free_eq_ok` + `meta?_modifyMeta`; `getElem?_eraseRange` (`Erases`) |
| `unchangedRec` | the same inversions; `meta?_modifyMeta_ne` for `free`, `freeCopy`, `realloc` |
| `create_covered` | only allocation creates cells, in the appended block, which had no record (`Mem.meta?_lt`) |
| `cell_live` | by construction: `cellOf` and `infoOf` both test `meta?` (CompCert's "allocated") |
| `glob_rel` | `writeBytes` and `eraseRange` keep `glob`; appending keeps old records; `setLive` changes only liveness; `escape` only sets `escaped` |
| `readDet` | `check_congr`, `load_eq`, `check_eq_ok_iff`, `readBytes_congr`; allocation decodes against the alive ranges and `floor`, both read off `glob`; created cells hold no byte (`Wf.contents`) or bytes fixed by the arguments and the read cells (`effect_pushWrite`) |

Why `readDet` holds of created cells (they are created on both sides with the same value): the
new block id is the block count and its address is decoded from the oracle's answer
against the global alive list, so both are fixed by `glob`; its cells hold no byte because
`Wf.contents` forbids stray bytes beyond the existing blocks, except the bytes `allocCopy`,
`calloc` and `realloc` write, which are arguments (`allocCopy`, `calloc`) or the old block's
cells, read (`realloc`).
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory MemModel

/-! ## (1) The invariant is preserved -/

theorem step_wf {β : Type} (o : Op β) (m m' : Mem) (v : β) (hw : m.Wf)
    (h : MemInst.run o m = .ok (v, m')) : m'.Wf := by
  cases o with
  | load sp t p a => rw [(withMem_eq_ok h).2]; exact hw
  | store sp t p v' a => exact hw.store (Mem.storeVia_ok (unitAns_eq_ok h))
  | rmw t p a f =>
    rcases Mem.rmw_mem (show m.rmw t p a f = .ok (v, m') from h) with rfl | ⟨x, hs⟩
    · exact hw
    · exact hw.store hs
  | alloca size align d c => exact hw.alloca h
  | malloc fam size align s c => exact hw.malloc h
  | free fam p => exact hw.free (unitAns_eq_ok h)
  | lifetime start p => exact hw.lifetime (unitAns_eq_ok h)
  | memcpy dst src len => exact hw.memcpy (unitAns_eq_ok h)
  | charge B n => exact charge_wf hw (unitAns_eq_ok h)
  | pushFrame => cases h; exact hw.pushFrame
  | popFrame => exact hw.popFrame (unitAns_eq_ok h)
  | alloc size align kind live c u lb => exact hw.alloc h
  | setFrameHidden hd => cases h; exact hw.setFrameHidden hd
  | memset dst x len => exact memset_wf hw h
  | memmove dst src len => exact memmove_wf hw h
  | stacksave c => exact hw.stacksave h
  | stackrestore tok => exact hw.stackrestore (unitAns_eq_ok h)
  | escape b => cases h; exact hw.escape b
  | setHidden b hd => cases h; exact hw.setHidden
  | setNoModRef bs v => cases h; exact hw.setNoModRef
  | poisonRange b x n => cases h; exact hw.poisonRange
  | poisonFrom b x => cases h; exact hw.poisonFrom
  | poisonArg n w => cases h; exact hw.poisonArg
  | allocCopy size align bs c =>
    obtain ⟨hl, h'⟩ := allocCopyRun_eq_ok h
    exact hw.allocCopy hl h'
  | calloc k n s c => exact hw.calloc h
  | realloc p n s c => exact hw.realloc h
  | freeCopy w =>
    rcases freeCopy_ok h with rfl | ⟨q, -, -, rfl⟩
    · exact hw
    · exact hw.setLive_dead _
  | check p n a acc => rw [(withMem_eq_ok h).2]; exact hw
  | byvalBytes src n a => rw [(withMem_eq_ok h).2]; exact hw
  | readGlob => cases h; exact hw
  | cStr p mx => rw [(withMem_eq_ok h).2]; exact hw
  | fixedOf b => cases h; exact hw
  | liveOf b => cases h; exact hw
  | actMark => cases h; exact hw
  | initGlobal b t w => exact hw.initGlobal (unitAns_eq_ok h)

/-! ## (2) Cells outside the write footprint -/

theorem step_unchanged {β : Type} (o : Op β) (m m' : Mem) (v : β) (l : BlockId × Nat)
    (hw : m.HWf) (h : MemInst.run o m = .ok (v, m')) (hl : ¬ (MemInst.fp o m).wcells l)
    (hs : (cellOf m l).isSome) : cellOf m' l = cellOf m l := by
  have hm : (m.meta? l.1).isSome := by obtain ⟨k, hk, -⟩ := cellOf_isSome.mp hs; simp [hk]
  cases o with
  | load sp t p a => rw [(withMem_eq_ok h).2]
  | store sp t p v' a =>
    obtain ⟨q, k, rfl, -, -, -, rfl⟩ := Mem.store_eq_ok (Mem.storeVia_ok (unitAns_eq_ok h))
    apply cellOf_writeBytes_of_not
    rw [length_encode]
    exact fun hc => hl (And.intro hc ((inBlock_glob m l).mpr hs))
  | rmw t p a f =>
    rcases Mem.rmw_mem (show m.rmw t p a f = .ok (v, m') from h) with rfl | ⟨x, hs'⟩
    · rfl
    · obtain ⟨q, k, rfl, -, -, -, rfl⟩ := Mem.store_eq_ok hs'
      apply cellOf_writeBytes_of_not
      rw [length_encode]
      exact fun hc => hl (And.intro hc ((inBlock_glob m l).mpr hs))
  | alloca size align d c =>
    obtain ⟨fr, frs, x, -, -, -, -, rfl⟩ := Mem.alloca_eq_ok h
    exact cellOf_push_old (m' := { m with blocks := _, frames := _, mark := _ }) rfl rfl hm
  | malloc fam size align s c =>
    rcases malloc_ok h with rfl | ⟨x, rfl⟩
    · rfl
    · exact cellOf_push_old (m' := { m with blocks := _, mark := _ }) rfl rfl hm
  | free fam p =>
    rcases free_ok (unitAns_eq_ok h) with rfl | ⟨q, k, -, -, -, rfl⟩
    · rfl
    · rw [cellOf_setLive]
  | lifetime start p =>
    rcases lifetime_ok (unitAns_eq_ok h) with rfl | ⟨q, k, rfl, -, rfl⟩
    · rfl
    · by_cases hb : l.1 = q.blk
      · cases start
        · exact congrFun (cellOf_setLive m q.blk .dead) l
        · exact absurd (And.intro rfl (And.intro hb ((inBlock_glob m l).mpr hs))) hl
      · exact cellOf_lifeStep_ne m start q.blk k hb
  | memcpy dst src len =>
    rcases memcpy_ok (unitAns_eq_ok h) with rfl | ⟨d, s, ks, kd, rfl, rfl, hl0, -, -, rfl⟩
    · rfl
    · apply cellOf_writeBytes_of_not
      rw [Mem.Wf.length_bytesOf]
      intro hc
      apply hl
      rw [fp_memcpy_val hl0]
      exact And.intro hc ((inBlock_glob m l).mpr hs)
  | charge B n => obtain rfl := charge_ok (unitAns_eq_ok h); rfl
  | pushFrame => cases h; rfl
  | popFrame =>
    obtain ⟨fr, frs, -, rfl⟩ := popFrame_ok (unitAns_eq_ok h)
    exact congrFun (cellOf_endAll m fr.blks) l
  | alloc size align kind live c u lb =>
    obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok h
    exact cellOf_push_old (m' := { m with blocks := _, mark := _ }) rfl rfl hm
  | setFrameHidden hd => cases h; exact congrFun (cellOf_setFrameHidden m hd) l
  | memset dst x len => exact memset_unchanged h hl hs
  | memmove dst src len => exact memmove_unchanged h hl hs
  | stacksave c =>
    obtain ⟨x, fr, frs, -, rfl⟩ := stacksave_ok h
    exact cellOf_push_old (m' := saved m x fr frs) rfl rfl hm
  | stackrestore tok =>
    obtain ⟨t, F, u, -, rfl, -⟩ := stackrestore_ok (unitAns_eq_ok h)
    exact congrFun (cellOf_endAll m _) l
  | escape b => cases h; exact congrFun (cellOf_modifyMeta m b (f := escOne) fun _ => rfl) l
  | setHidden b hd => cases h; exact congrFun (cellOf_modifyMeta m b (f := hidOne hd) fun _ => rfl) l
  | setNoModRef bs v => cases h; exact congrFun (cellOf_setNoModRef m bs v) l
  | poisonRange b x n => exact poison_unchanged (Or.inl ⟨b, x, n, rfl⟩) h hl hs
  | poisonFrom b x => exact poison_unchanged (Or.inr (Or.inl ⟨b, x, rfl⟩)) h hl hs
  | poisonArg n w => exact poison_unchanged (Or.inr (Or.inr ⟨n, w, rfl⟩)) h hl hs
  | allocCopy size align bs c =>
    obtain ⟨x, -, rfl⟩ := allocCopy_ok h
    exact cellOf_pushWrite_old (contents_size_none hw) hm
  | calloc k n s c =>
    rcases calloc_ok hw.nonnull h with rfl | ⟨x, rfl⟩
    · rfl
    · exact cellOf_pushWrite_old (contents_size_none hw) hm
  | realloc p n s c => exact realloc_unchanged hw h hm
  | freeCopy w =>
    rcases freeCopy_ok h with rfl | ⟨q, -, -, rfl⟩
    · rfl
    · rw [cellOf_setLive]
  | check p n a acc => rw [(withMem_eq_ok h).2]
  | byvalBytes src n a => rw [(withMem_eq_ok h).2]
  | readGlob => cases h; rfl
  | cStr p mx => rw [(withMem_eq_ok h).2]
  | fixedOf b => cases h; rfl
  | liveOf b => cases h; rfl
  | actMark => cases h; rfl
  | initGlobal b t w => exact initGlobal_unchanged h hl hs

/-! ## (3) Records outside the write footprint -/

theorem step_unchangedRec {β : Type} (o : Op β) (m m' : Mem) (v : β) (b : BlockId)
    (hw : m.HWf) (h : MemInst.run o m = .ok (v, m')) (hb : ¬ (MemInst.fp o m).wrecs b)
    (hs : (infoOf m b).isSome) : infoOf m' b = infoOf m b := by
  have hm : (m.meta? b).isSome := by simpa [infoOf] using hs
  cases o with
  | load sp t p a => rw [(withMem_eq_ok h).2]
  | rmw t p a f =>
    rcases Mem.rmw_mem (show m.rmw t p a f = .ok (v, m') from h) with rfl | ⟨x, hs'⟩
    · rfl
    · obtain ⟨q, k, rfl, -, -, -, rfl⟩ := Mem.store_eq_ok hs'
      rfl
  | store sp t p v' a =>
    obtain ⟨q, k, rfl, -, -, -, rfl⟩ := Mem.store_eq_ok (Mem.storeVia_ok (unitAns_eq_ok h))
    rfl
  | alloca size align d c =>
    obtain ⟨fr, frs, x, -, -, -, -, rfl⟩ := Mem.alloca_eq_ok h
    simp only [infoOf]
    rw [meta?_push_old rfl hm]
  | malloc fam size align s c =>
    rcases malloc_ok h with rfl | ⟨x, rfl⟩
    · rfl
    · simp only [infoOf]
      rw [meta?_push_old rfl hm]
  | free fam p =>
    rcases free_ok (unitAns_eq_ok h) with rfl | ⟨q, k, rfl, hq, hk, rfl⟩
    · rfl
    · apply infoOf_setLive_ne
      intro he
      subst he
      apply hb
      rw [fp_free_val hq]
      exact ⟨rfl, (hasBlock_glob m q.blk).mpr hm⟩
  | lifetime start p =>
    rcases lifetime_ok (unitAns_eq_ok h) with rfl | ⟨q, k, rfl, -, rfl⟩
    · rfl
    · rw [infoOf_lifeStep]
      apply infoOf_setLive_ne
      intro he
      subst he
      exact hb (And.intro rfl ((hasBlock_glob m q.blk).mpr hm))
  | memcpy dst src len =>
    rcases memcpy_ok (unitAns_eq_ok h) with rfl | ⟨d, s, ks, kd, rfl, rfl, -, -, -, rfl⟩
    · rfl
    · rfl
  | charge B n => obtain rfl := charge_ok (unitAns_eq_ok h); rfl
  | pushFrame => cases h; rfl
  | popFrame =>
    obtain ⟨fr, frs, hf, rfl⟩ := popFrame_ok (unitAns_eq_ok h)
    show infoOf (m.endAll fr.blks) b = infoOf m b
    rw [infoOf_endAll, ite_eq_right]
    intro hb'
    apply hb
    rw [fp_popFrame hf]
    exact ⟨hb', (hasBlock_glob m b).mpr hm⟩
  | alloc size align kind live c u lb =>
    obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok h
    simp only [infoOf]
    rw [meta?_push_old rfl hm]
  | setFrameHidden hd => cases h; exact congrFun (infoOf_setFrameHidden m hd) b
  | memset dst x len => rw [(memset_view h).1]
  | memmove dst src len => rw [(memmove_view h).1]
  | stacksave c =>
    obtain ⟨x, fr, frs, -, rfl⟩ := stacksave_ok h
    simp only [infoOf]
    rw [meta?_push_old rfl hm]
  | stackrestore tok =>
    obtain ⟨t, F, u, rfl, rfl, -⟩ := stackrestore_ok (unitAns_eq_ok h)
    show infoOf (m.endAll _) b = infoOf m b
    rw [infoOf_endAll, ite_eq_right]
    exact fun hb' => hb ⟨hb', (hasBlock_glob m b).mpr hm⟩
  | escape b' => cases h; exact congrFun (infoOf_modifyMeta m b' (f := escOne) fun _ => rfl) b
  | setHidden b' hd =>
    cases h; exact congrFun (infoOf_modifyMeta m b' (f := hidOne hd) fun _ => rfl) b
  | setNoModRef bs v => cases h; exact congrFun (infoOf_setNoModRef m bs v) b
  | poisonRange b' x n => rw [(poison_view (Or.inl ⟨b', x, n, rfl⟩) h).1]
  | poisonFrom b' x => rw [(poison_view (Or.inr (Or.inl ⟨b', x, rfl⟩)) h).1]
  | poisonArg n w => rw [(poison_view (Or.inr (Or.inr ⟨n, w, rfl⟩)) h).1]
  | allocCopy size align bs c =>
    obtain ⟨x, -, rfl⟩ := allocCopy_ok h
    exact infoOf_pushWrite_old hm
  | calloc k n s c =>
    rcases calloc_ok hw.nonnull h with rfl | ⟨x, rfl⟩
    · rfl
    · exact infoOf_pushWrite_old hm
  | realloc p n s c => exact realloc_unchangedRec h hb hm
  | freeCopy w =>
    rcases freeCopy_ok h with rfl | ⟨q, rfl, -, rfl⟩
    · rfl
    · apply infoOf_setLive_ne
      intro he
      subst he
      exact hb ⟨rfl, (hasBlock_glob m q.blk).mpr hm⟩
  | check p n a acc => rw [(withMem_eq_ok h).2]
  | byvalBytes src n a => rw [(withMem_eq_ok h).2]
  | readGlob => cases h; rfl
  | cStr p mx => rw [(withMem_eq_ok h).2]
  | fixedOf b => cases h; rfl
  | liveOf b => cases h; rfl
  | actMark => cases h; rfl
  | initGlobal b' t w => rw [(initGlobal_view h).1]

/-! ## (4) Created cells, (5) cells lie in records -/

theorem step_create_covered {β : Type} (o : Op β) (m m' : Mem) (v : β) (l : BlockId × Nat)
    (hw : m.HWf) (h : MemInst.run o m = .ok (v, m')) (h₁ : cellOf m l = none)
    (h₂ : (cellOf m' l).isSome) : (MemInst.fp o m).wrecs l.1 ∨ infoOf m l.1 = none := by
  cases o with
  | load sp t p a => rw [(withMem_eq_ok h).2, h₁] at h₂; simp at h₂
  | rmw t p a f =>
    rcases Mem.rmw_mem (show m.rmw t p a f = .ok (v, m') from h) with rfl | ⟨x, hs'⟩
    · rw [h₁] at h₂; simp at h₂
    · obtain ⟨q, k, rfl, -, -, -, rfl⟩ := Mem.store_eq_ok hs'
      rw [cellOf_writeBytes_isSome, h₁] at h₂; simp at h₂
  | store sp t p v' a =>
    obtain ⟨q, k, rfl, -, -, -, rfl⟩ := Mem.store_eq_ok (Mem.storeVia_ok (unitAns_eq_ok h))
    rw [cellOf_writeBytes_isSome, h₁] at h₂; simp at h₂
  | alloca size align d c =>
    obtain ⟨fr, frs, x, -, -, -, -, rfl⟩ := Mem.alloca_eq_ok h
    have hc := created_push (m' := { m with blocks := _, frames := _, mark := _ }) rfl rfl h₁ h₂
    exact Or.inr (by simp [infoOf, hc.2])
  | malloc fam size align s c =>
    rcases malloc_ok h with rfl | ⟨x, rfl⟩
    · rw [h₁] at h₂; simp at h₂
    · have hc := created_push (m' := { m with blocks := _, mark := _ }) rfl rfl h₁ h₂
      exact Or.inr (by simp [infoOf, hc.2])
  | free fam p =>
    rcases free_ok (unitAns_eq_ok h) with rfl | ⟨q, k, -, -, -, rfl⟩
    · rw [h₁] at h₂; simp at h₂
    · rw [cellOf_setLive, h₁] at h₂; simp at h₂
  | lifetime start p =>
    rcases lifetime_ok (unitAns_eq_ok h) with rfl | ⟨q, k, rfl, -, rfl⟩
    · rw [h₁] at h₂; simp at h₂
    · rw [cellOf_lifeStep_isSome, h₁] at h₂; simp at h₂
  | memcpy dst src len =>
    rcases memcpy_ok (unitAns_eq_ok h) with rfl | ⟨d, s, ks, kd, rfl, rfl, -, -, -, rfl⟩
    · rw [h₁] at h₂; simp at h₂
    · rw [cellOf_writeBytes_isSome, h₁] at h₂; simp at h₂
  | charge B n =>
    obtain rfl := charge_ok (unitAns_eq_ok h)
    rw [show cellOf (charged m n) l = cellOf m l from rfl, h₁] at h₂; simp at h₂
  | pushFrame =>
    cases h
    rw [show cellOf m.pushFrame l = cellOf m l from rfl, h₁] at h₂; simp at h₂
  | popFrame =>
    obtain ⟨fr, frs, -, rfl⟩ := popFrame_ok (unitAns_eq_ok h)
    rw [show cellOf (popped m fr frs) l = cellOf (m.endAll fr.blks) l from rfl,
      cellOf_endAll, h₁] at h₂
    simp at h₂
  | alloc size align kind live c u lb =>
    obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok h
    have hc := created_push (m' := { m with blocks := _, mark := _ }) rfl rfl h₁ h₂
    exact Or.inr (by simp [infoOf, hc.2])
  | setFrameHidden hd =>
    cases h
    rw [show cellOf (m.setFrameHidden hd) l = cellOf m l from congrFun (cellOf_setFrameHidden m hd) l,
      h₁] at h₂
    simp at h₂
  | memset dst x len => exact (not_created (μ := Mem) (memset_view h).2.2 h₁ h₂).elim
  | memmove dst src len => exact (not_created (μ := Mem) (memmove_view h).2.2 h₁ h₂).elim
  | stacksave c =>
    obtain ⟨x, fr, frs, -, rfl⟩ := stacksave_ok h
    have hc := created_push (m' := saved m x fr frs) rfl rfl h₁ h₂
    exact Or.inr (by simp [infoOf, hc.2])
  | stackrestore tok =>
    obtain ⟨t, F, u, -, rfl, -⟩ := stackrestore_ok (unitAns_eq_ok h)
    exact (not_created (μ := Mem) (fun l => by
      rw [cell?_eq, cell?_eq, show cellOf (restored m _ F u) l = cellOf (m.endAll _) l from rfl,
        cellOf_endAll])
      h₁ h₂).elim
  | escape b =>
    cases h
    exact (not_created (μ := Mem) (fun l => congrArg Option.isSome
      (congrFun (cellOf_modifyMeta m b (f := escOne) fun _ => rfl) l)) h₁ h₂).elim
  | setHidden b hd =>
    cases h
    exact (not_created (μ := Mem) (fun l => congrArg Option.isSome
      (congrFun (cellOf_modifyMeta m b (f := hidOne hd) fun _ => rfl) l)) h₁ h₂).elim
  | setNoModRef bs v =>
    cases h
    exact (not_created (μ := Mem) (fun l => congrArg Option.isSome
      (congrFun (cellOf_setNoModRef m bs v) l)) h₁ h₂).elim
  | poisonRange b x n => exact (not_created (μ := Mem) (poison_view (Or.inl ⟨b, x, n, rfl⟩) h).2.2 h₁ h₂).elim
  | poisonFrom b x => exact (not_created (μ := Mem) (poison_view (Or.inr (Or.inl ⟨b, x, rfl⟩)) h).2.2 h₁ h₂).elim
  | poisonArg n w => exact (not_created (μ := Mem) (poison_view (Or.inr (Or.inr ⟨n, w, rfl⟩)) h).2.2 h₁ h₂).elim
  | allocCopy size align bs c =>
    obtain ⟨x, -, rfl⟩ := allocCopy_ok h
    exact Or.inr (created_pushWrite (contents_size_none hw) h₁ h₂).2
  | calloc k n s c =>
    rcases calloc_ok hw.nonnull h with rfl | ⟨x, rfl⟩
    · exact (not_created (μ := Mem) (fun _ => rfl) h₁ h₂).elim
    · exact Or.inr (created_pushWrite (contents_size_none hw) h₁ h₂).2
  | realloc p n s c => exact Or.inr (realloc_create_covered hw h h₁ h₂)
  | freeCopy w =>
    rcases freeCopy_ok h with rfl | ⟨q, -, -, rfl⟩
    · exact (not_created (μ := Mem) (fun _ => rfl) h₁ h₂).elim
    · exact (not_created (μ := Mem) (fun l => by rw [cell?_eq, cell?_eq, cellOf_setLive]) h₁
        h₂).elim
  | check p n a acc => rw [(withMem_eq_ok h).2, h₁] at h₂; simp at h₂
  | byvalBytes src n a => rw [(withMem_eq_ok h).2, h₁] at h₂; simp at h₂
  | readGlob => cases h; rw [h₁] at h₂; simp at h₂
  | cStr p mx => rw [(withMem_eq_ok h).2, h₁] at h₂; simp at h₂
  | fixedOf b => cases h; rw [h₁] at h₂; simp at h₂
  | liveOf b => cases h; rw [h₁] at h₂; simp at h₂
  | actMark => cases h; rw [h₁] at h₂; simp at h₂
  | initGlobal b t w => exact (not_created (μ := Mem) (initGlobal_view h).2.2 h₁ h₂).elim

theorem cell_live' (m : Mem) (l : BlockId × Nat) (_hw : m.HWf) (h : (cellOf m l).isSome) :
    (infoOf m l.1).isSome := by
  obtain ⟨k, hk, -⟩ := cellOf_isSome.mp h
  simp [infoOf, hk]

/-! ## (6) The global part moves within `GRel` -/

theorem step_glob_rel {β : Type} (o : Op β) (m m' : Mem) (v : β) (hw : m.HWf)
    (h : MemInst.run o m = .ok (v, m')) : MemInst.GRel (globOf m) (globOf m') := by
  cases o with
  | load sp t p a => rw [(withMem_eq_ok h).2]; exact GRel.refl _
  | rmw t p a f =>
    rcases Mem.rmw_mem (show m.rmw t p a f = .ok (v, m') from h) with rfl | ⟨x, hs'⟩
    · exact GRel.refl _
    · obtain ⟨q, k, rfl, -, -, -, rfl⟩ := Mem.store_eq_ok hs'
      exact GRel.refl _
  | store sp t p v' a =>
    obtain ⟨q, k, rfl, -, -, -, rfl⟩ := Mem.store_eq_ok (Mem.storeVia_ok (unitAns_eq_ok h))
    exact GRel.refl _
  | alloca size align d c =>
    obtain ⟨fr, frs, x, hf, -, -, -, rfl⟩ := Mem.alloca_eq_ok h
    exact grel_push rfl rfl fun b hb ho => not_owned_cons hf rfl hb ho
  | malloc fam size align s c =>
    rcases malloc_ok h with rfl | ⟨x, rfl⟩
    · exact GRel.refl _
    · exact grel_push rfl rfl fun _ _ h => h
  | free fam p =>
    rcases free_ok (unitAns_eq_ok h) with rfl | ⟨q, k, -, -, -, rfl⟩
    · exact GRel.refl _
    · exact grel_setLive _ _ _
  | lifetime start p =>
    rcases lifetime_ok (unitAns_eq_ok h) with rfl | ⟨q, k, rfl, -, rfl⟩
    · exact GRel.refl _
    · rw [globOf_lifeStep]; exact grel_setLive _ _ _
  | memcpy dst src len =>
    rcases memcpy_ok (unitAns_eq_ok h) with rfl | ⟨d, s, ks, kd, rfl, rfl, -, -, -, rfl⟩
    · exact GRel.refl _
    · exact GRel.refl _
  | charge B n => obtain rfl := charge_ok (unitAns_eq_ok h); exact grel_charged m n
  | pushFrame => cases h; exact grel_pushFrame m
  | popFrame =>
    obtain ⟨fr, frs, hf, rfl⟩ := popFrame_ok (unitAns_eq_ok h)
    exact grel_popped m hf
  | alloc size align kind live c u lb =>
    obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok h
    exact grel_push rfl rfl fun _ _ h => h
  | setFrameHidden hd => cases h; exact grel_setFrameHidden m hd
  | memset dst x len => rw [(memset_view h).2.1]; exact GRel.refl _
  | memmove dst src len => rw [(memmove_view h).2.1]; exact GRel.refl _
  | stacksave c =>
    obtain ⟨x, fr, frs, hf, rfl⟩ := stacksave_ok h
    exact grel_push rfl rfl fun b hb ho => not_owned_cons hf rfl hb ho
  | stackrestore tok =>
    obtain ⟨t, F, u, -, rfl, hF⟩ := stackrestore_ok (unitAns_eq_ok h)
    exact grel_restored m _ u hF
  | escape b => cases h; exact grel_modifyMeta m b (f := escOne) (fun _ => rfl) (fun _ _ => rfl)
  | setHidden b hd => cases h; exact grel_modifyMeta m b (f := hidOne hd) (fun _ => rfl) (fun _ h => h)
  | setNoModRef bs v => cases h; exact grel_setNoModRef m bs v
  | poisonRange b x n => rw [(poison_view (Or.inl ⟨b, x, n, rfl⟩) h).2.1]; exact GRel.refl _
  | poisonFrom b x => rw [(poison_view (Or.inr (Or.inl ⟨b, x, rfl⟩)) h).2.1]; exact GRel.refl _
  | poisonArg n w => rw [(poison_view (Or.inr (Or.inr ⟨n, w, rfl⟩)) h).2.1]; exact GRel.refl _
  | allocCopy size align bs c =>
    obtain ⟨x, -, rfl⟩ := allocCopy_ok h
    exact grel_push rfl rfl fun _ _ h => h
  | calloc k n s c =>
    rcases calloc_ok hw.nonnull h with rfl | ⟨x, rfl⟩
    · exact GRel.refl _
    · exact grel_push rfl rfl fun _ _ h => h
  | realloc p n s c => exact realloc_glob_rel h
  | freeCopy w =>
    rcases freeCopy_ok h with rfl | ⟨q, -, -, rfl⟩
    · exact GRel.refl _
    · exact grel_setLive _ _ _
  | check p n a acc => rw [(withMem_eq_ok h).2]; exact GRel.refl _
  | byvalBytes src n a => rw [(withMem_eq_ok h).2]; exact GRel.refl _
  | readGlob => cases h; exact GRel.refl _
  | cStr p mx => rw [(withMem_eq_ok h).2]; exact GRel.refl _
  | fixedOf b => cases h; exact GRel.refl _
  | liveOf b => cases h; exact GRel.refl _
  | actMark => cases h; exact GRel.refl _
  | initGlobal b t w => rw [(initGlobal_view h).2.1]; exact GRel.refl _

/-! ## (7) Read determinism -/

/-- **(7) `readDet`**, errors included. -/
theorem step_readDet {β : Type} (o : Op β) (m₁ m₂ : Mem) (hw₁ : m₁.HWf) (hw₂ : m₂.HWf)
    (hg : globOf m₁ = globOf m₂)
    (hr : ∀ l, (MemInst.fp o m₁).reads l → cellOf m₁ l = cellOf m₂ l)
    (hrr : ∀ b, (MemInst.fp o m₁).rrecs b → infoOf m₁ b = infoOf m₂ b) :
    MemInst.fp o m₂ = MemInst.fp o m₁ ∧ OutcomeAgree (μ := Mem) (MemInst.fp o m₁) m₁ m₂ (MemInst.run o m₁) (MemInst.run o m₂) := by
  refine ⟨by simp only [MemInst.fp, hg], ?_⟩
  cases o with
  | load sp t p a =>
    show OutcomeAgree _ m₁ m₂ (withMem m₁ (m₁.loadViaU sp t p a)) (withMem m₂ (m₂.loadViaU sp t p a))
    have hl : m₁.loadViaU sp t p a = m₂.loadViaU sp t p a := by
      rw [Mem.loadViaU_eq, Mem.loadViaU_eq]
      cases p with
      | val q =>
        have hk : m₁.meta? q.blk = m₂.meta? q.blk := meta?_eq_of_glob' hg fun hs =>
          hrr q.blk (And.intro rfl ((hasBlock_glob m₁ q.blk).mpr hs))
        rw [Mem.spaceCheck_congr hk.symm,
          loadU_congr hg hk fun l hl hs => hr l (And.intro hl ((inBlock_glob m₁ l).mpr hs))]
      | noprov x => rfl
      | poison => rfl
    rw [hl]
    exact agree_withMem hg (fun _ h => by cases p <;> exact h) (fun _ h => by cases p <;> exact h) _
  | store sp t p v a =>
    show OutcomeAgree _ m₁ m₂ (unitAns (m₁.storeVia sp t p v a)) (unitAns (m₂.storeVia sp t p v a))
    rw [Mem.storeVia_eq, Mem.storeVia_eq]
    cases p with
    | val q =>
      have hk : m₁.meta? q.blk = m₂.meta? q.blk := meta?_eq_of_glob' hg fun hs =>
        hrr q.blk (And.intro rfl ((hasBlock_glob m₁ q.blk).mpr hs))
      rw [Mem.spaceCheck_congr (sp := sp) hk.symm]
      cases m₁.spaceCheck sp (.val q) with
      | error e => exact rfl
      | ok u =>
      simp only [bind, Except.bind]
      rcases store_congr (t := t) (v := v) (a := a) hk with ⟨e, h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₁, h₂]; exact rfl
      · rw [h₁, h₂]
        exact ⟨rfl, effect_write hg _ _ _ (fun l hl => by rw [length_encode]; exact hl.1)
          (fun _ h => h)⟩
    | noprov x =>
      simp only [Mem.spaceCheck]
      split <;> exact rfl
    | poison => exact rfl
  | rmw t p a f =>
    show OutcomeAgree _ m₁ m₂ (m₁.rmw t p a f) (m₂.rmw t p a f)
    cases p with
    | val q =>
      have hk : m₁.meta? q.blk = m₂.meta? q.blk := meta?_eq_of_glob' hg fun hs =>
        hrr q.blk (And.intro rfl ((hasBlock_glob m₁ q.blk).mpr hs))
      rcases rmw_congr (t := t) (a := a) (f := f) hg hk
          (fun l hl hs => hr l (And.intro hl ((inBlock_glob m₁ l).mpr hs))) with
        ⟨e, h₁, h₂⟩ | ⟨r, h₁, h₂⟩ | ⟨r, x, h₁, h₂⟩
      · rw [h₁, h₂]; exact rfl
      · rw [h₁, h₂]
        exact ⟨rfl, EffectAgree.of_id hg (fun l hl => hr l hl) (fun _ h => h.elim)⟩
      · rw [h₁, h₂]
        exact ⟨rfl, effect_write hg _ _ _ (fun l hl => by rw [length_encode]; exact hl.1)
          (fun _ h => h)⟩
    | noprov x => exact rfl
    | poison => exact rfl
  | alloca size align d c =>
    show OutcomeAgree _ m₁ m₂ (m₁.alloca size align d c) (m₂.alloca size align d c)
    rcases alloca_congr hg (place_eq_of_glob hg hw₁.placed.marked hw₂.placed.marked) (size := size)
      (align := align) (d := d) (c := c) with
      ⟨e, h₁, h₂⟩ | ⟨x, fr, frs, -, h₁, h₂⟩
    · rw [h₁, h₂]; exact rfl
    · rw [h₁, h₂, ← size_eq_of_glob hg]
      exact ⟨rfl, effect_push hw₁ hw₂ hg rfl rfl rfl rfl
        ⟨rfl, congrArg Glob.used hg, congrArg Glob.peak hg, congrArg Glob.copies hg⟩
        (fun _ h => h) (fun _ h => h)⟩
  | malloc fam size align s c =>
    show OutcomeAgree _ m₁ m₂ (m₁.malloc fam size align s c) (m₂.malloc fam size align s c)
    rcases malloc_congr (place_eq_of_glob hg hw₁.placed.marked hw₂.placed.marked) (fam := fam)
      (size := size) (align := align) (s := s) (c := c) with
      ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨x, h₁, h₂⟩
    · rw [h₁, h₂]; exact rfl
    · rw [h₁, h₂]
      exact ⟨rfl, EffectAgree.of_id hg (fun _ h => h.elim) (fun _ h => h.elim)⟩
    · rw [h₁, h₂, ← size_eq_of_glob hg]
      exact ⟨rfl, effect_push hw₁ hw₂ hg rfl rfl rfl rfl
        ⟨congrArg Glob.frames hg, congrArg Glob.used hg, congrArg Glob.peak hg,
          congrArg Glob.copies hg⟩
        (fun _ h => h) (fun _ h => h)⟩
  | free fam p =>
    show OutcomeAgree _ m₁ m₂ (unitAns (m₁.free fam p)) (unitAns (m₂.free fam p))
    have hk : ∀ q : Ptr, p = .val q → q ≠ Ptr.null → m₁.meta? q.blk = m₂.meta? q.blk := by
      rintro q rfl hq
      refine meta?_eq_of_glob' hg fun hs => hrr q.blk ?_
      rw [fp_free_val hq]
      exact ⟨rfl, (hasBlock_glob m₁ q.blk).mpr hs⟩
    rcases free_congr (fam := fam) hk with ⟨e, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨q, rfl, hq, h₁, h₂⟩
    · rw [h₁, h₂]; exact rfl
    · rw [h₁, h₂]
      exact ⟨rfl, EffectAgree.of_id hg (fun l h => (fp_free_wcells fam p m₁ l h).elim)
        (fun b h => hrr b (fp_free_wrecs h))⟩
    · rw [h₁, h₂]
      refine ⟨rfl, effect_setLive hg (hk q rfl hq) .freed (fp_free_wcells fam _ m₁) ?_⟩
      intro b hb
      rw [fp_free_val hq] at hb
      exact hb.1
  | lifetime start p =>
    show OutcomeAgree _ m₁ m₂ (unitAns (m₁.lifetime start p)) (unitAns (m₂.lifetime start p))
    cases p with
    | poison => exact ⟨rfl, EffectAgree.of_id hg (fun _ h => h.elim) (fun _ h => h.elim)⟩
    | noprov a => exact rfl
    | val q =>
      have hk : m₁.meta? q.blk = m₂.meta? q.blk := meta?_eq_of_glob' hg fun hs =>
        hrr q.blk (And.intro rfl ((hasBlock_glob m₁ q.blk).mpr hs))
      rcases lifetime_congr hg hw₁.placed.marked hw₂.placed.marked (start := start) hk with ⟨e, h₁, h₂⟩ | ⟨k, hk₁, h₁, h₂⟩
      · rw [h₁, h₂]; exact rfl
      · rw [h₁, h₂]
        refine ⟨rfl, effect_lifeStep hg hk₁ hk start ?_ ?_⟩
        · intro l hl
          obtain ⟨hst, hlb, hin⟩ := hl
          exact ⟨hst, hlb, (inBlock_glob m₁ l).mp hin⟩
        · intro b hb
          exact hb.1
  | memcpy dst src len =>
    show OutcomeAgree _ m₁ m₂ (unitAns (m₁.memcpy dst src len)) (unitAns (m₂.memcpy dst src len))
    by_cases hmain : ∃ d s, dst = .val d ∧ src = .val s ∧ len ≠ 0
    · obtain ⟨d, s, rfl, rfl, hl0⟩ := hmain
      have hks : m₁.meta? s.blk = m₂.meta? s.blk := meta?_eq_of_glob' hg fun hs =>
        hrr s.blk (by rw [fp_memcpy_val hl0]; exact And.intro (Or.inl rfl) ((hasBlock_glob m₁ s.blk).mpr hs))
      have hkd : m₁.meta? d.blk = m₂.meta? d.blk := meta?_eq_of_glob' hg fun hs =>
        hrr d.blk (by rw [fp_memcpy_val hl0]; exact And.intro (Or.inr rfl) ((hasBlock_glob m₁ d.blk).mpr hs))
      rcases memcpy_congr hks hkd hl0 (occupied_eq_of_glob hg) with ⟨e, h₁, h₂⟩ | ⟨ks, hck, h₁, h₂⟩
      · rw [h₁, h₂]; exact rfl
      · have hb : m₁.bytesOf ks s len = m₂.bytesOf ks s len := bytesOf_congr hck hks
          fun l hl hs => hr l (by rw [fp_memcpy_val hl0]; exact And.intro hl ((inBlock_glob m₁ l).mpr hs))
        rw [h₁, h₂, ← hb]
        refine ⟨rfl, effect_write hg _ _ _ ?_ ?_⟩
        · intro l hl
          simp only [fp_memcpy_val hl0] at hl
          rw [Mem.Wf.length_bytesOf]
          exact hl.1
        · intro b hb'
          simp only [fp_memcpy_val hl0] at hb'
    · obtain ⟨-, hnw, hnr, hrq⟩ := fp_memcpy_of_not (m := m₁) hmain
      by_cases hl0 : len = 0
      · subst hl0
        rw [memcpy_zero, memcpy_zero]
        exact ⟨rfl, EffectAgree.of_id hg (fun l h => (hnw l h).elim) (fun b h => (hnr b h).elim)⟩
      · have hk : ∀ q, (dst = .val q ∨ src = .val q) → m₁.meta? q.blk = m₂.meta? q.blk :=
          fun q hq => meta?_eq_of_glob' hg fun hs =>
            hrr q.blk (hrq q hl0 hq ((hasBlock_glob m₁ q.blk).mpr hs))
        rw [memcpy_eq_of_meta hmain (fun d hd => hk d (Or.inl hd)) (fun s hs => hk s (Or.inr hs)) hl0 (occupied_eq_of_glob hg)]
        cases h₂ : m₂.memcpy dst src len with
        | error e => exact rfl
        | ok m' =>
          obtain ⟨d, s, rfl, rfl⟩ := Mem.memcpy_ok_val h₂ hl0
          exact absurd ⟨d, s, rfl, rfl, hl0⟩ hmain
  | charge B n =>
    show OutcomeAgree _ m₁ m₂ (unitAns (m₁.charge B n)) (unitAns (m₂.charge B n))
    rcases charge_congr hg B n with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]; exact rfl
    · rw [h₁, h₂]
      exact ⟨rfl, EffectAgree.of_sameView rfl rfl (globOf_charged hg n) (fun _ h => h.elim)
        (fun _ h => h.elim)⟩
  | pushFrame =>
    exact ⟨rfl, EffectAgree.of_sameView rfl rfl (globOf_pushFrame hg) (fun _ h => h.elim)
      (fun _ h => h.elim)⟩
  | popFrame =>
    show OutcomeAgree _ m₁ m₂ (unitAns m₁.popFrame) (unitAns m₂.popFrame)
    rcases popFrame_congr hg with ⟨h₁, h₂⟩ | ⟨fr, frs, hf, h₁, h₂⟩
    · rw [h₁, h₂]; exact rfl
    · rw [h₁, h₂]
      have hk : ∀ b ∈ fr.blks, m₁.meta? b = m₂.meta? b := fun b hb =>
        meta?_eq_of_glob' hg fun hs => hrr b (by
          rw [fp_popFrame hf]; exact ⟨hb, (hasBlock_glob m₁ b).mpr hs⟩)
      refine ⟨rfl, effect_popped hg hk (fun l h => ?_) (fun b h => ?_)⟩
      · rw [fp_popFrame hf] at h; exact h.elim
      · rw [fp_popFrame hf] at h; exact h.1
  | alloc size align kind live c u lb => exact alloc_readDet hw₁ hw₂ hg
  | setFrameHidden hd =>
    exact ⟨rfl, EffectAgree.of_sameView (cellOf_setFrameHidden m₁ hd) (infoOf_setFrameHidden m₁ hd)
      (globOf_setFrameHidden hg hd) (fun _ h => h.elim) (fun _ h => h.elim)⟩
  | memset dst x len => exact memset_readDet hg hrr
  | memmove dst src len => exact memmove_readDet hg hr hrr
  | stacksave c => exact stacksave_readDet hw₁ hw₂ hg
  | stackrestore tok => exact stackrestore_readDet hg hrr
  | escape b =>
    exact ⟨rfl, EffectAgree.of_sameView (cellOf_modifyMeta m₁ b (f := escOne) fun _ => rfl)
      (infoOf_modifyMeta m₁ b (f := escOne) fun _ => rfl)
      (globOf_modifyMeta_congr hg b (f := escOne) fun _ => rfl) (fun _ h => h.elim)
      (fun _ h => h.elim)⟩
  | setHidden b hd =>
    exact ⟨rfl, EffectAgree.of_sameView (cellOf_modifyMeta m₁ b (f := hidOne hd) fun _ => rfl)
      (infoOf_modifyMeta m₁ b (f := hidOne hd) fun _ => rfl)
      (globOf_modifyMeta_congr hg b (f := hidOne hd) fun _ => rfl) (fun _ h => h.elim)
      (fun _ h => h.elim)⟩
  | setNoModRef bs v =>
    exact ⟨rfl, EffectAgree.of_sameView (cellOf_setNoModRef m₁ bs v) (infoOf_setNoModRef m₁ bs v)
      (globOf_setNoModRef_congr hg bs v) (fun _ h => h.elim) (fun _ h => h.elim)⟩
  | poisonRange b x n => exact poison_readDet (Or.inl ⟨b, x, n, rfl⟩) hg hr hrr
  | poisonFrom b x => exact poison_readDet (Or.inr (Or.inl ⟨b, x, rfl⟩)) hg hr hrr
  | poisonArg n w => exact poison_readDet (Or.inr (Or.inr ⟨n, w, rfl⟩)) hg hr hrr
  | allocCopy size align bs c => exact allocCopy_readDet hw₁ hw₂ hg
  | calloc k n s c => exact calloc_readDet hw₁ hw₂ hg
  | realloc p n s c => exact realloc_readDet hw₁ hw₂ hg hr hrr
  | freeCopy w => exact freeCopy_readDet hg hrr
  | check p n a acc => exact check_readDet hg hrr
  | byvalBytes src n a => exact byvalBytes_readDet hg hr hrr
  | readGlob =>
    show OutcomeAgree _ m₁ m₂ (withMem m₁ (.ok (globOf m₁))) (withMem m₂ (.ok (globOf m₂)))
    rw [hg]
    exact agree_withMem hg (fun _ h => h) (fun _ h => h) _
  | cStr p mx => exact cStr_readDet hw₁ hw₂ hg hr hrr
  | fixedOf b =>
    show OutcomeAgree _ m₁ m₂ (withMem m₁ (.ok (m₁.fixedOf b))) (withMem m₂ (.ok (m₂.fixedOf b)))
    rw [fixedOf_eq_of_glob hg]
    exact agree_withMem hg (fun _ h => h) (fun _ h => h) _
  | liveOf b =>
    show OutcomeAgree _ m₁ m₂ (withMem m₁ (.ok (m₁.livenessOf b)))
      (withMem m₂ (.ok (m₂.livenessOf b)))
    have hk : m₁.meta? b = m₂.meta? b := meta?_eq_of_glob' hg fun hs =>
      hrr b ⟨rfl, (hasBlock_glob m₁ b).mpr hs⟩
    rw [show m₁.livenessOf b = m₂.livenessOf b by
      simp only [Mem.livenessOf, Mem.reused, hk, occupied_eq_of_glob hg]]
    exact agree_withMem hg (fun _ h => h) (fun _ h => h) _
  | actMark =>
    show OutcomeAgree _ m₁ m₂ (withMem m₁ (.ok m₁.blocks.size)) (withMem m₂ (.ok m₂.blocks.size))
    rw [size_eq_of_glob hg]
    exact agree_withMem hg (fun _ h => h) (fun _ h => h) _
  | initGlobal b t w => exact initGlobal_readDet hg

/-! ## The instance -/

/-- **LLVM's memory is a lawful generic memory** (the frame laws). `wf_init` is
`Mem.Wf.empty` (`IR/Memory/Wf.lean`). -/
instance instLawful : LawfulMemModel Mem where
  wf_init := Mem.Wf.empty
  wf_run o m m' v hw h := step_wf o m m' v hw h
  unchanged o m m' v l hw h hl hs := step_unchanged o m m' v l hw.toHWf h hl hs
  unchangedRec o m m' v b hw h hb hs := step_unchangedRec o m m' v b hw.toHWf h hb hs
  glob_rel o m m' v hw h := step_glob_rel o m m' v hw.toHWf h
  grel_refl := GRel.refl
  grel_trans _ _ _ := GRel.trans

/-- **Read determinism** for LLVM's memory (`step_readDet`). -/
instance instReadDet : ReadDetMemModel Mem where
  readDet o m₁ m₂ hw₁ hw₂ hg hr hrr := step_readDet o m₁ m₂ hw₁.toHWf hw₂.toHWf hg hr hrr

/-- **Coherence of the view** for LLVM's memory: cells only in allocated blocks (CompCert's
`m_valid`), created only in new blocks. -/
instance instCoherent : CoherentMemModel Mem where
  create_covered o m m' v l hw h h₁ h₂ := step_create_covered o m m' v l hw.toHWf h h₁ h₂
  cell_live m l hw h := cell_live' m l hw.toHWf h


end LLVM2Lean.IR.MemInst
