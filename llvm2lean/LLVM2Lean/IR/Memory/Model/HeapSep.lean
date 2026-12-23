import FVM.Core.Memory.Bridge
import LLVM2Lean.IR.Memory.Model.HeapThread

/-!
# Guarded locality over the heap, for the plain operations

A plain operation over the heap (`Model.Heap`) runs as the instance over `Mem` does on the heap
put on the empty stack, where `Mem.Wf` is the heap invariant (`hj_empty`), and its result stays on
the empty stack (`stackFree`). So its guarded locality transfers from the instance over `Mem`
(`LocalG.heap`): the guard and the move of the global part read the heap's global part on the
empty stack (`HGlob.toGlob`), the owned parts are the same (the heap's cells and records are the
memory's). This gives the separation-logic rules of `IR/Memory/Model/Sep.lean` and `SepBulk.lean`
(`store_localG`, `load_localG`, `free_localG`, `memset_localG`, `memmove_localG`, …) over the heap.
A threaded operation's `LocalG` at the instance over `Mem` assumes `Mem.Wf`, the joint invariant
included, which the heap's guard cannot state: it is not transferred here.
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory MemModel

/-- The global part of a memory made of a heap with global part `g` and the stack `k`. -/
def HGlob.toGlob (g : HGlob) (k : Stack) : Glob := ⟨g.blocks, k.frames, k.used, k.peak, k.copies⟩

theorem globOf_eq_toGlob (m : Mem) : globOf m = (hglobOf m.heap).toGlob m.stack := rfl

/-- A plain operation's result on the heap put on the empty stack is on the empty stack. -/
theorem run_plain_empty {β : Type} {o : Op β} (hsf : StackFree o) {h : Heap} {v : β} {m : Mem}
    (hr : MemInst.run o (h.toMem {}) = .ok (v, m)) : m = m.heap.toMem {} := by
  have e := hsf {} (h.toMem {})
  rw [show onStk {} (h.toMem {}) = h.toMem {} from rfl, hr] at e
  simp only [mapStk, Except.map, Except.ok.injEq, Prod.mk.injEq] at e
  exact e.2

/-- **Guarded locality of a plain operation over the heap**, from the instance over `Mem`. -/
theorem LocalG.heap {β : Type} {ho : HOp β} {o : Op β} (hl : ho.low = .plain {} o)
    (hsf : StackFree o) {G : Glob → Prop} {pre : MProp BlockId (BlockId × Nat) (Option Byte) Live}
    {post : β → MProp BlockId (BlockId × Nat) (Option Byte) Live}
    {G' : β → Glob → Glob → Prop} {fails : Outcome → Prop}
    (hloc : LocalG Mem o G pre post G' fails) :
    LocalG Heap ho (fun g => G (g.toGlob {})) pre post
      (fun v g g' => G' v (g.toGlob {}) (g'.toGlob {})) fails := by
  intro h b c hw hG hj hp
  have hloc' := hloc (h.toMem {}) b c (wf_toMem_iff.mpr ⟨hw, hj_empty h⟩) hG hj hp
  rw [show MemModel.run (μ := Mem) o (h.toMem {}) = MemInst.run o (h.toMem {}) from rfl] at hloc'
  have hrun : MemModel.run (μ := Heap) ho h = (Low.plain {} o).run Mem.split h := by
    show ho.low.run Mem.split h = _
    rw [hl]
  rw [hrun, lowRun_eq]
  dsimp only [Low.plain]
  revert hloc'
  cases hr : MemInst.run o (h.toMem {}) with
  | error e => exact id
  | ok r =>
    obtain ⟨v, m⟩ := r
    have hm := run_plain_empty hsf hr
    intro hloc'
    obtain ⟨hG', b', hpost, hj'⟩ := hloc'
    rw [hm] at hG' hj'
    exact ⟨hG', b', hpost, hj'⟩

end LLVM2Lean.IR.MemInst
