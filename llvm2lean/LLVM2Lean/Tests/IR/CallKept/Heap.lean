import LLVM2Lean.IR.CallKept.Heap
import LLVM2Lean.Tests.IR.CallKept.Logic

/-!
# Tests for `LLVM2Lean.IR.CallKept.Heap`

* **The worked example over the heap** (`store_after_call_heap`): the example of
  `LLVM2Lean/Tests/IR/CallKept/Logic.lean` (`store_after_call`) through the heap lens. The caller owns a
  block's bytes and record and knows the access guard of a pointer into it; it calls an arbitrary
  function, then stores into the block through `heapL` (a plain `HOp` store). The bytes and the record
  cross the call by the frame rule, the access guard by the call rule over the heap
  (`Module.call_rule_heap_accessOK`), and the store's rule is `store_localG` carried to the heap
  (`LocalG.heap`).
* `CallKept` and its split agree on a concrete pair (`callKept_iff`), and the stack facts cross a
  call (`Module.call_rule_heap_frames_ne_nil`).
* **From the sequential logic to the heap** (`LTriple.heapL_of_stL`): a triple through `stL`
  is one through `heapL` with the joint invariant; on `pure`, and on a call whose triple through
  `stL` is known, fed to the call rule over the heap (`Module.call_rule_heap_of_stL`).
-/

namespace LLVM2Lean.Tests.IR.CallKept.Heap

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.CallKept FVM.SemM
  FVM.Memory MemModel MProp

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- **A store into the caller's block after a call, over the heap.** -/
theorem store_after_call_heap {cfg : SemCfg} {m : Module} (c : CallTarget)
    (t : Ty) (r : Ptr) (v : Val) (a : Nat) (ht : t.storable = true) (hv : t.admits v = true)
    (q : Perm) (f : BlockId × Nat → Option Byte) (P Q : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event)
    (hcallee : LTriple heapL (Module.call cfg m c) (fun _ _ _ => P) (fun _ _ _ _ => Q) QE D) :
    LTriple heapL
      (Module.call cfg m c >>= fun _ => memOp heapL id (HOp.store {} t (.val r) v a) : M Unit)
      (fun _ s _ res => (blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full f r.blk q .alive
          ∗ P) res ∧ AccessOK ((hglobOf (heapL.get s)).toGlob {}) r t.storeSize a .write)
      (fun _ _ s _ res => (blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full
          (fun l => (encode t v)[l.2 - r.off.toNat]?) r.blk q .alive ∗ Q) res ∧
        AccessOK ((hglobOf (heapL.get s)).toGlob {}) r t.storeSize a .write)
      (fun e s hi => blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full f r.blk q .alive
          ∗ QE e s hi) D := by
  have hC := Module.call_rule_heap_accessOK (hcallee.frame
    (blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full f r.blk q .alive))
    r t.storeSize a .write
  have hS := (LTriple.memOpF (L := heapL) (ι := id) (QE := fun _ _ _ _ => False) (D := D)
    (LocalG.heap (ho := HOp.store {} t (.val r) v a) rfl (stackFree _ rfl)
      (store_localG t r v a ht hv q f))
    (φ := fun g => AccessOK (g.toGlob {}) r t.storeSize a .write)
    (ψ := fun _ g' => AccessOK (g'.toGlob {}) r t.storeSize a .write)
    (F := fun _ _ _ => True) (fun _ _ _ _ h => h) (fun _ h => h)
    (fun _ _ _ h hg' => by rw [hg']; exact h) (fun _ h => h.elim)).frame Q
  refine LTriple.bind hC fun _ => hS.conseq ?_ ?_ ?_
  · rintro _ _ _ _ ⟨⟨r₁, r₂, hj, hB, hQ⟩, hA⟩
    exact ⟨r₂, r₁, hj.comm, hQ, ⟨hA, trivial⟩, hB⟩
  · rintro _ _ _ _ _ ⟨r₁, r₂, hj, hQ, ⟨hA, -⟩, hB⟩
    exact ⟨⟨r₂, r₁, hj.comm, hB, hQ⟩, hA⟩
  · rintro _ _ _ _ ⟨_, _, _, _, h⟩
    exact h.elim

/-- `alloca`'s guard on the thread's stack crosses any call whose triple through `heapL` is
known. -/
example {cfg : SemCfg} {m : Module} (c : CallTarget) (P : LProp) (Q : Ret → LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event)
    (h : LTriple heapL (Module.call cfg m c) (fun _ _ _ => P) (fun v _ _ _ => Q v) QE D) :
    LTriple heapL (Module.call cfg m c) (fun _ s _ r => P r ∧ (stackL.get s).frames ≠ [])
      (fun v _ s _ r => Q v r ∧ (stackL.get s).frames ≠ []) QE D :=
  Module.call_rule_heap_frames_ne_nil h

/-! ## From `stL` to `heapL` -/

/-- The bridge on the rule for `pure`: through `heapL`, with the joint invariant. -/
example (P : LProp) :
    LTriple heapL (pure () : M Unit) (fun _ s _ r => P r ∧ HJ (heapL.get s) (stackL.get s))
      (fun _ _ s _ r => P r ∧ HJ (heapL.get s) (stackL.get s))
      (fun _ s _ _ => False ∧ HJ (heapL.get s) (stackL.get s)) DivPost.partial :=
  LTriple.heapL_of_stL
    (LTriple.pure (L := stL) (Q := fun _ _ _ _ => P) (QE := fun _ _ _ _ => False) ())

/-- **A triple of the sequential logic feeds the call rule over the heap** (`Module.call_rule_heap_of_stL`):
from a local triple of a call through `stL`, `alloca`'s guard on the thread's stack and the joint
invariant cross the call through `heapL`. -/
example {cfg : SemCfg} {m : Module} (c : CallTarget) (P : LProp) (Q : Ret → LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event)
    (h : LTriple stL (Module.call cfg m c) (fun _ _ _ => P) (fun v _ _ _ => Q v) QE D) :
    LTriple heapL (Module.call cfg m c)
      (fun _ s _ r => (P r ∧ HJ (heapL.get s) (stackL.get s)) ∧ (stackL.get s).frames ≠ [])
      (fun v _ s _ r => (Q v r ∧ HJ (heapL.get s) (stackL.get s)) ∧ (stackL.get s).frames ≠ [])
      (fun e s hi r => QE e s hi r ∧ HJ (heapL.get s) (stackL.get s)) D :=
  Module.call_rule_heap_of_stL callStableH_frames_ne_nil h

/-- A memory with one frame owning one `alloca`. -/
def m₁ : Mem :=
  match Mem.empty.pushFrame.alloca 4 4 false 0 with
  | .ok (_, m) => m
  | .error _ => Mem.empty

/-- `CallKept` from a memory to itself is `CallKeptH` of its split. -/
example : CallKeptH (hglobOf m₁.heap) m₁.stack (hglobOf m₁.heap) m₁.stack :=
  callKept_iff.mp (CallKept.refl _)

end LLVM2Lean.Tests.IR.CallKept.Heap
