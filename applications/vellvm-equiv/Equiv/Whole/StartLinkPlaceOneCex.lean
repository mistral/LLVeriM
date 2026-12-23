import LLVM2Lean.IR.Memory.Mem

/-!
# The address-1 corner with a positive size

A kernel-checked `Mem` example for the third case of the placement transfer
(`StartLinkXSize.placeOne_pos_stmt`): a new block of **positive size** whose linked placement is
address `1`, from an answer other than `1`.

* Linked memory `mL1`: an extra (4 bytes, align 4, errno-like) at `996`, then a 1-byte block at
  `980` (the image of the unlinked block).
* Unlinked memory `mU1`: the 1-byte block alone at `980`.
* New block: 10 bytes, align 1, answer `0` (`orcOf`'s answer for a linked address `1`).
  - Linked: the floor `981` rounds up to `992`, which overlaps the extra at `996`. The align
    candidate `1` is admissible, so the block lands at **1**.
  - Unlinked: the floor candidate `992` is free, so the block lands at **992**.
* After the allocation the unlinked high-water mark is `1002` and the linked one `1000`: no
  `MemRen` with `hwm_le` relates them, and `MemRen.alloc_ren`'s `hhwm`
  (`992 + 10 ≤ max 1000 (1 + 10)`) fails. If the new block joins `X`, it is an alive `X` block of
  positive size, so `XSize0` fails too.

The renaming `0 ↦ 0`, `1 ↦ 2` with the extra block `1` relates `mU1`'s blocks to `mL1`'s (equal
records, `X = ∅`); the example shows the `Mem`-level step only. Whether a reachable start-link pair
reaches such a pair is the open question; nothing here is a premise of anything. No `sorry`.
-/

namespace Equiv.Whole.StartLinkPlaceOneCex
open LLVM2Lean LLVM2Lean.IR
set_option autoImplicit false

/-- One global allocation at answer `c`; the empty memory on failure (not reached below). -/
def mk (m : Mem) (s a c : Nat) : Mem :=
  ((m.alloc s a .global .alive c).toOption.map (·.2)).getD Mem.empty

/-- The linked memory: the extra at `996`, then the image block at `980`. -/
def mL1 : Mem := mk (mk Mem.empty 4 4 996) 1 1 980
/-- The unlinked memory: the block at `980`. -/
def mU1 : Mem := mk Mem.empty 1 1 980

/-- The records: the unlinked block is the linked block `2` (the extra is block `1`). -/
theorem records :
    (mL1.blocks.toList.map fun k => (k.addr.toNat, k.size)) = [(0, 0), (996, 4), (980, 1)] ∧
    (mU1.blocks.toList.map fun k => (k.addr.toNat, k.size)) = [(0, 0), (980, 1)] ∧
    mL1.meta? 2 = mU1.meta? 1 ∧ mL1.hwm = 1000 ∧ mU1.hwm = 981 := by
  decide +kernel

/-- **The finding**: linked placement `1` at answer `0`, unlinked placement `992` at `orcOf`'s
answer `0`; afterwards the unlinked high-water mark exceeds the linked one. -/
theorem placeOne_pos_cex :
    mL1.place .alive 10 1 0 = some 1 ∧ mU1.place .alive 10 1 0 = some 992 ∧
    (mk mU1 10 1 0).hwm = 1002 ∧ (mk mL1 10 1 0).hwm = 1000 ∧
    ¬ (992 + 10 ≤ max mL1.hwm (1 + 10)) := by
  decide +kernel

end Equiv.Whole.StartLinkPlaceOneCex
