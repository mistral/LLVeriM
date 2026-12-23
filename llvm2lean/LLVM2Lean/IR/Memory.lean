import LLVM2Lean.IR.Memory.DataLayout
import LLVM2Lean.IR.Memory.Byte
import LLVM2Lean.IR.Memory.Encode
import LLVM2Lean.IR.Memory.DecodeTy
import LLVM2Lean.IR.Memory.Layout
import LLVM2Lean.IR.Memory.Mem
import LLVM2Lean.IR.Memory.Laws
import LLVM2Lean.IR.Memory.Space
import LLVM2Lean.IR.Memory.Wf
import LLVM2Lean.IR.Memory.Budget
import LLVM2Lean.IR.Memory.Addr
import LLVM2Lean.IR.Memory.Room
import LLVM2Lean.IR.Memory.CStr
import LLVM2Lean.IR.Memory.Atomic

/-!
# The LLVM memory model (docs: memory, "Blocks")

* `Memory.DataLayout`: the x86-64 Linux layout (sizes, alignments, struct offsets).
* `Memory.Byte`: bytes with per-bit poison and pointer fragments.
* `Memory.Encode`: `encode`/`decode` between values and bytes.
* `Memory.DecodeTy`: what `decode` returns has the decoded type (`decode_hasTy`).
* `Memory.Layout`: the decoder of a new block's address (docs: pointers, "Block addresses as
  internal choices"): `Admissible`, `decode_spec`, `decode_complete`, `decode_eq_none`.
* `Memory.Mem`: the memory state, frames, and the operations (`load`, `store`, `alloca`, `free`,
  `lifetime`, `memcpy`, …), each `Mem → … → Except Outcome _`; every allocation takes the oracle's
  answer for its address.
* `Memory.Laws`: the frame laws (load after store, disjoint stores, freshness, `popFrame`, `free`,
  lifetime, `memcpy`).
* `Memory.Space`: address spaces (docs: modules and global values, "addrspacecast and accesses
  through a space"): `addrspacecast` (`Mem.castAS`), the accesses through a space (`Mem.loadVia`,
  `Mem.storeVia`, defined in `Memory.Mem`), their laws, and the x86-64 collapse of the accesses
  (`x86_loadVia`, `x86_storeVia`; the module-level half, `Module.x86_access` and `Module.x86_cast`,
  is in `Syntax.Sound`).
* `Memory.Wf`: the invariant `Mem.Wf` and the operations that preserve it.
* `Memory.Budget`: the stack budget (`SemCfg`, `Mem.charge`) and budget equivalence
  (`budget_sound`, `budget_complete`, `unbounded_no_overflow`).
* `Memory.CStr`: the read of a C string (`Mem.readCStr`), one `i8` load per byte up to the NUL.
* `Memory.Atomic`: a read-modify-write as one operation (`Mem.rmw`, docs: memory access and
  addressing operations, "cmpxchg and atomicrmw").
* `Memory.Addr`: what a proof can use about addresses (`sub_same_block`, `lt_same_block`,
  `aligned_addr`, `eq_distinct_alive`, `cmp_both_outcomes`).
* `Memory.Room`: room for a new block: few and small alive blocks (`Mem.AliveWithin`) leave an
  admissible address for a small new one, whatever the layout (`Layout.exists_admissible`), so
  `alloc` and `alloca` do not end in `oom` (`Mem.alloca_ok_of_aliveWithin`).
-/
