import LLVM2Lean.IR.Own.StoredInts
import LLVM2Lean.IR.Spec.Float

/-!
# Owned arrays of 64-bit elements, read at `double`

A `load double` is the integer load of its width (`Spec.exec_load_double`, `Mem.load_fp`): the
element's 64 bits reach the next instruction as `.int 64`, which the floating-point steps take
(`IR/Own/Float.lean`). An array of `double`s is therefore an array of 64-bit patterns, owned as
the bytes stored there and read at stride 8 by the width-generic reading of `IR/Own/StoredInts.lean`
(`ReadsInts 64`): data bytes as they are, a pointer fragment as its address byte. Readers only: a
`store double` into an owned array is not here.

- **The step**: `Spec.exec_load_double` tagged `@[lspec_pres]`, so that the walk replaces a
  `load double` by the integer load it is.
- **The rest is `IR/Own/StoredInts.lean`'s, at 64 bits**: the loads of a guarded array at
  alignment 8 (`ltripleL_loadInt64G_ownArr`, `ltripleL_loadInt64G_ownArr_base`), room to an element
  (`ReadInvG.room64`), a read at the array's own pointer passing the policy
  (`ReadInvG.reads_base`), and, from the original's whole-state precondition (`IntArr _ 64 8 8`),
  the stored bytes owned in full with their read guards (`own_storedInts64G_of_intArr`) and read as
  the elements (`readsInts64_of_intArr`), which `llvm_native_leaf` finds through this module's
  closers (kept here, so that an `i32` reader's walk does not try them).
-/

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM LLVM2Lean.IR

attribute [lspec_pres] Spec.exec_load_double

-- a 64-bit array's stored bytes owned with their read guards, and read as its elements, from the
-- array as loads see it (`IntArr _ 64 8 8`) and a non-empty fact (`using`)
macro_rules | `(tactic| llvm_native_leaf) => `(tactic|
  first
  | exact own_storedInts64G_of_intArr ‹_› ‹_› ‹_›
  | exact readsInts64_of_intArr ‹_› ‹_› ‹_›)

end LLVM2Lean.IR.Own
