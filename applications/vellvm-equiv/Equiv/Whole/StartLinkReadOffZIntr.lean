import Equiv.Whole.StartLinkReadOffZ
import Equiv.Whole.StartLinkIntrReach

/-!
# `offZ` at a memory intrinsic's operand (option (4))

`ReadOffZ RdIntr`: no cell `[q.off, q.off + n)` of a reached `memcpy`/`memmove`/`memset` operand is
an exception cell. That is the `hz` of `MemRen.memmove_pair`/`memcpy_pair` (StartLinkIntrPair) at
the source, consumed by the `QIntr` glue. It is
`StartLinkReadOffZ.readOffZ_of_avoid` at `StartLinkIntrReach.rdIntr_avoid`, as `offZ_rdLoad`.

No `sorry`; std-3 axioms.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Whole.StartLinkReadOffZIntr
set_option autoImplicit false

/-- **`offZ` at a memory intrinsic's operand**. -/
theorem offZ_rdIntr : StartLinkByteReadReach.ReadOffZ StartLinkIntrReach.RdIntr :=
  StartLinkReadOffZ.readOffZ_of_avoid fun _ _ _ _ _ _ _ _ _ hC hB hr hd =>
    StartLinkIntrReach.rdIntr_avoid hC hB hr hd

end Equiv.Whole.StartLinkReadOffZIntr
