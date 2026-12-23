import Equiv.Whole.UBFreeF4VecPadOnlyStmts

/-!
# `AidFresh` (route notes)

`AidFresh` (`UBFreeF4VecPadOnlyStmts`), consumed through `FreshCtx` by
`walkStep4XE_ctx`: at a walk position `x`, every aid a `VStep4` from `x` logs, and
`next_provenance` of `x`'s counter, is fresh for any `V` contained in `x`'s log: not in `V`, not in
any local of any frame, not in any global. It is proved at the walk invariant, not from `Reach4`
alone (`aidFresh_of_inv`, `freshCtx_of_inv` in `UBFreeF4AidFreshInv`).

Route (proved; files `UBFreeF4AidFreshLog/Top/Callers/Globals/Inv`):
1. a `VStep4` changes the log only at `next_provenance x.st.1.state_provenance` (an `alloca`:
   `RunHypF3Align.logAfter_cases`; a `malloc`: `logAfterLib`; every other step keeps the log);
2. along the walk invariant, every logged aid and every aid in a local of a frame or a global is at most the
   counter, which only grows;
3. `next_provenance` is above the counter, and `V` is inside the log.

`hV` is weaker than `VecPadOnly (lower p) V x` (whose first field puts every `V` aid in the log),
so the assembly passes it from `VecPadOnly`.
-/

namespace Equiv.Whole.UBFreeF4AidFresh

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.UBFreeF4VecPadOnly (AidFresh)

set_option autoImplicit false

/-! `aidFresh_of_inv` (`UBFreeF4AidFreshInv`) is the walk-invariant form; the lock layer carries
`FreshInv` (`CallersMapped ∧ GlobalsBound`) in its threaded invariant `J` and supplies `FreshCtx`
pointwise from it. -/

end Equiv.Whole.UBFreeF4AidFresh
