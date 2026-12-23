import FVM.Core.Memory.Integration

/-!
# Tests of `FVM.Core.Memory.Integration`

The theorems are the core's (`FVM.Memory.alloc_then_use_guarded`, `FVM.Memory.alloc_then_use`);
the tests name them there. The core's toy instances of the memory rules are in
`FVM/Tests/Core/Memory/Prog.lean` and `ProgBare.lean`.
-/

namespace FVM.Tests.Core.Memory.Integration

open FVM.Memory (alloc_then_use_guarded alloc_then_use)

end FVM.Tests.Core.Memory.Integration
