import FVM.Tests.Memory.WeakModels.Support

/-!
# The litmus suite: sourceless reads, part 2 of 2

`sbRlx` with every read free to have no source. Sources, conventions and credits as in
`FVM.Tests.Memory.WeakModels.LitmusSync`.
-/

open FVM.Concurrency.Check (Allowed)

namespace FVM.Tests.Memory.WeakModels

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model

-- With every location initialised, the rule for sourceless reads changes no verdict (`mpRA`:
-- `FVM.Tests.Memory.WeakModels.LitmusSync.SourcelessReads0`).
example : Allowed .anyValue rc11 sbRlx [] := allowed (by decide +kernel)

end FVM.Tests.Memory.WeakModels
