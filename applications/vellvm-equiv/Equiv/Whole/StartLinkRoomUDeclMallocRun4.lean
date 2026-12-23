import Equiv.Whole.StartLinkRoomUDeclMallocPin
import Equiv.Whole.StartLinkRoomUDeclMallocTieProof

/-!
# case 6: `MallocRunPin4`, unconditional

`mallocRunPin4 : MallocRunPin4` is `mallocRunPin4_of` (`StartLinkRoomUDeclMallocPin`) at
`mallocTie4` (`StartLinkRoomUDeclMallocTieProof`). `declResumeArm4_malloc_of` consumes it.

Axioms: the standard three. No `sorry`.
-/

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUDecl

/-- **`MallocRunPin4`, proved.** -/
theorem mallocRunPin4 : MallocRunPin4 := mallocRunPin4_of mallocTie4

end Equiv.Whole.StartLinkRoomUDecl
