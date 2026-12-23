import Equiv.Whole.StartLinkRoomUDeclMalloc
import Equiv.Whole.StartLinkRoomUDeclMallocRun4

/-!
# Case 6: the `malloc` arm

`declResumeArm4_malloc : DeclResumeArm4 fun b => b = .malloc` is
`declResumeArm4_malloc_of` (`StartLinkRoomUDeclMalloc`) at `mallocRunPin4`
(`StartLinkRoomUDeclMallocRun4`), the `hMa` input of
`StartLinkRoomUCase6Close.chainStep6_4_of_heap`.

Axioms: the standard three. No `sorry`.
-/

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUDecl

/-- **The `malloc` arm of case 6, proved.** -/
theorem declResumeArm4_malloc : DeclResumeArm4 fun b => b = .malloc :=
  declResumeArm4_malloc_of mallocRunPin4

end Equiv.Whole.StartLinkRoomUDecl
