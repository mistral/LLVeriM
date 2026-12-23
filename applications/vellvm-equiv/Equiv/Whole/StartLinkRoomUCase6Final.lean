import Equiv.Whole.StartLinkRoomUCase6Close
import Equiv.Whole.StartLinkRoomUDeclMallocArm
import Equiv.Whole.StartLinkRoomUDeclFreeArm

/-!
# Case 6: the close

`chainStep6_4 : ChainStep6_4`, case 6 of `ChainF4`: `chainStep6_4_of_heap`
(`StartLinkRoomUCase6Close`) at the two heap arms,

* `malloc`: `declResumeArm4_malloc` (`StartLinkRoomUDeclMallocArm`, i.e.
  `declResumeArm4_malloc_of mallocRunPin4`);
* `free`: `declResumeArm4_free` (`StartLinkRoomUDeclFreeArm`).

Axioms: the standard three. No `sorry`.
-/

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUCase6

open Equiv.Whole.StartLinkRoomUChain (ChainStep6_4)
open Equiv.Whole.StartLinkRoomUDecl (declResumeArm4_malloc declResumeArm4_free)

/-- **Case 6 of `ChainF4`** (env frames and decl calls), closed. -/
theorem chainStep6_4 : ChainStep6_4 :=
  chainStep6_4_of_heap declResumeArm4_malloc declResumeArm4_free

end Equiv.Whole.StartLinkRoomUCase6
