import Equiv.Whole.StartLinkRoomUCase6Chain
import Equiv.Whole.StartLinkRoomUCase6Puts
import Equiv.Whole.StartLinkRoomUCase6Putchar

/-!
# Case 6: the combination

Case 6 of `ChainF4` (`ChainStep6_4`) with only the two heap-builtin arms left open:

* `declResumeArm4_putsPutchar`: the puts/putchar arm, `declResumeArm4_puts_of putsSite_core4
  putcharSite_core4` (proved).
* `declResumeArm4_heap_of hMa hFr`: the malloc/free arm from the `malloc` arm and the
  `free` arm, by `declResumeArm4_or`.
* `chainStep6_4_of_heap hMa hFr : ChainStep6_4`: `chainStep6_4_of_arm` at `declResumeArm4_all`.

Case 6 is `chainStep6_4_of_heap declResumeArm4_malloc declResumeArm4_free`.

Axioms: the standard three. No `sorry`.
-/

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUCase6

open Equiv.Whole.StartLinkRoomUChain
open Equiv.Whole.StartLinkRoomUDecl (DeclResumeArm4 declResumeArm4_or declResumeArm4_all
  declResumeArm4_puts_of putsSite_core4 putcharSite_core4)

/-- **The puts/putchar arm** (proved): the two site cores. -/
theorem declResumeArm4_putsPutchar : DeclResumeArm4 fun b => b = .puts ∨ b = .putchar :=
  declResumeArm4_puts_of putsSite_core4 putcharSite_core4

/-- **The malloc/free arm** from its two halves (`declResumeArm4_or`). -/
theorem declResumeArm4_heap_of (hMa : DeclResumeArm4 fun b => b = .malloc)
    (hFr : DeclResumeArm4 fun b => b = .free) :
    DeclResumeArm4 fun b => b = .malloc ∨ b = .free :=
  declResumeArm4_or hMa hFr

/-- **Case 6 of `ChainF4` from the two heap arms** (the puts/putchar arm is proved). -/
theorem chainStep6_4_of_heap (hMa : DeclResumeArm4 fun b => b = .malloc)
    (hFr : DeclResumeArm4 fun b => b = .free) : ChainStep6_4 :=
  chainStep6_4_of_arm (declResumeArm4_all declResumeArm4_putsPutchar (declResumeArm4_heap_of hMa hFr))

end Equiv.Whole.StartLinkRoomUCase6
