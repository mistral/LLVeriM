import Equiv.Whole.StartLinkRoomUCase6Puts
import Equiv.Whole.StartLinkRoomUCase6Putchar

/-!
# case 6: the `puts ∨ putchar` arm

`declResumeArm4_puts : DeclResumeArm4 fun b => b = .puts ∨ b = .putchar`
(interface `StartLinkRoomUDecl`), from the two site cores `putsSite_core4` and
`putcharSite_core4` through `declResumeArm4_puts_of` (`StartLinkRoomUCase6Site`).
Consumed by `declResumeArm4_all` (its `hP`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.StartLinkRoomUDecl

/-- **Case 6, the `puts`/`putchar` arm.** -/
theorem declResumeArm4_puts : DeclResumeArm4 fun b => b = .puts ∨ b = .putchar :=
  declResumeArm4_puts_of putsSite_core4 putcharSite_core4

end Equiv.Whole.StartLinkRoomUDecl
