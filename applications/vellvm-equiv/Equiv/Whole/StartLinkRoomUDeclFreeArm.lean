import Equiv.Whole.StartLinkRoomUDeclFreeTie

/-!
# RoomU ChainF4 case 6: the `free` decl-resume arm, closed

`declResumeArm4_free : DeclResumeArm4 (· = .free)` (`StartLinkRoomUDecl`), consumed by
`chainStep6_4_of_heap` (`StartLinkRoomUCase6Close`): the walk/repack `declResumeArm4_free_of`
(`StartLinkRoomUDeclFree`) applied to the block-step tie `freeTie4` (`StartLinkRoomUDeclFreeTie`).

Axioms: the standard three. No `sorry`.
-/

namespace Equiv.Whole.StartLinkRoomUDecl

/-- **The `free` arm of RoomU case 6** (the caller's resume after `free` returns). -/
theorem declResumeArm4_free : DeclResumeArm4 (· = .free) :=
  declResumeArm4_free_of freeTie4

end Equiv.Whole.StartLinkRoomUDecl
