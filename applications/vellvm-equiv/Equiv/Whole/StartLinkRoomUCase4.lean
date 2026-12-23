import Equiv.Whole.StartLinkRoomUCall
import Equiv.Whole.StartLinkRoomUExt
import Equiv.Whole.StartLinkRoomUEnter

/-!
# case 4 (call)

`chainStep4_4 : ChainStep4_4`: the skeleton's `chainStep4_of_arms` (`StartLinkRoomUChain`) at the
three proved arms: the defined callee (`StartLinkRoomUCall.ChainDef.chainStep4Def4`, with
`callerPush4`), the external callee (`StartLinkRoomUExt.chainStep4Ext4`) and the entry
(`StartLinkRoomUEnter.chainStep4Enter4`).

Axioms: the standard three. No `sorry`.
-/

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUCase4

open Equiv.Whole.StartLinkRoomUChain

/-- **ChainF4 case 4 (call)**, from its three arms. -/
theorem chainStep4_4 : ChainStep4_4 :=
  chainStep4_of_arms StartLinkRoomUCall.ChainDef.chainStep4Def4 StartLinkRoomUExt.chainStep4Ext4
    StartLinkRoomUEnter.chainStep4Enter4

end Equiv.Whole.StartLinkRoomUCase4
