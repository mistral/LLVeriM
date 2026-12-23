import Equiv.Whole.StartLinkRoomUStartSetup
import Equiv.Whole.StartLinkRoomUChainStartCallA
import Equiv.Whole.StartLinkRoomUStartFactsB

/-!
# Case 1: `ChainStart4` proved

`chainStart4 : ChainStart4` (`StartLinkRoomUChain` :305), the ChainF4 start case: the chain holds
at `main`'s call after the set-up run, at any `LibOk` oracle. It is the assembly
`chainStart4_of_parts` of the three proved pieces:

* `startSetup4 : StartSetup4` (`StartLinkRoomUStartSetup`);
* `StartCallA4` = `startCallA4_of_parts startFactsA4 callA4OfFacts`
  (`StartLinkRoomUChainStart`, `StartLinkRoomUChainStartCallA`);
* `startCallB4 : StartCallB4` (`StartLinkRoomUStartFactsB`).

Axioms: the standard three. No `sorry`.
-/

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUChain

/-- **Case 1 of `ChainF4`, proved**: `ChainStart4`. -/
theorem chainStart4 : ChainStart4 :=
  chainStart4_of_parts startSetup4 (startCallA4_of_parts startFactsA4 callA4OfFacts) startCallB4

end Equiv.Whole.StartLinkRoomUChain
