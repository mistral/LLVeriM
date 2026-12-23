import Equiv.Whole.StartLinkRoomUChain
import Equiv.Whole.StartLinkRoomUExtractAt
import Equiv.Whole.StartLinkMallocRoomUCompose

/-!
# The top wiring of `RoomU` and `MallocRoomU`

Plumbing only, stated against the chain's case Props as hypotheses so that it does not wait on
their proofs. No new premise: the hypotheses are exactly the skeleton's Props
(`StartLinkRoomUChain.lean`), and the conclusions are `RoomU` (`StartLinkStepMem`) and
`MallocRoomU` (`StartLinkMallocRoomU`) under their own premises `Hyp` and `ArgcFileOk`.

* `roomU_of_parts`: `roomU_of_lockPairAt ∘ ExtractAlloca4 ∘ chainF4_of_cases`.
  `roomU_of_parts'` takes case 4 as its three arms (`chainStep4_of_arms`), and
  `roomU_of_cases` discharges `ExtractAlloca4` with the proved `extractAlloca4`.
* `mallocRoomU_of_parts`: `mallocRoomU_of_lockPairMallocAt ∘ ExtractMalloc4 ∘ chainF4_of_cases`
  with the same three variants.

Nothing beyond plumbing is missing: `chainF4_of_cases` gives `ChainStmt4`, the extraction turns it and
`EntryExists4` into the At lock pair, and `roomU_of_lockPairAt` / `mallocRoomU_of_lockPairMallocAt`
consume it with `Hyp` and `ArgcFileOk`.
-/

open LLVM2Lean LLVM2Lean.IR FVM

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUChain

/-- **`RoomU` from the chain's parts** (case 4 as one Prop, extraction as a hypothesis). -/
theorem roomU_of_parts (hE : EntryExists4) (h1 : ChainStart4) (h2p : ChainStep2Plain4)
    (h2i : ChainStep2Intr4) (h3 : ChainStep3_4) (h4 : ChainStep4_4) (h5 : ChainStep5_4)
    (h6 : ChainStep6_4) (hC : ChainCover4) (hAF : AccessFree4) (hX : ExtractAlloca4)
    (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc) (hH : Equiv.Whole.StartLinkStepMem.Hyp p m lm file f args o) (hA : Equiv.Whole.GlueF3.ArgcFileOk m file) :
    Equiv.Whole.StartLinkStepMem.RoomU m lm file f args o :=
  roomU_of_lockPairAt (hX (chainF4_of_cases h1 h2p h2i h3 h4 h5 h6 hC hAF) hE) p m lm file f args o
    hH hA

/-- **`RoomU` from the chain's parts**, case 4 as its three arms. -/
theorem roomU_of_parts' (hE : EntryExists4) (h1 : ChainStart4) (h2p : ChainStep2Plain4)
    (h2i : ChainStep2Intr4) (h3 : ChainStep3_4) (h4d : ChainStep4Def4) (h4e : ChainStep4Ext4)
    (h4n : ChainStep4Enter4) (h5 : ChainStep5_4) (h6 : ChainStep6_4) (hC : ChainCover4)
    (hAF : AccessFree4) (hX : ExtractAlloca4)
    (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc) (hH : Equiv.Whole.StartLinkStepMem.Hyp p m lm file f args o) (hA : Equiv.Whole.GlueF3.ArgcFileOk m file) :
    Equiv.Whole.StartLinkStepMem.RoomU m lm file f args o :=
  roomU_of_parts hE h1 h2p h2i h3 (chainStep4_of_arms h4d h4e h4n) h5 h6 hC hAF hX p m lm file f
    args o hH hA

/-- **`RoomU` from the case Props**, with the proved extraction `extractAlloca4`. -/
theorem roomU_of_cases (hE : EntryExists4) (h1 : ChainStart4) (h2p : ChainStep2Plain4)
    (h2i : ChainStep2Intr4) (h3 : ChainStep3_4) (h4d : ChainStep4Def4) (h4e : ChainStep4Ext4)
    (h4n : ChainStep4Enter4) (h5 : ChainStep5_4) (h6 : ChainStep6_4) (hC : ChainCover4)
    (hAF : AccessFree4)
    (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc) (hH : Equiv.Whole.StartLinkStepMem.Hyp p m lm file f args o) (hA : Equiv.Whole.GlueF3.ArgcFileOk m file) :
    Equiv.Whole.StartLinkStepMem.RoomU m lm file f args o :=
  roomU_of_parts' hE h1 h2p h2i h3 h4d h4e h4n h5 h6 hC hAF extractAlloca4 p m lm file f args o hH
    hA

/-- **`MallocRoomU` from the chain's parts** (case 4 as one Prop, extraction as a hypothesis). -/
theorem mallocRoomU_of_parts (hE : EntryExists4) (h1 : ChainStart4) (h2p : ChainStep2Plain4)
    (h2i : ChainStep2Intr4) (h3 : ChainStep3_4) (h4 : ChainStep4_4) (h5 : ChainStep5_4)
    (h6 : ChainStep6_4) (hC : ChainCover4) (hAF : AccessFree4) (hXm : ExtractMalloc4)
    (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc) (hH : Equiv.Whole.StartLinkStepMem.Hyp p m lm file f args o) (hA : Equiv.Whole.GlueF3.ArgcFileOk m file) :
    Equiv.Whole.StartLinkStepEnvMalloc.MallocRoomU m lm file f args o :=
  Equiv.Whole.StartLinkMallocRoomUCompose.mallocRoomU_of_lockPairMallocAt
    (hXm (chainF4_of_cases h1 h2p h2i h3 h4 h5 h6 hC hAF) hE) p m lm file f args o hH hA

/-- **`MallocRoomU` from the chain's parts**, case 4 as its three arms. -/
theorem mallocRoomU_of_parts' (hE : EntryExists4) (h1 : ChainStart4) (h2p : ChainStep2Plain4)
    (h2i : ChainStep2Intr4) (h3 : ChainStep3_4) (h4d : ChainStep4Def4) (h4e : ChainStep4Ext4)
    (h4n : ChainStep4Enter4) (h5 : ChainStep5_4) (h6 : ChainStep6_4) (hC : ChainCover4)
    (hAF : AccessFree4) (hXm : ExtractMalloc4)
    (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc) (hH : Equiv.Whole.StartLinkStepMem.Hyp p m lm file f args o) (hA : Equiv.Whole.GlueF3.ArgcFileOk m file) :
    Equiv.Whole.StartLinkStepEnvMalloc.MallocRoomU m lm file f args o :=
  mallocRoomU_of_parts hE h1 h2p h2i h3 (chainStep4_of_arms h4d h4e h4n) h5 h6 hC hAF hXm p m lm
    file f args o hH hA

end Equiv.Whole.StartLinkRoomUChain
