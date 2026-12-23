import Equiv.Whole.StartLinkRoomUFinal
import Equiv.Whole.StartLinkRoomUClosed
import Equiv.Whole.PlainActsStmt

/-!
# the RoomU integration seam

The shapes that `StartLinkPieces.pieces_of` consumes for its `hRoom` and `hMRoom` arguments, built
from the chain's top wiring (`StartLinkRoomUFinal`), with the remaining case Props of
`StartLinkRoomUChain` as hypotheses. Plumbing only; no premise is added.

* `StartLinkStepMem.Hyp` and `StartLinkStepEnv.Hyp` have the same fields but are separate
  structures: `hypMem_of_env` / `hypEnv_of_mem` convert field-wise.
* `accessFree4_chain : AccessFree4`, the chain's `AccessFree4` (`StartLinkRoomUChain.lean:353`), is
  `PlainActs.accessFree4 : AccessFree4_stmt`; the two texts are the same.
* `hRoom_of_parts`: `pieces_of`'s `hRoom`, from `roomU_of_cases` with `accessFree4_chain`.
* `hMRoom_of_parts`: `pieces_of`'s `hMRoom` (under `StartLinkStepEnv.Hyp`), from
  `mallocRoomU_of_parts'` with `accessFree4_chain` and `hypMem_of_env`.

* `hRoom_closed` / `hMRoom_closed`: the same two shapes with every case proved, from the chain's
  `roomU_of_accessFree` / `mallocRoomU_of_accessFree` (`StartLinkRoomUClosed`, chain) at
  `PlainActs.accessFree4`. `StartLinkPieces.pieces_of` uses them as its `hRoom` and `hMRoom`
  arguments.

Axioms: the standard three. No `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUClose

open Equiv.Whole.StartLinkRoomUChain

/-- `StartLinkStepEnv.Hyp` gives `StartLinkStepMem.Hyp` (the same fields). -/
theorem hypMem_of_env {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : StartLinkStepEnv.Hyp p m lm file f args o) :
    StartLinkStepMem.Hyp p m lm file f args o :=
  ⟨h.inF4, h.sp, h.corr, h.run, h.fileOk, h.gep, h.refusal, h.link, h.start, h.lib⟩

/-- `StartLinkStepMem.Hyp` gives `StartLinkStepEnv.Hyp` (the same fields). -/
theorem hypEnv_of_mem {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : StartLinkStepMem.Hyp p m lm file f args o) :
    StartLinkStepEnv.Hyp p m lm file f args o :=
  ⟨h.inF4, h.sp, h.corr, h.run, h.fileOk, h.gep, h.refusal, h.link, h.start, h.lib⟩

/-- **The chain's `AccessFree4`** is `PlainActs.accessFree4` (the statements are verbatim). -/
theorem accessFree4_chain : AccessFree4 := Equiv.Whole.PlainActs.accessFree4

/-- **`pieces_of`'s `hRoom`** from the chain's remaining case Props. -/
theorem hRoom_of_parts (hE : EntryExists4) (h1 : ChainStart4) (h2p : ChainStep2Plain4)
    (h2i : ChainStep2Intr4) (h3 : ChainStep3_4) (h4d : ChainStep4Def4) (h4e : ChainStep4Ext4)
    (h4n : ChainStep4Enter4) (h5 : ChainStep5_4) (h6 : ChainStep6_4) (hC : ChainCover4) :
    ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId)
      (args : M (List Val)) (o : Orc), StartLinkStepMem.Hyp p m lm file f args o →
      GlueF3.ArgcFileOk m file → StartLinkStepMem.RoomU m lm file f args o :=
  roomU_of_cases hE h1 h2p h2i h3 h4d h4e h4n h5 h6 hC accessFree4_chain

/-- **`pieces_of`'s `hMRoom`** from the chain's remaining case Props and the malloc extraction. -/
theorem hMRoom_of_parts (hE : EntryExists4) (h1 : ChainStart4) (h2p : ChainStep2Plain4)
    (h2i : ChainStep2Intr4) (h3 : ChainStep3_4) (h4d : ChainStep4Def4) (h4e : ChainStep4Ext4)
    (h4n : ChainStep4Enter4) (h5 : ChainStep5_4) (h6 : ChainStep6_4) (hC : ChainCover4)
    (hXm : ExtractMalloc4) :
    ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId)
      (args : M (List Val)) (o : Orc), StartLinkStepEnv.Hyp p m lm file f args o →
      GlueF3.ArgcFileOk m file → StartLinkStepEnvMalloc.MallocRoomU m lm file f args o :=
  fun p m lm file f args o hH hA =>
    mallocRoomU_of_parts' hE h1 h2p h2i h3 h4d h4e h4n h5 h6 hC accessFree4_chain hXm p m lm file f
      args o (hypMem_of_env hH) hA

/-- **`pieces_of`'s former `hRoom`, proved** (every chain case and `AccessFree4` plugged in). -/
theorem hRoom_closed :
    ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId)
      (args : M (List Val)) (o : Orc), StartLinkStepMem.Hyp p m lm file f args o →
      GlueF3.ArgcFileOk m file → StartLinkStepMem.RoomU m lm file f args o :=
  fun p m lm file f args o hH hA =>
    roomU_of_accessFree accessFree4_chain p m lm file f args o hH hA

/-- **`pieces_of`'s former `hMRoom`, proved** (under `StartLinkStepEnv.Hyp`, via `hypMem_of_env`). -/
theorem hMRoom_closed :
    ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId)
      (args : M (List Val)) (o : Orc), StartLinkStepEnv.Hyp p m lm file f args o →
      GlueF3.ArgcFileOk m file → StartLinkStepEnvMalloc.MallocRoomU m lm file f args o :=
  fun p m lm file f args o hH hA =>
    mallocRoomU_of_accessFree accessFree4_chain p m lm file f args o (hypMem_of_env hH) hA

end Equiv.Whole.StartLinkRoomUClose
