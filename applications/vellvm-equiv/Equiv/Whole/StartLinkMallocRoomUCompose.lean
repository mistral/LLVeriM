import Equiv.Whole.StartLinkRoomUChain
import Equiv.Whole.StartLinkMallocRoomU
import Equiv.Whole.StartLinkMallocRoomUProof

/-!
# `MallocRoomU` from the malloc lock pair (steps 2-3 composed)

`mallocRoomU_of_lockPairMallocAt`: the lock pair's `reachL_lockPairMallocAt_stmt`
(`StartLinkRoomUChain`) gives `MallocRoomU` (`StartLinkMallocRoomU.lean:30`) under
`Hyp` and `ArgcFileOk`. It is the `malloc` twin of `StartLinkRoomUChain.roomU_of_lockPairAt`:

1. the lock pair at the reached `malloc` frame, at the same `LibOk` oracle `oU`, gives `Reach4 p F x`,
   Vellvm's `malloc` head at `x`, its evaluated request (`= nb`) and LLVM2Lean's memory related to
   `x.st.1` (`MemRel`, `Wf`, `SizeBound`, `NoCopy`);
2. `MallocBound p` is `RunHypF4 p`'s third conjunct (`FnF4Defs.runHypF4_eq_at`), i.e. `Hyp.run`;
3. `StartLinkMallocRoomUProof.room_of_mallocBound` gives the room for Vellvm's request,
   rewritten to `nb` by the lock pair's request equation.

No new hypothesis. Axioms: the standard three.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkMallocRoomUCompose
set_option autoImplicit false

/-- **`MallocRoomU` from the malloc lock pair**, under RoomU's premises `Hyp` and `ArgcFileOk`. -/
theorem mallocRoomU_of_lockPairMallocAt
    (h : Equiv.Whole.StartLinkRoomUChain.reachL_lockPairMallocAt_stmt) (p : Equiv.Fragment.Prog)
    (m lm : Module) (file : String) (f : FnId) (args : M (List Val)) (o : Orc)
    (hH : Equiv.Whole.StartLinkStepMem.Hyp p m lm file f args o)
    (hA : Equiv.Whole.GlueF3.ArgcFileOk m file) :
    Equiv.Whole.StartLinkStepEnvMalloc.MallocRoomU m lm file f args o := by
  intro oU hL xU e st dc nb hR hx hst hex hdc hbm hargs
  obtain ⟨F, x, μ, t, ex, v, vb, hR4, hh, hev, hvb, hreq, hmem, hw, hsb, hnc⟩ :=
    h p m lm file f args o hH hA oU hL xU e st dc nb hR hx hst hex hdc hbm hargs
  have hmb : Equiv.Whole.GlueF4.MallocBound p := hH.run.2.2.1
  rw [← hreq]
  exact Equiv.Whole.StartLinkMallocRoomUProof.room_of_mallocBound hmb hR4 hh hev hvb μ xU.2.mem
    hmem hw hsb hnc

end Equiv.Whole.StartLinkMallocRoomUCompose
