import Equiv.Whole.LibOkExact
import Equiv.Ops.PlaceOk

/-!
# `MallocRoomU`: the room of a reachable unlinked `malloc` (option (4), At form)

The `.env` analogue of `StartLinkStepMem.RoomU`, used by the `malloc` arm of `stepSim_stmt .env`
(`StartLinkStepEnvMalloc`): at every reachable unlinked
`malloc(n)` frame that has not started, the live bytes plus the requested size are at most
`PlaceOk.B`. Then neither side's placement is `oom` (`PlaceOk.malloc_ne_oom` unlinked,
`MemRen.malloc_ne_oom_L` with `ExtraBound` linked).

**At form.** Under option (4) (address-free `MemRen`) the unlinked oracle is not `orcPrime`; the
statement therefore quantifies over every `LibOk` oracle `oU`. `lm` and `o` are kept so the
signature matches `RoomU`'s (the arm states it as `Hyp … → MallocRoomU m lm file f args o`).

See `reachL_lockPairMallocAt_stmt` (`StartLinkRoomUChain.lean`) and
`mallocRoomU_of_lockPair` (the discharge). A `Prop`; nothing is proved here.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkStepEnvMalloc
set_option autoImplicit false
set_option linter.unusedVariables false

/-- **The room of a reachable unlinked `malloc`** (At form: any `LibOk` unlinked oracle): at a
reached `malloc(nb)` frame that has not started and has no exit, `liveBytes + nb ≤ PlaceOk.B`.
Internal; discharged by the `malloc` proof via the lock pair. -/
def MallocRoomU (m lm : Module) (file : String) (f : FnId) (args : M (List Val)) (o : Orc) : Prop :=
  ∀ (oU : Orc), LibOk m file oU →
  ∀ (xU : MCfg) (e : EnvFrame) (st : List CallFrame) (dc : Decl) (nb : BitVec 64),
    ReachL m f args oU xU → xU.1 = .exec (.env e) st →
    e.started = false → e.exit = none →
    m.decls[e.decl]? = some dc → dc.builtin? = some .malloc → e.args = [.int 64 (.val nb)] →
    Equiv.Ops.PlaceOk.liveBytes xU.2.mem + nb.toNat ≤ Equiv.Ops.PlaceOk.B

end Equiv.Whole.StartLinkStepEnvMalloc
