import Equiv.Whole.StartLinkErrnoEnvStep

/-!
# (d3) `envStepSlow_stmt`: the built-in step at restricted rights

Proof of `Step.envStepSlow_stmt` (StartLinkErrnoStep.lean:70): a
built-in's environment step commutes with `withErrno (some q)` from the states with `G q Ni Ne`
when its attributes' uniform `memory(...)` is `a ≠ readwrite`.

Route, by `a`:
* `a ∈ {none, read}`: `Libc.prelude`'s `coversWrites` fails (the four built-ins write
  `inaccessiblemem`), so the prelude never returns: both runs end in the same UB (`cw_prelude`).
* `a = write`: the pushed activation's `mem = write`, so `accessFree` is false on both sides and
  `checkEffect` takes its slow path. Its verdict reads `addrs.errno` only through `errnoAt` of the
  accessed block; a pointer `checkEffect` gets comes from `e.args` (`CallOk.args`), so the block
  is not `q.blk`, and both verdicts are equal (`checkEffectOff_stmt`).

**Status: proved.** `checkEffectOff_stmt` (`CheckEffectOff.checkEffectOff`,
StartLinkErrnoCheckEffectOff.lean); the theorem `envStepSlow : envStepSlow_stmt` is in
StartLinkErrnoEnvStepSlow.lean.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkErrno.StepSlow
set_option autoImplicit false
open Equiv.Whole.StateMapComm Equiv.Whole.StartLinkErrno.Leaves Equiv.Whole.StartLinkErrno.Step

/-- The guard of the slow path: no `errno` object yet (the unpatched side) and the slow path
(`accessFree = false`: then the `withErrno (some q)` side is slow too). -/
def SG (t : St) : Prop := t.addrs.errno = none ∧ t.accessFree = false

/-- **`checkEffect` off the `errno` block, on the slow path**: through a pointer whose
block is not `q.blk`, `checkEffect` commutes with `withErrno (some q)` from `SG`. (`puts`' `cStr`
is the only `checkEffect` of the four built-ins, and nothing after it reads `addrs.errno`, so no
post-condition is asked.) -/
def checkEffectOff_stmt : Prop :=
  ∀ [Who] (q : Ptr) (o : Orc) (p : Ptr) (n : Nat) (w d : Bool), p.blk ≠ q.blk →
    CE q o SG (checkEffect (.val p) n w d : M (List Nat))

end Equiv.Whole.StartLinkErrno.StepSlow
