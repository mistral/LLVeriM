import Equiv.Whole.StartLinkRelCtlArms
import Equiv.Whole.StartLinkIntrPair

/-!
# `Intrinsic.exec` of `memcpy`/`memmove`/`memset` under the renaming (option (4))

The exec half of
`MemCase QIntr`: `intrExecRen_stmt` is the pinned `RRAt` (side invariant `SInv.top`) of the two
`Intrinsic.exec` runs at the evaluated arguments, the linked ones the unlinked ones renamed.
The call-site glue (`fnStep`, `beginCall`, the arguments, S1 and `offZ` from reach, the call
result) is `StartLinkStepMemIntr.memCase_intr`, which consumes this statement.

Premises, all discharged by the glue from `MemCase`'s own premises (no new hypothesis):

* both states on the fast path (`accessFree_pair`) and both memories `Placed`
  (`StartLinkRelPlaced.placedU`/`placedL`);
* no `.noprov` pointer among the accessed arguments (`TopNP`, from `topNPReachU`);
* S1 at the destination and (for a copy) the source (`StartLinkIntrReach.callArg_notDead`);
* for a copy, the source's read cells off `Z` (`ReadOffZ RdIntr`, `offZ_rdIntr`).

Route (for the prover): `copyExec_run_pp` / `memsetExec_run'` / `memsetExec_run_poison` on each
side (`SemCfg` `{}` is `{ bulkLimit := none, fp := _ }`), `copy_sigErr`/`copy_lenErr`/`memset_err`
for the failing shapes (the same error, the state kept), `asPtr`/`asInt` failures alike on both
sides (`renVal` keeps the constructor), then `MemRen.memset_pair`/`memmove_pair`/`memcpy_pair`
and `StRen.setMem` (`zDrop_sub`).
-/

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkIntrExecRen
open Equiv.Whole.StartLinkRelCtlStep (TopNP)
set_option autoImplicit false

/-- **`Intrinsic.exec` of a memory intrinsic under the renaming, pinned** (module docstring). The
arguments are `d s n` and the literal `i1 false`; the linked ones are renamed. A `Prop`. -/
def intrExecRen_stmt : Prop :=
  ∀ (c : Cut) (k : Off) (δ : Nat) (startFn : FnId) (oU oL : Orc) (i : Intrinsic) (fty : FnTy)
    (d s n : Val) (Z : List (BlockId × Nat)) (sU sL : St),
    (i = .memcpy ∨ i = .memmove ∨ i = .memset) →
    StRen c k δ Z startFn sU sL →
    sU.accessFree = true → sL.accessFree = true → sU.mem.Placed → sL.mem.Placed →
    TopNP d → TopNP s →
    (∀ q, d = .ptr (.val q) → PNotDead sU.mem (.val q)) →
    (i ≠ .memset → ∀ q, s = .ptr (.val q) → PNotDead sU.mem (.val q)) →
    (i ≠ .memset → ∀ q w (nb : BitVec w), s = .ptr (.val q) → n = .int w (.val nb) →
      ∀ j < nb.toNat, (q.blk, q.off.toNat + j) ∉ Z) →
    letI : Who := Who.main
    RRAt SInv.top c k δ startFn oU oL (fun v v' => v = .unit ∧ v' = .unit)
      (Intrinsic.exec i [d, s, n, .int 1 (.val 0)] fty {} : M Val)
      (Intrinsic.exec i [renVal c.ren d, renVal c.ren s, renVal c.ren n, .int 1 (.val 0)] fty {})
      Z sU sL

end Equiv.Whole.StartLinkIntrExecRen
