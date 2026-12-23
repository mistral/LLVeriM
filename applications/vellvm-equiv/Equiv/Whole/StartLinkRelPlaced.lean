import Equiv.Whole.StartLinkRel
import Equiv.Whole.StartLinkLinkedWf
import Equiv.Whole.StartLinkLinkedShape
import Equiv.Whole.UBFreeOracleIndepAAux
import Equiv.Whole.UBFreeOracleIndepAStack
import Equiv.Whole.StartLinkStartOps

/-!
# Per-side `Mem.Placed` along the two runs

**Status: statements; proofs (wrappers). Nothing assumes these statements.**

Under option (4) (address-free `MemRen`) the two runs' addresses are not
paired, so the facts a step's arm needs about addresses (`memcpy`'s no-overlap verdict, the old
`hwm_le`/`mark_le` uses) are taken **per side** from that side's `Mem.Placed` (live blocks pairwise
disjoint, null and base, marks; `Mem.Wf.placed`). These are the invariants that replace `MemRen`'s
dropped `hwm_le`/`mark_le`/`extra_disj` fields; `StepSim`'s docstring cites
them.

* `placedU_stmt`: every reachable unlinked configuration's memory is `Placed` (in the setting
  `UBFreeOracleIndepAReach.InSetting`). Route: `UBFreeOracleIndepAAux.wf_of_reach_F4` with
  `UBFreeOracleIndepAStack.resumeF4_of_reach`, then `Mem.Wf.placed`.
* `placedL_stmt`: every reachable linked configuration's memory is `Placed` (under `InF4`, `CorrP`
  and the link). Route: `StartLinkLinkedShape.linkedWf` (`linkedWf_of_stack` at the proved
  `linkedStack`); unconditional.
* The `.mem` arm then discharges `memcpy_ren`'s `hoU`/`hoL` by `StartLinkRen.hoU_of_placed` /
  `MemRen.hoL_of_placed` at these. `copyOverlapUB`/`checkInlineRanges` (Intrinsic.lean:303/320)
  read `Mem.addrOverlapF`; on their paths the checks are `.ok`, and the same per-side `Placed` gives
  the verdict (an obligation of the `.mem` arm, not a premise here).
* `fileOk_of_startFileOk`: `InSetting`'s `FileOk` follows from
  `StartLink.StartFileOk` (a `startLink_stmt` premise), so `placedU` adds no hypothesis there.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLink (withStart startOf)

namespace Equiv.Whole.StartLinkRel
set_option autoImplicit false

/-- **(g2, unlinked) `Placed` along the unlinked run.** A `Prop`; nothing assumes it. -/
def placedU_stmt : Prop :=
  ∀ (m : Module) (f : FnId) (args : M (List Val)) (o : Orc),
    UBFreeOracleIndepAReach.InSetting m f args o →
    ∀ x : MCfg, ReachL m f args o x → x.2.mem.Placed

/-- **(g2, linked) `Placed` along the linked run.** A `Prop`; nothing assumes it. -/
def placedL_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (o : Orc),
    Equiv.Fragment.InF4 p → Equiv.Corr.CorrP p m → Start.link m = .ok lm →
    ∀ xL : MCfg,
      ReachL lm (Start.startFn lm) (pure []) (withStart (startOf m lm file) o) xL →
      xL.2.mem.Placed

/-! ## The proofs -/

theorem placedU : placedU_stmt := fun m f args o h x hx =>
  (UBFreeOracleIndepAAux.wf_of_reach_F4 UBFreeOracleIndepAStack.resumeF4_of_reach m f args o h x
    hx).placed

theorem placedL : placedL_stmt := fun p m lm file o h1 h2 h3 xL hx =>
  (StartLinkLinkedShape.linkedWf p m lm file o h1 h2 h3 xL hx).placed

/-- `StartFileOk` gives `FileOk` (the setting's file bound): the start limit is `2^21`. -/
theorem fileOk_of_startFileOk (file : String) (h : StartLink.StartFileOk file) : FileOk file := by
  obtain ⟨_, h2⟩ := h; unfold FileOk
  have e := StartLinkStartOps.utf8_length file
  have : LLVM2Lean.IR.Libc.startLimit = 2 ^ 21 := rfl
  omega

end Equiv.Whole.StartLinkRel
