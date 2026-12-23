import Equiv.Whole.StartLinkStepMem

/-!
# Step 1: a Vellvm position at every reached unlinked `alloca`

Step 1 of `StartLinkStepMem.RoomU`'s route. `RoomU` (StartLinkStepMem.lean:104)
asks for room at every `alloca` that the unlinked run of `main` reaches at `oU = orcPrime`. Its
discharge has three steps:

1. **This file, `reachL_lockPair_stmt`.** At every such configuration there is a Vellvm `Reach4`
   position `x` at the corresponding `INSTR_Alloca dt anns`, with these facts:
   * the element count is 1 (`AllocaCount … 1`; LLVM2Lean's `cw = 32`, `count = 1`, since F4's
     `allocaAnnD` forbids `num_elements`, `Corr.numElems_none`);
   * `StoreSizeAgree dt t`;
   * the alignment link `declAlign dt anns ≤ B → alignOr t al ≤ B`;
   * LLVM2Lean's memory `xU.2.mem` is related to Vellvm's `x.st.1` by `MemRel μ` at some `μ`,
     with `Mem.Wf`, `SizeBound μ` and `NoCopy`, which are `LiveBound.liveBytes_le`'s inputs.
   It is the converse of `LibOkExactF4Stmt.CurL`/`PinF4` (lock pair → `ReachL`).
2. and 3. **`roomU_of_lockPair`.** `RunHypF4`'s `MemBound4` (`UBFreeF4.runF3On4_iff`)
   refutes `BadBound` at `x` with `n = 1`. That gives `AllocOk`:
   `vlive x.st.1 + Store_size dt ≤ BV` and `declAlign ≤ B`. `liveBytes_le` and
   `allocSize_le_two_mul_storeSize` then give `AllocaRoom`, as in `LiveBound.alloca_ne_oom_of_V`.

The premises are `StartLinkStepMem.Hyp` (the binders of `stepSim_stmt`) and `GlueF3.ArgcFileOk m file`.
`startLink_stmt`, `startLinkCore_stmt` and `e1okLinked_stmt` already take `ArgcFileOk`, so it is
not a new headline premise.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes

namespace Equiv.Whole.StartLinkRoomULock
open Equiv.Whole.StartLinkStepMem (Hyp oU)
open Equiv.Whole.RunHypF3 (FTab VPos AllocaCount declAlign vlive)
set_option autoImplicit false

/-- **The Vellvm position at a reached unlinked `alloca`** (step 1 of `RoomU`'s route): for every
configuration `xU` of the unlinked run of `main` at `oU` (`orcPrime`), stopped at an
`alloca t cw count al sd` of a defined function's block, Vellvm's run of `p` reaches (`Reach4`) a
position `x` at an `INSTR_Alloca dt anns` with:
* a count of 1 on both sides;
* agreeing store sizes;
* the alignment link to `declAlign`;
* LLVM2Lean's memory related to Vellvm's at some `μ`, with the three side invariants
  `liveBytes_le` reads. -/
def reachL_lockPair_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file →
  ∀ (xU : MCfg) (fr : FnFrame) (st : List CallFrame) (fn : Func) (b : Block) (t : Ty) (cw : Nat)
    (count : Opd) (al : Nat) (sd : Bool),
    ReachL m f args (oU m lm file o) xU → xU.1 = .exec (.fn fr) st →
    m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b →
    b.insts[fr.pc]? = some (.alloca t cw count al sd) →
    ∃ (F : FTab) (x : VPos) (μ : Equiv.Bridge.MemMap) (id : raw_id) (dt : dtyp)
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp),
      GlueF4.Reach4 p F x ∧
      x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c ∧
      AllocaCount F anns x.st 1 ∧
      cw = 32 ∧ count = .const (.int 32 1) ∧
      Equiv.Ops.StoreSizeAgree dt t ∧
      ((declAlign dt anns).toNat ≤ Equiv.Ops.PlaceOk.B → IR.alignOr t al ≤ Equiv.Ops.PlaceOk.B) ∧
      Equiv.Bridge.MemRel μ x.st.1 xU.2.mem ∧ xU.2.mem.Wf ∧
      Equiv.Ops.LiveBound.SizeBound μ xU.2.mem ∧ Equiv.Ops.LiveBound.NoCopy xU.2.mem

/-- `LiveBound.VLive` is `RunHypF3.vlive` (the same count of Vellvm's bindings), for step 2. -/
theorem vLive_eq_vlive (σ : Equiv.Bridge.VState) : Equiv.Ops.LiveBound.VLive σ = vlive σ := rfl

end Equiv.Whole.StartLinkRoomULock
