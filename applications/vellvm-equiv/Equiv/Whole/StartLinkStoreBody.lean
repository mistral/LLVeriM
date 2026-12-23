import Equiv.Whole.StartLinkGenericArm
import Equiv.Whole.StartLinkLoadStorePair

/-!
# The `store` arm's body under the renaming: the statements

The store analogue of `StartLinkLoadBody.loadBody_stmt`.
The `store` arm (`MemCase QStore`, StartLinkStepMem) is split:

* **`storeBody_stmt`** (this file): the plain `store` body, `Inst.exec … []` on the
  fast path (`StartLinkGenericArm.RRAt.instBody_store`), is related by `VR c` at a pinned `StRen`
  pair (side invariant `SInv.top`), given S1 (`PNotDead`) at the pointer the operand evaluates
  to. Route: the value operand by `rr_opdEval` (it may be a pointer; it is stored renamed), the
  pointer operand by `rr_opdEval_np`, `rr_asPtr`, `resolveR` is the identity at `.val`/`.poison`,
  `vol = false`, `access_mem`/`memAccess_store`, then `RRAt.memWrite` with `MemRen.storeVia_pair`
  (StartLinkLoadStorePair) and `StRen.setMem` (`zDrop Z ⊆ Z`). A store reads no byte, so there is
  no `ByteReadOk`/`offZ`. Proof: (`StartLinkStoreBodyProof.storeBody`).
* **`RdStore`** (this file): the write site. Its reach-level S1 is proved
  (`StartLinkStoreReach.pNotDead_of_wrStore`, and `wrStore_notDead` under `Hyp`, `ArgcFileOk` and
  `PairEB`): at a reached unlinked configuration the stored-to block is not dead (InvOwn4), as
  `pNotDead_of_rdLoad`.
* **the glue** (`MemCase QStore`, StartLinkStoreArm): from `storeBody_stmt`,
  `stepSim_of_body`, `RRAt.instBody_store`, `accessFree_pair` and `wrStore_notDead`.

`Prop`s; nothing assumes `storeBody_stmt` except the glue, until it is proved. No `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkStoreBody
open Equiv.Whole.StartLinkRelCtlStep (VR TopNP)
set_option autoImplicit false

/-- **`storeBody_stmt`**: at `StRen`-related states (side invariant `SInv.top`, as the glue uses),
F4's plain `store t v p al` (`instL4`: `memTyL t`, `opdL4 v`, `opdL4 p`, not volatile, not atomic,
`sp = {}`) in an environment and its renaming, with no unread bytes (`accessFree`'s fast path), is
related by `VR c`, given: the registers hold no `.noprov` pointer at the top (`hnp`, from
`TopNPReachU_stmt`), both operands' globals are below `c.g` (`opdG`, from `Func.wf`), and the block
of every `.val` pointer the unlinked pointer operand evaluates to at `sU` is not dead (`hND`, S1;
from `pNotDead_of_wrStore` at `RdStore`). F4's operands read no state, so `hND` at `sU` covers the
pointer operand evaluated after the value operand. -/
def storeBody_stmt : Prop :=
  ∀ (c : Cut) (k : Off) (δ : Nat) (startFn : FnId) (oU oL : Orc)
    (fn : Func) (l : Label) (tU tL : Target) (ρ : Env) (t : Ty) (v p : Opd) (al : Nat)
    (Z : List (BlockId × Nat)) (sU sL : St),
    Equiv.Corr.memTyL t = true → Equiv.Corr.opdL4 v = true → Equiv.Corr.opdL4 p = true →
    opdG c.g v = true → opdG c.g p = true →
    (∀ (n : Nat) (w : Val), ρ[n]? = some w → TopNP w) →
    StRen c k δ Z startFn sU sL →
    (∀ (q : Ptr) (l' : List Event) (s1 : St),
      (haveI : Who := Who.main; (p.eval ρ : M Val)).run oU sU =
        .ret l' (.ok (.ptr (.val q)), s1) →
      PNotDead sU.mem (.val q)) →
    letI : Who := Who.main
    RRAt SInv.top c k δ startFn oU oL (VR c)
      (Inst.exec ρ (.store t v p al false none {}) [] ({} : SemCfg).fp
        (Inst.i2pSlice fn l (.store t v p al false none {})) tU : M Val)
      (Inst.exec (ρ.map (renVal c.ren)) (.store t v p al false none {}) [] ({} : SemCfg).fp
        (Inst.i2pSlice fn l (.store t v p al false none {})) tL : M Val) Z sU sL

/-- **The `store` write site**: a function frame at `store t v p …` whose pointer operand
evaluates to `.val q` (at the unlinked oracle and state). The twin of
`StartLinkStepMemProps.RdLoad`; the reach-level S1 (`StartLinkStoreReach.pNotDead_of_wrStore`)
is stated at it. -/
def RdStore (m : Module) (oU : Orc) (xU : MCfg) (q : Ptr) : Prop :=
  ∃ fr st fn b t v pq al vol atm sp l s1, xU.1 = .exec (.fn fr) st ∧
    m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧
    b.insts[fr.pc]? = some (.store t v pq al vol atm sp) ∧
    (haveI : Who := Who.main; pq.eval fr.env).run oU xU.2 = .ret l (.ok (.ptr (.val q)), s1)

end Equiv.Whole.StartLinkStoreBody
