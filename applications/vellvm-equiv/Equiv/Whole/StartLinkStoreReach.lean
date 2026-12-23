import Equiv.Whole.StartLinkByteReadReach
import Equiv.Whole.StartLinkStoreBody

/-!
# S1 at a `store` (option (4)): the stored-to block is never dead at a reached state

The `store` twin of `StartLinkByteReadReach.pNotDead_of_rdLoad`: at a reached unlinked
configuration running a `store` whose pointer operand evaluates to `.val q`
(`StartLinkStoreBody.RdStore`), the block of `q` is not dead (`PNotDead`). Route: `InvOwn4`'s
`StOwned` (every register is `VLive`), `keeps_opdEval` (the pointer's block is a register leaf's,
null's or a global's) and `WfReach` (null and the globals live).

* `pNotDead_of_wrStore`: at `ReachL m f args o' x` for any oracle `o'` in the setting, with the
  operand run at any oracle `o''` (Rel-free, unlinked).
* `wrStore_notDead`: the form the glue (`MemCase QStore`) consumes, under `stepSim_stmt`'s binders
  `Hyp`, `startLink_stmt`'s premise (h) `ArgcFileOk`, and `PairEB`. No new premise.

No `sorry`; std-3 axioms.
-/

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAOps (keeps_opdEval VK)
open Equiv.Whole.StartLinkRen (PNotDead)
open Equiv.Whole.StartLinkByteReadReach (invOwn4 wfReach vLive_env pNotDead_of_blkLive
  inSetting_of_hyp)
open Equiv.Whole.UBFreeOracleIndepAFrame (blkLive_of_leaf)
open Equiv.Whole.StartLinkStoreBody (RdStore)

namespace Equiv.Whole.StartLinkStoreReach
set_option autoImplicit false

/-- The pointer operand of a reached F4 `store` is an F4 operand. -/
theorem store_opd {m : Module} (hm : Equiv.Corr.InF4L m) {fr : FnFrame} {fn : Func} {b : Block}
    {t : Ty} {v pq : Opd} {al : Nat} {vol : Bool} {atm : Option Atomic} {sp : AccSpace}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.store t v pq al vol atm sp)) :
    Equiv.Corr.opdL4 pq = true := by
  have hfm : fn ∈ m.funcs := Array.mem_of_getElem? hfn
  have hbm : b ∈ fn.blocks := Array.mem_of_getElem? hb
  have him : Inst.store t v pq al vol atm sp ∈ b.insts := List.mem_of_getElem? hi
  have hL := List.all_eq_true.mp (UBFreeOracleIndepAStepTriv.blockL4_of hm hfm hbm).1 _ him
  simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hL
  exact hL.1.1.1.2

/-- **S1 at a `store`**: the stored-to block is not dead (any oracle `o''` for the operand's
run). -/
theorem pNotDead_of_wrStore {m : Module} {f : FnId} {args : M (List Val)} {o' o'' : Orc}
    (hC : UBFreeOracleIndepAReach.InSetting m f args o') {x : MCfg} (hr : ReachL m f args o' x)
    {q : Ptr} (hd : RdStore m o'' x q) : PNotDead x.2.mem (.val q) := by
  obtain ⟨fr, st, fn, b, t, v, pq, al, vol, atm, sp, l, s1, hx, hfn, hb, hi, hrun⟩ := hd
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hC
  have hp := store_opd hm hfn hb hi
  obtain ⟨p, file, hs, hst, hl⟩ := id hC
  have hI := invOwn4 p m file hs f args hst o' hl x hr
  have hρ := vLive_env hI hx
  obtain ⟨-, h0, hg⟩ := wfReach m f args o' hC x hr
  have hK := @keeps_opdEval Who.main x.2.addrs x.2.mem fr.env
    (fun l v hv => UBFreeOracleIndepAOps.noNoprov_of_vLive (hρ l v hv)) pq hp
  have hv := (hK o'' x.2 l _ s1 rfl rfl hrun).2.2 _ rfl
  rcases UBFreeOracleIndepAOps.VK.leaf hv .ptr with
    ⟨lv, w, q', hw, hq', hb'⟩ | h0' | ⟨g, p', hg', hb'⟩
  · exact pNotDead_of_blkLive (hb' ▸ blkLive_of_leaf (hρ lv w hw) hq')
  · exact pNotDead_of_blkLive (by rw [h0']; exact h0)
  · exact pNotDead_of_blkLive (hb' ▸ hg g p' hg')

/-- **S1 at a `store`, at a reached pair of `stepSim_stmt`'s instance** (the glue's form): under
`Hyp`, `startLink_stmt`'s premise (h) `ArgcFileOk` and `PairEB`, the block of the pointer a
reached `store` writes through is not dead. -/
theorem wrStore_notDead {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : StartLinkStepMem.Hyp p m lm file f args o)
    (hA : GlueF3.ArgcFileOk m file) {xU xL : MCfg}
    (hP : StartLinkStepMem.PairEB m lm file f args o xU xL) {q : Ptr}
    (hd : RdStore m (StartLinkStepMem.oU m lm file o) xU q) : PNotDead xU.2.mem (.val q) :=
  pNotDead_of_wrStore (inSetting_of_hyp h hA) hP.1.1 hd

end Equiv.Whole.StartLinkStoreReach
