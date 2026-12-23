import Equiv.Whole.StartLinkByteReadReach

/-!
# S1 at a memory intrinsic's operands: their blocks are never dead at a reached state

The unlinked S1/S2 at every access site is the `memcpy`/`memmove`/`memset` twin of
`StartLinkByteReadReach.pNotDead_of_rdLoad` and `StartLinkStoreReach.pNotDead_of_wrStore`: at a
reached unlinked configuration running a call of `memcpy`, `memmove` or `memset` one of whose
arguments evaluates to `.val q` (`RdIntr`), the block of `q` is not dead (`PNotDead`). This is the
S1 `MemRen.memset_pair`/`memmove_pair`/`memcpy_pair` (StartLinkIntrPair) take at `dst` and `src`.
Route: `InvOwn4`'s `StOwned` (every register is `VLive`), `keeps_opdEval` (the pointer's block is
a register leaf's, null's or a global's) and `WfReach` (null and the globals live).

* `RdIntr`: the read site (any argument of the call, so `dst` and `src` alike), evaluated at the
  frame's environment and the configuration's state, with the call's length `n` pinned (its third
  argument): `ReadOffZ`'s/`byteReadReach_stmt`'s `Rd` shape.
* `rdIntr_avoid`: the operand's block is not one of the argv blocks (for `offZ`;
  the hz of `memmove_pair`/`memcpy_pair` is `ReadOffZ RdIntr`).
* `pNotDead_of_rdIntr`: at `ReachL m f args o' x` for any oracle `o'` in the setting, with the
  operand run at any oracle `o''` (Rel-free, unlinked).
* `pNotDead_of_callArg` / `callArg_notDead`: the same S1 at any argument of a reached call, with
  no length conjunct (for a glue at a poison length).
* `rdIntr_notDead`: the form the glue (`MemCase QIntr`) consumes, under `stepSim_stmt`'s binders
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
open Equiv.Whole.UBFreeOracleIndepAStepMem (ArgvBlocks)
open Equiv.Whole.UBFreeOracleIndepANoFragIntr (keeps_opdEval_avoid)

namespace Equiv.Whole.StartLinkIntrReach
set_option autoImplicit false

/-- **The memory intrinsic's operand site**: a function frame at a call of `memcpy`, `memmove`
or `memset` one of whose arguments evaluates to `.val q`, with `n` the call's length argument
(`c.args[2]`, the same position for all three) evaluated to an integer (both at the unlinked oracle
and state). The twin of `StartLinkStepMemProps.RdLoad` and `StartLinkStoreBody.RdStore`, at
`byteReadReach_stmt`'s/`ReadOffZ`'s `Rd` shape. -/
def RdIntr (m : Module) (oU : Orc) (xU : MCfg) (q : Ptr) (n : Nat) : Prop :=
  ∃ fr st fn b c x a a2 w nb l s1 l2 s2, xU.1 = .exec (.fn fr) st ∧
    m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧
    b.insts[fr.pc]? = some (.call c) ∧ c.callee = .intrinsic x ∧
    (x = .memcpy ∨ x = .memmove ∨ x = .memset) ∧ a ∈ c.args ∧
    (haveI : Who := Who.main; a.val.eval fr.env).run oU xU.2 = .ret l (.ok (.ptr (.val q)), s1) ∧
    c.args[2]? = some a2 ∧
    (haveI : Who := Who.main; a2.val.eval fr.env).run oU xU.2 =
      .ret l2 (.ok (.int w (.val nb)), s2) ∧
    n = nb.toNat

/-- Every argument of a reached F4 call is an F4 operand, and reads no `argv` local. -/
theorem call_opd {m : Module} (hm : Equiv.Corr.InF4L m) {fr : FnFrame} {fn : Func} {b : Block}
    {c : Call} {a : Arg} (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c)) (ha : a ∈ c.args) :
    Equiv.Corr.opdL4 a.val = true ∧
      ∀ k, ArgvL fn k → Equiv.Corr.opdIsLoc k a.val = false := by
  have hfm : fn ∈ m.funcs := Array.mem_of_getElem? hfn
  have hbm : b ∈ fn.blocks := Array.mem_of_getElem? hb
  have him : Inst.call c ∈ b.insts := List.mem_of_getElem? hi
  have hL := List.all_eq_true.mp (UBFreeOracleIndepAStepTriv.blockL4_of hm hfm hbm).1 _ him
  have hu := instUsesLoc_argv hm (Array.mem_toList_iff.mpr hfm) (Array.mem_toList_iff.mpr hbm) him
  simp only [Equiv.Corr.instL4, Equiv.Corr.callL4, Bool.and_eq_true] at hL
  have hA := List.all_eq_true.mp hL.1.1.1.1.1.1.1.1.1.2 a ha
  simp only [Bool.and_eq_true] at hA
  refine ⟨hA.1.2, fun k hk => ?_⟩
  have h1 := hu k hk
  simp only [Equiv.Corr.instUsesLoc, List.any_eq_false] at h1
  exact Bool.eq_false_iff.mpr (h1 (a.val, a.ty) (by
    simp only [Inst.opdTys, Call.opdTys, List.mem_append, List.mem_map]
    exact Or.inr ⟨a, ha, rfl⟩))

/-- **S1 at a call argument** (any length, any callee): the block a reached F4 call's argument
points into is not dead (any oracle `o''` for the operand's run). The length-free form of
`pNotDead_of_rdIntr`, for a glue that has the operand's run but not a defined length. -/
theorem pNotDead_of_callArg {m : Module} {f : FnId} {args : M (List Val)} {o' o'' : Orc}
    (hC : UBFreeOracleIndepAReach.InSetting m f args o') {x : MCfg} (hr : ReachL m f args o' x)
    {fr : FnFrame} {st : List CallFrame} {fn : Func} {b : Block} {c : Call} {a : Arg}
    {l : List Event} {s1 : St} {q : Ptr} (hx : x.1 = .exec (.fn fr) st)
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c)) (ha : a ∈ c.args)
    (hrun : (haveI : Who := Who.main; a.val.eval fr.env).run o'' x.2 =
      .ret l (.ok (.ptr (.val q)), s1)) : PNotDead x.2.mem (.val q) := by
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hC
  have hp := (call_opd hm hfn hb hi ha).1
  obtain ⟨p, file, hs, hst, hl⟩ := id hC
  have hI := invOwn4 p m file hs f args hst o' hl x hr
  have hρ := vLive_env hI hx
  obtain ⟨-, h0, hg⟩ := wfReach m f args o' hC x hr
  have hK := @keeps_opdEval Who.main x.2.addrs x.2.mem fr.env
    (fun l v hv => UBFreeOracleIndepAOps.noNoprov_of_vLive (hρ l v hv)) a.val hp
  have hv := (hK o'' x.2 l _ s1 rfl rfl hrun).2.2 _ rfl
  rcases UBFreeOracleIndepAOps.VK.leaf hv .ptr with
    ⟨lv, w, q', hw, hq', hb'⟩ | h0' | ⟨g, p', hg', hb'⟩
  · exact pNotDead_of_blkLive (hb' ▸ blkLive_of_leaf (hρ lv w hw) hq')
  · exact pNotDead_of_blkLive (by rw [h0']; exact h0)
  · exact pNotDead_of_blkLive (hb' ▸ hg g p' hg')

/-- **S1 at a memory intrinsic's operand**: the block an argument of a reached `memcpy`,
`memmove` or `memset` points into is not dead (any oracle `o''` for the operand's run). -/
theorem pNotDead_of_rdIntr {m : Module} {f : FnId} {args : M (List Val)} {o' o'' : Orc}
    (hC : UBFreeOracleIndepAReach.InSetting m f args o') {x : MCfg} (hr : ReachL m f args o' x)
    {q : Ptr} {n : Nat} (hd : RdIntr m o'' x q n) : PNotDead x.2.mem (.val q) := by
  obtain ⟨fr, st, fn, b, c, i, a, -, -, -, l, s1, -, -, hx, hfn, hb, hi, -, -, ha, hrun, -⟩ :=
    hd
  exact pNotDead_of_callArg hC hr hx hfn hb hi ha hrun

/-- **The intrinsic's operand block avoids the argv blocks** `A` (the twin of `rdLoad_avoid`;
for `offZ`). -/
theorem rdIntr_avoid {m : Module} {f : FnId} {args : M (List Val)} {o' o'' : Orc}
    (hC : UBFreeOracleIndepAReach.InSetting m f args o') {A : List BlockId}
    (hB : ArgvBlocks m f args A) {x : MCfg} (hr : ReachL m f args o' x)
    {q : Ptr} {n : Nat} (hd : RdIntr m o'' x q n) : q.blk ∉ A := by
  obtain ⟨fr, st, fn, b, c, i, a, -, -, -, l, s1, -, -, hx, hfn, hb, hi, -, -, ha, hrun, -⟩ :=
    hd
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hC
  obtain ⟨hp, hu⟩ := call_opd hm hfn hb hi ha
  obtain ⟨cf, s⟩ := x
  simp only at hx
  subst hx
  have hρ := UBFreeOracleIndepAEnvAvoid.envAvoidReach m f args o' A hC hB fr st s hr fn hfn
  have hA := UBFreeOracleIndepAStepMem.addrsReach m f args o' A hC hB _ hr
  have hK := @keeps_opdEval_avoid Who.main A s.addrs s.mem fn fr.env hρ hA a.val hp hu
  have hv := (hK o'' s l _ s1 rfl rfl hrun).2.2 _ rfl
  cases hv with
  | ptr _ hpa => exact hpa.1 q rfl

/-- **S1 at a memory intrinsic's operand, at a reached pair of `stepSim_stmt`'s instance** (the
glue's form): under `Hyp`, `startLink_stmt`'s premise (h) `ArgcFileOk` and `PairEB`, the block an
argument of a reached `memcpy`, `memmove` or `memset` points into is not dead. -/
theorem rdIntr_notDead {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : StartLinkStepMem.Hyp p m lm file f args o)
    (hA : GlueF3.ArgcFileOk m file) {xU xL : MCfg}
    (hP : StartLinkStepMem.PairEB m lm file f args o xU xL) {q : Ptr}
    {n : Nat}
    (hd : RdIntr m (StartLinkStepMem.oU m lm file o) xU q n) : PNotDead xU.2.mem (.val q) :=
  pNotDead_of_rdIntr (inSetting_of_hyp h hA) hP.1.1 hd

/-- **S1 at a call argument, at a reached pair** (the length-free glue form of
`rdIntr_notDead`): under `Hyp`, (h) `ArgcFileOk` and `PairEB`. -/
theorem callArg_notDead {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : StartLinkStepMem.Hyp p m lm file f args o)
    (hA : GlueF3.ArgcFileOk m file) {xU xL : MCfg}
    (hP : StartLinkStepMem.PairEB m lm file f args o xU xL)
    {fr : FnFrame} {st : List CallFrame} {fn : Func} {b : Block} {c : Call} {a : Arg}
    {l : List Event} {s1 : St} {q : Ptr} (hx : xU.1 = .exec (.fn fr) st)
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c)) (ha : a ∈ c.args)
    (hrun : (haveI : Who := Who.main; a.val.eval fr.env).run (StartLinkStepMem.oU m lm file o)
      xU.2 = .ret l (.ok (.ptr (.val q)), s1)) : PNotDead xU.2.mem (.val q) :=
  pNotDead_of_callArg (inSetting_of_hyp h hA) hP.1.1 hx hfn hb hi ha hrun

end Equiv.Whole.StartLinkIntrReach
