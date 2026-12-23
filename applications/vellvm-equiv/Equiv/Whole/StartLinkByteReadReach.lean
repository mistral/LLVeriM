import Equiv.Whole.StartLinkStepMemProps
import Equiv.Whole.StartLinkRelCtlArms
import Equiv.Whole.StartLinkPutsPair
import Equiv.Whole.StartLinkRelPlaced
import Equiv.Whole.UBFreeOracleIndepAFinal
import Equiv.Whole.UBFreeOracleIndepAClose
import Equiv.Whole.UBFreeOracleIndepAStepMemLoadCase
import Equiv.Whole.UBFreeOracleIndepAStepMemArgv
import Equiv.Whole.UBFreeOracleIndepAStepMemAddrs
import Equiv.Whole.UBFreeOracleIndepANoFragAll
import Equiv.Whole.UBFreeOracleIndepAEnvAvoidProof

/-!
# StartLink: S1/S2 at the unlinked reach, `byteReadReach_stmt`'s `reuse`/`frags`, `TopNPReachU_stmt`

The setup uses address-free `MemRen`. Everything here is about the
**unlinked run** `ReachL m f args o' x` in the setting of `invOwn4_stmt`
(`UBFreeOracleIndepAReach.InSetting m f args o'`), at any `LibOk` oracle `o'`. No `Rel`, no `X`,
no linked side: so the same lemmas serve `byteReadReach_stmt` (StartLinkStepMemProps), the ctl
arm's `TopNPReachU_stmt` (StartLinkRelCtlArms) and the memren initialization transfer.

* **The reach invariants** (all proved, std-3): `invOwn4` (`invOwn4_of_open3` at the proved
  `RetOwnCase` and `globMemStep`), `auxReach`, `noFragReach`
  (`noFragReach_of_inv`, S2) and `wfReach`.
* **`inSetting_of_hyp`**: `Hyp … o` and `ArgcFileOk m file` (`startLink_stmt`'s premise (h)) give
  `InSetting m f args o`.
* **S1** (an accessed block is never dead): `pNotDead_of_rdLoad`, `pNotDead_of_rdCStr`, from
  `InvOwn4`'s `StOwned` (every register / environment argument is `VLive`), `keeps_opdEval` (the
  loaded pointer's block is a register leaf's, null's or a global's) and `WfReach` (null and the
  globals live).
* **S2** (no fragment is read): `noFrag_of_rdLoad`, `noFrag_of_rdCStr`, from `NoFragReach` at the
  argv blocks `A` (`argvStart`) and the read block avoiding `A` (`rdLoad_avoid`: `EnvAvoidReach`,
  `instUsesLoc_argv`, `keeps_opdEval_avoid`, `addrsReach`, as `loadCaseH`; `rdCStr_avoid`:
  `envArgsAvoidReach`).
* **`TopNPReachU_stmt`**: `frameNP_of_reach` (generic `o'`) and `topNPReachU : Hyp … →
  ArgcFileOk m file → TopNPReachU_stmt …`, from `InvOwn4`'s `VLive`
  (`not_vLive_noprov`).
* **`byteReadReach_stmt`**: `byteReadReach_of`: `MemRen.byteReadOk` at S1, the `offZ` field
  and S2. `offZ` is taken as the hypothesis `ReadOffZ Rd`, stated
  with `byteReadReach_stmt`'s binders; `keys` is `MemRen.keys`.

Status: 0 sorry; std-3 axioms (`#print axioms`).
-/

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAFrame (BlkLive blkLive_of_leaf)
open Equiv.Whole.UBFreeOracleIndepAOps (keeps_opdEval VK OpsBlk Keeps)
open Equiv.Whole.UBFreeOracleIndepAStepMem (ArgvBlocks NoFragReach WfReach)
open Equiv.Whole.UBFreeOracleIndepANoFragIntr (keeps_opdEval_avoid)
open Equiv.Whole.StartLinkRen (NoFrag PNotDead ByteReadOk MemRen cstrCell RdCStr)
open Equiv.Whole.StartLinkRel (Cut Off Rel)

namespace Equiv.Whole.StartLinkByteReadReach
set_option autoImplicit false

/-! ## The reach invariants (proved) -/

/-- **`invOwn4_stmt`**. -/
theorem invOwn4 : invOwn4_stmt :=
  UBFreeOracleIndepAFinal.invOwn4_of_open3
    (UBFreeOracleIndepAFnStepRet.retOwnCase_of (UBFreeOracleIndepAFnStepRetPlaced.placedReach_of
      UBFreeOracleIndepAFnStepRetEnv.frameSteps_setting)) UBFreeOracleIndepAClose.globMemStep

/-- **`auxReach_stmt`**. -/
theorem auxReach : UBFreeOracleIndepAAux.auxReach_stmt :=
  UBFreeOracleIndepAReachClose.auxReach_of_glob UBFreeOracleIndepAAux.globStartCase
    (UBFreeOracleIndepAAux.globStepCase_of UBFreeOracleIndepAClose.globMemStep)

/-- **`NoFragReach`**. -/
theorem noFragReach : NoFragReach :=
  UBFreeOracleIndepANoFragAll.noFragReach_of_inv invOwn4 auxReach
    (UBFreeOracleIndepABeginCall.beginCallOwnCase_of auxReach)
    UBFreeOracleIndepAEnvAvoid.envAvoidReach UBFreeOracleIndepAStepMem.addrsReach

/-- **`WfReach`**. -/
theorem wfReach : WfReach := UBFreeOracleIndepAStepMem.wfReach_of_aux auxReach

/-- **The setting of the unlinked run** from `stepSim_stmt`'s binders (`Hyp`) and
`startLink_stmt`'s premise (h), `ArgcFileOk`. -/
theorem inSetting_of_hyp {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : StartLinkStepMem.Hyp p m lm file f args o)
    (hA : GlueF3.ArgcFileOk m file) : UBFreeOracleIndepAReach.InSetting m f args o :=
  ⟨p, file, ⟨h.inF4, h.sp, h.corr, StartLinkRel.fileOk_of_startFileOk file h.fileOk, hA⟩,
    h.start, h.lib⟩

/-! ## Live values at a reached frame -/

/-- At an `InvOwn4` configuration running a function frame, every register is live. -/
theorem vLive_env {x : MCfg} (h : InvOwn4 x) {fr : FnFrame} {st : List CallFrame}
    (hx : x.1 = .exec (.fn fr) st) : ∀ (l : Nat) (v : Val), fr.env[l]? = some v → VLive x.2.mem v := by
  obtain ⟨c, s⟩ := x
  simp only at hx
  subst hx
  obtain ⟨-, -, hS⟩ := h
  intro l v hv
  exact (hS.1.1 v (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hv))).1

/-- At an `InvOwn4` configuration running an environment frame, every argument is live. -/
theorem vLive_args {x : MCfg} (h : InvOwn4 x) {e : EnvFrame} {st : List CallFrame}
    (hx : x.1 = .exec (.env e) st) : ∀ v ∈ e.args, VLive x.2.mem v := by
  obtain ⟨c, s⟩ := x
  simp only at hx
  subst hx
  obtain ⟨-, -, hS⟩ := h
  exact fun v hv => (hS.1.1 v hv).1

/-- A live value is no pointer without provenance at the top. -/
theorem topNP_of_vLive {mm : Mem} {v : Val} (h : VLive mm v) : StartLinkRelCtlStep.TopNP v := by
  intro a r s st e
  subst e
  exact not_vLive_noprov mm h

/-- A live `.val` pointer's block is not dead. -/
theorem pNotDead_of_vLive {mm : Mem} {q : Ptr} (h : VLive mm (.ptr (.val q))) :
    PNotDead mm (.val q) := by
  intro q' e k hk
  cases e
  cases h with
  | ptr _ hl =>
    obtain ⟨k', hk', hl'⟩ := hl
    rw [hk] at hk'
    cases hk'
    exact hl'

/-- A live block's pointer is not dead. -/
theorem pNotDead_of_blkLive {mm : Mem} {q : Ptr} (h : BlkLive mm q.blk) : PNotDead mm (.val q) := by
  intro q' e k hk
  cases e
  obtain ⟨k', hk', hl'⟩ := h
  rw [hk] at hk'
  cases hk'
  exact hl'

/-- `NotFrag` of one byte is `NoFrag` of the singleton. -/
theorem noFrag_of_notFrag {b : Byte} (h : NotFrag b) : NoFrag [b] := by
  intro b' hb r i as e
  simp only [List.mem_singleton] at hb
  subst hb
  subst e
  exact h

/-! ## `TopNPReachU_stmt` -/

/-- **Every reached frame of the unlinked run is `FrameNP`** (any `LibOk` oracle `o'` of the
setting). -/
theorem frameNP_of_reach {m : Module} {f : FnId} {args : M (List Val)} {o' : Orc}
    (hC : UBFreeOracleIndepAReach.InSetting m f args o') {x : MCfg} (hr : ReachL m f args o' x)
    {cf : CallFrame} {st : List CallFrame} (hx : x.1 = .exec cf st) :
    StartLinkRelCtlArms.FrameNP cf := by
  obtain ⟨p, file, hs, hst, hl⟩ := hC
  have hI := invOwn4 p m file hs f args hst o' hl x hr
  cases cf with
  | fn fr => exact fun l v hv => topNP_of_vLive (vLive_env hI hx l v hv)
  | env e => exact fun v hv => topNP_of_vLive (vLive_args hI hx v hv)

/-- **`TopNPReachU_stmt`** under `stepSim_stmt`'s binders and `startLink_stmt`'s premise (h)
(the assembly instantiates it). -/
theorem topNPReachU {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : StartLinkStepMem.Hyp p m lm file f args o)
    (hA : GlueF3.ArgcFileOk m file) : StartLinkRelCtlArms.TopNPReachU_stmt m lm file f args o :=
  fun _ _ _ hr hx => frameNP_of_reach (inSetting_of_hyp h hA) hr hx

/-! ## The `load` read (`RdLoad`) -/

/-- The pointer operand of a reached F4 `load` is an F4 operand that reads no `argv` level. -/
theorem load_opd {m : Module} (hm : Equiv.Corr.InF4L m) {fr : FnFrame} {fn : Func} {b : Block}
    {t : Ty} {pq : Opd} {al : Nat} {vol : Bool} {md : ValMd} {atm : Option Atomic} {sp : AccSpace}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.load t pq al vol md atm sp)) :
    Equiv.Corr.opdL4 pq = true ∧ ∀ k, ArgvL fn k → Equiv.Corr.opdIsLoc k pq = false := by
  have hfm : fn ∈ m.funcs := Array.mem_of_getElem? hfn
  have hbm : b ∈ fn.blocks := Array.mem_of_getElem? hb
  have him : Inst.load t pq al vol md atm sp ∈ b.insts := List.mem_of_getElem? hi
  have hL := List.all_eq_true.mp (UBFreeOracleIndepAStepTriv.blockL4_of hm hfm hbm).1 _ him
  have hu := instUsesLoc_argv hm (Array.mem_toList_iff.mpr hfm) (Array.mem_toList_iff.mpr hbm) him
  simp only [Equiv.Corr.instL4, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, Option.isNone_iff_eq_none] at hL
  obtain ⟨⟨⟨⟨⟨-, hp⟩, -⟩, -⟩, -⟩, -⟩ := hL
  refine ⟨hp, fun k hk => ?_⟩
  have h1 := hu k hk
  simp only [Equiv.Corr.instUsesLoc, List.any_eq_false] at h1
  exact Bool.eq_false_iff.mpr (h1 (pq, .ptr sp.via) (by simp [Inst.opdTys]))

/-- **S1 at a `load`**: the loaded block is not dead (any oracle `o''` for the operand's run). -/
theorem pNotDead_of_rdLoad {m : Module} {f : FnId} {args : M (List Val)} {o' o'' : Orc}
    (hC : UBFreeOracleIndepAReach.InSetting m f args o') {x : MCfg} (hr : ReachL m f args o' x)
    {q : Ptr} {n : Nat} (hd : StartLinkStepMem.RdLoad m o'' x q n) : PNotDead x.2.mem (.val q) := by
  obtain ⟨fr, st, fn, b, t, pq, al, vol, md, atm, sp, l, s1, hx, hfn, hb, hi, hrun, -⟩ := hd
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hC
  obtain ⟨hp, -⟩ := load_opd hm hfn hb hi
  obtain ⟨p, file, hs, hst, hl⟩ := id hC
  have hI := invOwn4 p m file hs f args hst o' hl x hr
  have hρ := vLive_env hI hx
  obtain ⟨-, h0, hg⟩ := wfReach m f args o' hC x hr
  have hK := @keeps_opdEval Who.main x.2.addrs x.2.mem fr.env
    (fun l v hv => UBFreeOracleIndepAOps.noNoprov_of_vLive (hρ l v hv)) pq hp
  have hv := (hK o'' x.2 l _ s1 rfl rfl hrun).2.2 _ rfl
  rcases UBFreeOracleIndepAOps.VK.leaf hv .ptr with ⟨lv, w, q', hw, hq', hb'⟩ | h0' | ⟨g, p', hg', hb'⟩
  · exact pNotDead_of_blkLive (hb' ▸ blkLive_of_leaf (hρ lv w hw) hq')
  · exact pNotDead_of_blkLive (by rw [h0']; exact h0)
  · exact pNotDead_of_blkLive (hb' ▸ hg g p' hg')

/-- **The loaded block avoids the argv blocks** `A`. -/
theorem rdLoad_avoid {m : Module} {f : FnId} {args : M (List Val)} {o' o'' : Orc}
    (hC : UBFreeOracleIndepAReach.InSetting m f args o') {A : List BlockId}
    (hB : ArgvBlocks m f args A) {x : MCfg} (hr : ReachL m f args o' x)
    {q : Ptr} {n : Nat} (hd : StartLinkStepMem.RdLoad m o'' x q n) : q.blk ∉ A := by
  obtain ⟨fr, st, fn, b, t, pq, al, vol, md, atm, sp, l, s1, hx, hfn, hb, hi, hrun, -⟩ := hd
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hC
  obtain ⟨hp, hu⟩ := load_opd hm hfn hb hi
  obtain ⟨c, s⟩ := x
  simp only at hx
  subst hx
  have hρ := UBFreeOracleIndepAEnvAvoid.envAvoidReach m f args o' A hC hB fr st s hr fn hfn
  have hA := UBFreeOracleIndepAStepMem.addrsReach m f args o' A hC hB _ hr
  have hK := @keeps_opdEval_avoid Who.main A s.addrs s.mem fn fr.env hρ hA pq hp hu
  have hv := (hK o'' s l _ s1 rfl rfl hrun).2.2 _ rfl
  cases hv with
  | ptr _ hpa => exact hpa.1 q rfl

/-- **S2 at a `load`**: no byte of the loaded block is a pointer fragment. -/
theorem noFrag_of_rdLoad {m : Module} {f : FnId} {args : M (List Val)} {o' o'' : Orc}
    (hC : UBFreeOracleIndepAReach.InSetting m f args o') {x : MCfg} (hr : ReachL m f args o' x)
    {q : Ptr} {n : Nat} (hd : StartLinkStepMem.RdLoad m o'' x q n) :
    ∀ k, NoFrag [x.2.mem.byteAt q.blk k] := by
  obtain ⟨p, file, hs, hst, -⟩ := id hC
  obtain ⟨A, hB⟩ := UBFreeOracleIndepAStepMem.argvStart p m file hs f args hst
  exact fun k => noFrag_of_notFrag
    (noFragReach m f args o' A hC hB x hr q.blk (rdLoad_avoid hC hB hr hd) k)

/-! ## The `puts` read (`RdCStr`) -/

/-- The cell `cstrCell q i` is in `q`'s block. -/
@[simp] theorem cstrCell_blk (q : Ptr) (i : Nat) : (cstrCell q i).blk = q.blk := rfl

/-- **S1 at a `puts` cell**: the read block is not dead. -/
theorem pNotDead_of_rdCStr {m : Module} {f : FnId} {args : M (List Val)} {o' o'' : Orc}
    (hC : UBFreeOracleIndepAReach.InSetting m f args o') {x : MCfg} (hr : ReachL m f args o' x)
    {q' : Ptr} {n : Nat} (hd : RdCStr m o'' x q' n) : PNotDead x.2.mem (.val q') := by
  obtain ⟨e, st, q, -, -, -, hx, -, -, -, -, ha, -, -, -, rfl, -⟩ := hd
  obtain ⟨p, file, hs, hst, hl⟩ := id hC
  have hI := invOwn4 p m file hs f args hst o' hl x hr
  have hv := vLive_args hI hx _ (by rw [ha]; exact List.mem_singleton_self _)
  intro q'' e k hk
  cases e
  exact pNotDead_of_vLive hv q rfl k hk

/-- **The `puts` block avoids the argv blocks** `A`. -/
theorem rdCStr_avoid {m : Module} {f : FnId} {args : M (List Val)} {o' o'' : Orc}
    (hC : UBFreeOracleIndepAReach.InSetting m f args o') {A : List BlockId}
    (hB : ArgvBlocks m f args A) {x : MCfg} (hr : ReachL m f args o' x)
    {q' : Ptr} {n : Nat} (hd : RdCStr m o'' x q' n) : q'.blk ∉ A := by
  obtain ⟨e, st, q, -, -, -, hx, -, -, -, -, ha, -, -, -, rfl, -⟩ := hd
  obtain ⟨c, s⟩ := x
  simp only at hx
  subst hx
  have hv := UBFreeOracleIndepAEnvAvoid.envArgsAvoidReach m f args o' A hC hB e st s hr _
    (by rw [ha]; exact List.mem_singleton_self _)
  cases hv with
  | ptr _ hpa => exact hpa.1 q rfl

/-- **S2 at a `puts` cell**: no byte of the read block is a pointer fragment. -/
theorem noFrag_of_rdCStr {m : Module} {f : FnId} {args : M (List Val)} {o' o'' : Orc}
    (hC : UBFreeOracleIndepAReach.InSetting m f args o') {x : MCfg} (hr : ReachL m f args o' x)
    {q' : Ptr} {n : Nat} (hd : RdCStr m o'' x q' n) :
    ∀ k, NoFrag [x.2.mem.byteAt q'.blk k] := by
  obtain ⟨p, file, hs, hst, -⟩ := id hC
  obtain ⟨A, hB⟩ := UBFreeOracleIndepAStepMem.argvStart p m file hs f args hst
  exact fun k => noFrag_of_notFrag
    (noFragReach m f args o' A hC hB x hr q'.blk (rdCStr_avoid hC hB hr hd) k)

/-! ## `byteReadReach_stmt` from `offZ` -/

/-- **`offZ` of a read site**, with `byteReadReach_stmt`'s
binders: no cell read is an exception cell. A proof-helper `Prop`; `byteReadReach_of` turns it
into `byteReadReach_stmt Rd`. -/
def ReadOffZ (Rd : Module → Orc → MCfg → Ptr → Nat → Prop) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), StartLinkStepMem.Hyp p m lm file f args o → GlueF3.ArgcFileOk m file →
  ∀ (δ : Nat) (Z : List (BlockId × Nat)) (sf : FnFrame) (xU xL : MCfg),
    StartLinkStepMem.PairEB m lm file f args o xU xL →
    Rel (Cut.ofLink m lm) (Off.ofLink m lm file) δ Z (Start.startFn lm) sf xU xL →
    ∀ q n, Rd m (StartLinkStepMem.oU m lm file o) xU q n →
      ∀ i < n, (q.blk, q.off.toNat + i) ∉ Z

/-- **`byteReadReach_stmt` from S1, S2 and `offZ`**, for any read site whose S1 and S2 hold at
the unlinked reach. -/
theorem byteReadReach_of {Rd : Module → Orc → MCfg → Ptr → Nat → Prop}
    (h1 : ∀ m f args o' o'' x q n, UBFreeOracleIndepAReach.InSetting m f args o' →
      ReachL m f args o' x → Rd m o'' x q n → PNotDead x.2.mem (.val q))
    (h2 : ∀ m f args o' o'' x q n, UBFreeOracleIndepAReach.InSetting m f args o' →
      ReachL m f args o' x → Rd m o'' x q n → ∀ k, NoFrag [x.2.mem.byteAt q.blk k])
    (hz : ReadOffZ Rd) : StartLinkStepMem.byteReadReach_stmt Rd := by
  intro p m lm file f args o h hA δ Z sf xU xL hP hR q n hd
  have hC := inSetting_of_hyp h hA
  exact hR.st.mem.byteReadOk (h1 _ _ _ _ _ _ _ _ hC hP.1.1 hd)
    (hz p m lm file f args o h hA δ Z sf xU xL hP hR q n hd)
    (fun i _ => h2 _ _ _ _ _ _ _ _ hC hP.1.1 hd _)

/-- **`byteReadReach_stmt RdLoad`**, modulo `offZ`. -/
theorem byteReadReach_rdLoad (hz : ReadOffZ StartLinkStepMem.RdLoad) :
    StartLinkStepMem.byteReadReach_stmt StartLinkStepMem.RdLoad :=
  byteReadReach_of (fun _ _ _ _ _ _ _ _ hC hr hd => pNotDead_of_rdLoad hC hr hd)
    (fun _ _ _ _ _ _ _ _ hC hr hd => noFrag_of_rdLoad hC hr hd) hz

/-- **`byteReadReach_stmt RdCStr`**, modulo `offZ`. -/
theorem byteReadReach_rdCStr (hz : ReadOffZ RdCStr) :
    StartLinkStepMem.byteReadReach_stmt RdCStr :=
  byteReadReach_of (fun _ _ _ _ _ _ _ _ hC hr hd => pNotDead_of_rdCStr hC hr hd)
    (fun _ _ _ _ _ _ _ _ hC hr hd => noFrag_of_rdCStr hC hr hd) hz

end Equiv.Whole.StartLinkByteReadReach
