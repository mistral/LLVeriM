import Equiv.Whole.UBFreeOracleIndepAStepMemStore
import Equiv.Whole.UBFreeOracleIndepAStepMemLoad
import Equiv.Whole.UBFreeOracleIndepAStepTriv
import Equiv.Whole.UBFreeOracleIndepAReachInit
import Equiv.Whole.UBFreeOracleIndepBShares
import Equiv.Whole.UBFreeOracleIndepBMemOps
import Equiv.Ops.AddrsKeep
import Equiv.Sim.InstrF3LoadGep

/-!
# Oracle independence (A): the `load` case

Proof of `LoadCaseH`
(`UBFreeOracleIndepAStepMemAcc`, `MemCaseH IsLoad`), as stated there, with no restatement.

- `SelfS A S a P x` (the self-relation of one `M` computation under `JS A S` with the address
  table frozen to `a`), its kit and `jS_of_hyp` are in `UBFreeOracleIndepAStepMemSelf`, shared with
  the `store` and intrinsic cases.
- `rsi_fnStep_load` is `fnStep` at a `load` related to itself under `JS` with the table frozen.
- `loadCaseH` closes `LoadCaseH` by `fnSim_of_RSI`, with `JS` from `jS_of_hyp`.

Rule 6: `SelfS` is a proof helper. `LoadCaseH` is stated
in `UBFreeOracleIndepAStepMemAcc`, and its `.mem` cut has its rule-6 pair in
`UBFreeOracleIndepAStepMemExamples`.
Status: 0 sorry; `loadCaseH` uses only `[propext, Classical.choice, Quot.sound]`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepMem
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepAMemJ
open Equiv.Whole.UBFreeOracleIndepAFrame Equiv.Whole.UBFreeOracleIndepAOps
open Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Ops.AddrsKeep
set_option autoImplicit false

/-- A value decoded at a memory type of F4 has no pointer at its top level. -/
theorem noPtrTop_decode : ∀ (t : Ty), Equiv.Corr.memTyL t = true →
    ∀ bs, Equiv.Sim.InstrF3.NoPtrTop (IR.decode t bs)
  | .int w, _, bs => by simp only [IR.decode]; trivial
  | .vec n (.int w), _, bs => by
    simp only [IR.decode]
    split
    · intro v hv q hq
      simp only [List.mem_map] at hv
      obtain ⟨c, -, rfl⟩ := hv
      cases hq
    · split
      · intro v hv q hq
        obtain ⟨x, rfl⟩ := unpackLanes_int w _ _ _ v hv
        cases hq
      · intro v hv q hq
        simp only [List.mem_replicate] at hv
        rw [hv.2] at hq; cases hq
  | .arr n e, _, bs => by simp only [IR.decode]; trivial
  | .struct false ts, _, bs => by simp only [IR.decode]; trivial
  | .vec _ (.vec _ _), h, _ | .vec _ (.ptr _), h, _ | .vec _ (.fp _), h, _ | .vec _ (.byte _), h, _
  | .vec _ .void, h, _ | .vec _ (.arr _ _), h, _ | .vec _ (.struct _ _), h, _ => by
    simp [Equiv.Corr.memTyL] at h
  | .void, h, _ | .ptr _, h, _ | .fp _, h, _ | .byte _, h, _ | .struct true _, h, _ => by
    simp [Equiv.Corr.memTyL] at h

/-- **The `load` arm of `fnStep`** under `JS A (OpsBlk fr.env a) ∧ addrs = a`. -/
theorem rsi_fnStep_load {A : List BlockId} {a : Addrs} {m : Module} {fr : FnFrame} {fn : Func}
    {b : Block} {t : Ty} {p : Opd} {al : Nat} {vol : Bool} {md : ValMd}
    {atm : Option Atomic} {sp : AccSpace}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.load t p al vol md atm sp))
    (hL : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) (.load t p al vol md atm sp) = true)
    (ha : AddrsA A a) (hρ : ∀ (l : Nat) (v : Val), fr.env[l]? = some v → NoNoprov v)
    (hpA : ∀ l v, p = .loc l → fr.env[l]? = some v → VAvoid A v) :
    RSI (fun s => JS A (OpsBlk fr.env a) s.mem ∧ s.addrs = a) Eq
      (haveI : Who := Who.main; (fnStep {} m fr : M StepRes))
      (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)) := by
  rw [fnStep_inst_eq hf hb hi (fun c h => by cases h) (fun _ _ _ _ _ h => by cases h)]
  refine RSI.mono (Rv := fun u w => u = w ∧ True) ?_ fun _ _ h => h.1
  show SelfS A (OpsBlk fr.env a) a (fun _ => True) _
  simp only [Equiv.Corr.instL4, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, Option.isNone_iff_eq_none] at hL
  obtain ⟨⟨⟨⟨⟨hmt, hp⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hL
  simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind,
    bind_assoc, Bool.false_eq_true, ↓reduceIte, access_mem, memAccess]
  letI : Who := Who.main
  refine SelfS.get_bind (fun s => rfl) fun s => ?_
  refine SelfS.bind (P := fun _ => True) ?_ fun x _ => ?_
  · split
    · exact SelfS.pure trivial
    · exact SelfS.bind (SelfS.opdEval ha hρ p hp hpA) fun v hv =>
        SelfS.bind (SelfS.asPtr hv) fun q hq => SelfS.bind (SelfS.resolveR hq _ _) fun r _ =>
          SelfS.ofR (selfRJ_checkRead _ _) (akeeps_checkRead _ _) fun _ => trivial
  · refine SelfS.bind (SelfS.opdEval ha hρ p hp hpA) fun v hv =>
      SelfS.bind (SelfS.asPtr hv) fun q hq => SelfS.bind (SelfS.resolveR hq _ _) fun r hr => ?_
    have hgen : ∀ bar, ReadBlind (JS A (OpsBlk fr.env a))
        (fun mm : Mem => (mm.maskUnread r.1 x.1).loadViaUB bar {} t r.1 r.2) ∧
        ∀ (mm : Mem) v, (mm.maskUnread r.1 x.1).loadViaUB bar {} t r.1 r.2 = .ok v →
          Equiv.Sim.InstrF3.NoPtrTop v := fun bar => by
      refine ⟨fun m m' hren hJ hJ' => ?_, fun mm v hv => ?_⟩
      · simp only
        rw [loadViaUB_eq_of_memJ4 (hJ.1.maskUnread _ _) hr.2,
          loadViaUB_eq_of_memJ4 (hJ'.1.maskUnread _ _) hr.2]
        exact (loadLeaf4 A {} t r.1 r.2 x.1 hmt hr.2).1 m m' hren ⟨hJ.1, pLive_of_pk hJ.2 hr.1⟩
          ⟨hJ'.1, pLive_of_pk hJ'.2 hr.1⟩
      · obtain ⟨bs, rfl⟩ := loadViaU_ok_decode (loadViaU_of_loadViaUB_ok hv)
        exact noPtrTop_decode t hmt bs
    refine SelfS.bind (P := fun _ => True) ?_ fun v _ => ?_
    · split
      · refine SelfS.get_bind (fun s => rfl) fun s => ?_
        refine SelfS.bind (SelfS.read (hgen _).1 (hgen _).2) fun v hv => ?_
        rw [Equiv.Sim.InstrF3.apply_empty v hv]
        exact SelfS.pure trivial
      · refine SelfS.bind (SelfS.read (hgen _).1 (hgen _).2) fun v hv => ?_
        rw [Equiv.Sim.InstrF3.apply_empty v hv]
        exact SelfS.pure trivial
    · exact SelfS.bindR (selfRJ_poisonInits _) (akeeps_poisonInits _) fun _ => SelfS.pure trivial

/-- **`LoadCaseH`**: the `load` case under the memory-access hypotheses. -/
theorem loadCaseH : LoadCaseH := by
  intro p m file hs _hg f args hst o hl fr st s s' _hx _hx' hr hi hi' fn b i hfn hb hin hP A hA hA'
  cases i with
  | load t q al vol md atm sp =>
    have hm : Equiv.Corr.InF4L m :=
      UBFreeOracleIndepAReachInit.inF4L_of_setting (o := o) ⟨p, file, hs, hst, hl⟩
    have hfm : fn ∈ m.funcs := Array.mem_of_getElem? hfn
    have hbm : b ∈ fn.blocks := Array.mem_of_getElem? hb
    have him : Inst.load t q al vol md atm sp ∈ b.insts := List.mem_of_getElem? hin
    have hL := List.all_eq_true.mp (UBFreeOracleIndepAStepTriv.blockL4_of hm hfm hbm).1 _ him
    have hu := instUsesLoc_argv hm (Array.mem_toList_iff.mpr hfm) (Array.mem_toList_iff.mpr hbm) him
    have hqA : ∀ l v, q = .loc l → fr.env[l]? = some v → VAvoid A v :=
      EnvAvoidL.opd hA.env hu (o := q) (t := .ptr sp.via) (by simp [Inst.opdTys])
    obtain ⟨hJ, hρ⟩ := jS_of_hyp hA hi
    obtain ⟨hJ', -⟩ := jS_of_hyp hA' hi'
    have hss := hr.addrs_eq
    rw [← hss] at hJ'
    exact fnSim_of_RSI (I := fun u => JS A (OpsBlk fr.env s.addrs) u.mem ∧ u.addrs = s.addrs)
      (rsi_fnStep_load hfn hb hin hL hA.addrs hρ hqA) hl ⟨hJ, rfl⟩ ⟨hJ', hss.symm⟩ hr
  | _ => exact hP.elim

end Equiv.Whole.UBFreeOracleIndepAStepMem
