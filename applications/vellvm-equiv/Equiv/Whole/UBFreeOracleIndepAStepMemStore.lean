import Equiv.Whole.UBFreeOracleIndepAStepMemAcc
import Equiv.Whole.UBFreeOracleIndepAStep
import Equiv.Whole.UBFreeOracleIndepAOps
import Equiv.Whole.UBFreeOracleIndepAStepMemLoad
import Equiv.Whole.UBFreeOracleIndepAStepTriv

/-!
# Oracle independence (A): the `store` case (`StoreCaseH`)

Target: `StoreCaseH` (`UBFreeOracleIndepAStepMemAcc`, `MemCaseH IsStore`) as stated, no restatement.

The accessed pointer is computed during the step, from the registers and the address table, so the
step's invariant cannot be `J4 A p` for a `p` fixed in advance. The step runs under
`JS A S` (`MemJ4 A` and every block of `S` live) with the table frozen to `a`; `JS`, `SelfS` and
its kit, `rsi_of_RS_keeps`, `rsiS_opdEval` and `jS_of_hyp` are in `UBFreeOracleIndepAStepMemSelf`,
shared with the `load` and intrinsic cases.

* `storeLeafS`: `storeLeaf4` (`.c2`) at `JS A S` for a pointer whose blocks are in `S`. A store
  changes no block record (`storeVia_ok_write`, `meta?_writeBytes`), so `S`'s blocks stay live.

**Status: statements and proofs**, with no `sorry`. **`storeCaseH : StoreCaseH`
is proved**, as stated: it is `fnSim_of_RSI` (`UBFreeOracleIndepAStepMemLoad`) of the
`fnStep_inst_eq` arm at a store, under `JS A (OpsBlk fr.env s.addrs) ·.mem ∧ ·.addrs = s.addrs`
(from `jS_of_hyp`). The arm mirrors `UBFreeOracleIndepBInst.inst_ok`'s store case through the
`SelfS` kit: `SelfS.opdEval` for the value and the pointer (`VAvoid A` from `MemAccHyp.env` with
`EnvAvoidL.opd`), `SelfS.asPtr` and `SelfS.resolveR`,
`selfRJ_checkWrite`/`selfRJ_poisonInits`, and `storeLeafS` through `SelfR.memWrite'`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepMem
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepAMemJ
open Equiv.Whole.UBFreeOracleIndepAFrame Equiv.Whole.UBFreeOracleIndepAOps
open Equiv.Ops.AddrsKeep
set_option autoImplicit false

/-- A successful store keeps every block live (it changes no block record). -/
theorem blkLive_storeVia {mm m1 : Mem} {sp : AccSpace} {t : Ty} {p : PPtr} {v : Val} {a : Nat}
    {u : Unit} (h : ((mm.storeVia sp t p v a).map fun m1 => ((), m1)) = .ok (u, m1)) (b : BlockId)
    (hb : BlkLive mm b) : BlkLive m1 b := by
  cases hs : mm.storeVia sp t p v a with
  | error e => rw [hs] at h; simp [Except.map] at h
  | ok m2 =>
    rw [hs] at h
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨b', o, rfl⟩ := storeVia_ok_write hs
    obtain ⟨k, hk, hl⟩ := hb
    exact ⟨k, by rw [Mem.meta?_writeBytes]; exact hk, hl⟩

/-- **`storeLeaf4` at `JS A S`**, for a pointer that avoids `A` and whose block is in `S`. -/
theorem storeLeafS {A : List BlockId} {S : BlockId → Prop} (sp : AccSpace) (t : Ty) {p : PPtr}
    (v : Val) (a : Nat) (ht : Equiv.Corr.memTyL t = true) (hpa : PAvoid A p)
    (hpk : PK false S p) :
    WriteBlind (JS A S) (fun (mm : Mem) => (mm.storeVia sp t p v a).map fun m1 => ((), m1)) := by
  intro m m' hr hJ hJ'
  rcases storeLeaf4 A sp t p v a ht hpa m m' hr ⟨hJ.1, pLive_of_pk hJ.2 hpk⟩
      ⟨hJ'.1, pLive_of_pk hJ'.2 hpk⟩ with h | h | h | ⟨u, m1, m1', h1, h2, hr1, hK, hK'⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨u, m1, m1', h1, h2, hr1,
      ⟨hK.1, fun b hb => blkLive_storeVia h1 b (hJ.2 b hb)⟩,
      ⟨hK'.1, fun b hb => blkLive_storeVia h2 b (hJ'.2 b hb)⟩⟩))

/-! ## The store arm -/

/-- **`StoreCaseH`**: the `store` case of `StepSimAOn .mem` under the memory-access hypotheses. -/
theorem storeCaseH : StoreCaseH := by
  intro p m file hs hg f args hst o hl fr st s s' hx hx' hr hi hi' fn b i hfn hb hin hP A hA hA'
  cases i with
  | store t v q al vol atm sp =>
    have hm : Equiv.Corr.InF4L m :=
      Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 p hs.1) hs.1 hs.2.1 hs.2.2.1
    have hfnL : fn ∈ m.funcs.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfn)
    have hbL : b ∈ fn.blocks.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)
    have hiL : Inst.store t v q al vol atm sp ∈ b.insts := List.mem_of_getElem? hin
    have hiF := List.all_eq_true.mp (UBFreeOracleIndepAStepTriv.blockL4_of hm
      (Array.mem_of_getElem? hfn) (Array.mem_of_getElem? hb)).1 _ hiL
    have hu := instUsesLoc_argv hm hfnL hbL hiL
    have hrg : ∀ {o : Opd}, o ∈ (Inst.store t v q al vol atm sp).opdTys.map Prod.fst →
        ∀ (l : Nat) (v : Val), o = .loc l → fr.env[l]? = some v → VAvoid A v := fun hmem => by
      obtain ⟨⟨o, t⟩, hot, rfl⟩ := List.mem_map.mp hmem
      exact EnvAvoidL.opd hA.env hu hot
    obtain ⟨hJ, hρ⟩ := jS_of_hyp hA hi
    obtain ⟨hJ', -⟩ := jS_of_hyp hA' hi'
    have hss := hr.addrs_eq
    rw [← hss] at hJ'
    refine fnSim_of_RSI (I := fun x => JS A (OpsBlk fr.env s.addrs) x.mem ∧ x.addrs = s.addrs) ?_ hl
      ⟨hJ, rfl⟩ ⟨hJ', hss.symm⟩ hr
    rw [fnStep_inst_eq hfn hb hin (fun c h => by cases h) (fun _ _ _ _ _ h => by cases h)]
    refine RSI.mono (Rv := fun u w => u = w ∧ True) ?_ fun _ _ h => h.1
    show SelfS A (OpsBlk fr.env s.addrs) s.addrs (fun _ => True) _
    letI : Who := Who.main
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, Option.isNone_iff_eq_none] at hiF
    obtain ⟨⟨⟨⟨⟨hmt, hv⟩, hp⟩, rfl⟩, rfl⟩, rfl⟩ := hiF
    have hq := hrg (o := q) (by simp [Inst.opdTys])
    simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind,
      bind_assoc, Bool.false_eq_true, ↓reduceIte, access_mem, memAccess]
    refine SelfS.get_bind (fun _ => rfl) fun s0 => ?_
    refine SelfS.bind (P := fun _ => True) ?_ fun x _ => ?_
    · split
      · exact SelfS.pure trivial
      · exact SelfS.bind (SelfS.opdEval hA.addrs hρ q hp hq) fun u hu =>
          SelfS.bind (SelfS.asPtr hu) fun r hr1 => SelfS.bind (SelfS.resolveR hr1 _ _) fun _ _ =>
            SelfS.ofR (selfRJ_checkWrite _ _) (akeeps_checkWrite _ _) fun _ => trivial
    · refine SelfS.bind (SelfS.opdEval hA.addrs hρ v hv (hrg (o := v) (by simp [Inst.opdTys])))
        fun w _ => ?_
      refine SelfS.bind (SelfS.opdEval hA.addrs hρ q hp hq) fun u hu => ?_
      refine SelfS.bind (SelfS.asPtr hu) fun r hr1 => ?_
      refine SelfS.bind (SelfS.resolveR hr1 _ _) fun r2 hr2 => ?_
      refine SelfS.bindR (SelfR.memWrite' (storeLeafS _ t _ _ hmt hr2.2 hr2.1))
        (akeeps_memWrite _) fun _ => ?_
      exact SelfS.bindR (selfRJ_poisonInits _) (akeeps_poisonInits _) fun _ => SelfS.pure trivial
  | _ => exact hP.elim

/-! ## Rule 6 -/

namespace UBFreeOracleIndepAStepMemStoreExamples
open Equiv.Whole.UBFreeOracleIndepAMemJ.UBFreeOracleIndepAMemJExamples

/-- Instance: on `mS` (alive stack block 1, dead block 2, alive heap block 3), the set `{1, 3}`
is live, so `JS` holds and a pointer into block 1 is live. -/
theorem jS_mS (A : List BlockId) : JS A (fun b => b = 1 ∨ b = 3) mS := by
  refine ⟨memJ4_mS A, fun b hb => ?_⟩
  rcases hb with rfl | rfl
  · exact ⟨kS, rfl, by simp [kS]⟩
  · exact ⟨kH, rfl, by simp [kH]⟩

/-- Mutation: with the dead block 2 in `S`, `JS` fails, so `pLive_of_pk` cannot be applied to a
pointer into a popped alloca. -/
theorem not_jS_mS_dead (A : List BlockId) : ¬ JS A (fun b => b = 2) mS := by
  rintro ⟨-, h⟩
  obtain ⟨k, hk, hl⟩ := h 2 rfl
  rcases mS_meta 2 k hk with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨-, rfl⟩ | ⟨h3, -⟩
  · exact absurd h0 (by decide)
  · exact absurd h1 (by decide)
  · exact hl rfl
  · exact absurd h3 (by decide)

end UBFreeOracleIndepAStepMemStoreExamples

end Equiv.Whole.UBFreeOracleIndepAStepMem
