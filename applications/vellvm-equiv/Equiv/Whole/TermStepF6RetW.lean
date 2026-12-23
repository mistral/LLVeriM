import Equiv.Whole.TermStepF6Ret
import Equiv.Whole.WildPairsF6Jump
import Equiv.Whole.MemF6InitF6NullCEval

/-!
# `RetProd6 … true`: the returned value's producer at `wild := true`

`TermStepF6.RetProd6 … true` is the named premise of `CallStepWildF6.termStep6W`: at a `Reach6`
terminator position whose LLVM2Lean block returns `v` with final state `s'`, the returned pair meets
the pairing clause (`RetValOkAt6 … true`: `WildPairsF6.WildPairV` of every value Vellvm's `ret`
returns) and Vellvm's value satisfies `RetLive6 … true` (`LiveValF6 … true`, which admits a wildcard
leaf) at LLVM2Lean's memory after the frame pop. `retProd6W` proves it from `TermStepF6Ret.retProd6`'s
premises (`CorrWith`, `InF6`); there is no new named premise.

The proof is `retProd6`'s, read at `AtTermF6 … true`:

* `ret op`: `EnvRel6 true` is `EnvRel ∧ WildPairs6`, and `TermF5Edge.opd_eval5` reads `EnvRel`.
  The pairing clause of the returned pair (`wildPairV_ret`) is the source's clause for a local
  operand (its level, `WildPairs6`), and `RelF6.wildPairV_of_rel` for a constant: a constant's
  pointer leaves are `null`'s or a global's (`ptrOrigin_atomVal5`; its third alternative, a
  constant mentioning a local, is refuted by `opdPtrOkD`), so
  none is the wildcard, and its LLVM2Lean value has no `noprov` leaf
  (`MemF6InitF6NullCEval.constEval_noprov`). `RetLive6 … true`: as at `false`, with (L0) at
  `LeafProv6 true` and `liveValF6_popW` (`liveValF6_pop` at every `wild`). (L4) is not read:
  at `true` the first conjunct asks the pairing clause, not `valNoprov`.
* `ret void`: `NONE` against `unit`, with no pointer leaf (`WildPairV` is `True` there).
* `br`, `condBr`, `switch`, `unreachable`: the block never returns a value (`NoInr`).

Rule 6: `GlueF6Step.not_retValOk6V_nullBlockWild`/`not_retValOk6V_noprovNil` are the pairs that
`ValRel` relates and the first conjunct refuses. Reached witnesses, as run evidence (not a
discharge): the G8.vmem tap finds 0 `WildPair`/`PtrRel`/`LeafProv6` failures on every
all-premise row. A wildcard return (Vellvm `(a, none)` against `noprov`) is reached by the F6p/F6q pools and by
the probes `g8_ret.ll`, `g8_ret_store.ll` and `g8_phi2.ll`.
`g8_callee_store.ll` / `g8_callee_global.ll` reach the callee's `ret` with no paired pointer leaf
(no `ret` pair). The `--mutate ret` control on `g8_ret.ll` gives that leaf an
aid and fails, which is the mutation side of the pair. The resume/jump tap reads the same clause at
every call resume (`ret|`)
and fails on no all-premise row, the resumed `%r` paired as (none, `.noprov` stamped) on g8_ret,
g8_ret_store, g8_phi2 and on F6p/F6q leaves; it confirms that
the two callee files return `void` and reach main through memory, not through `%r`.
The G4 tap of `RetProd6 … true` itself
finds no clause failure over the returns from defined functions of F6p and F6q, wild pointer
leaves included, on the list run and Orc.zero; all its mutation controls fire.

The consumer at `true` is `CallStepWildF6.termStep6W … (retProd6W …)`, which passes it as
`TermStepF6.termStep6`'s premise `hRP`. TermStepF6's jump arm is closed (no `sorry`): its φ
`WildPairs6` obligation is `WildPairsF6Jump.wildPairs6_jump`, whose non-local φ slots come from
`TermF5EdgeSlot.term_jump_slots5`. The application `termStep6W … (retProd6W …)` is not restated
here; it is the `termStep` field of `GlueF6FullParts.stepParts6F_of_F6W`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF6 (MemF6 InvF6 AtBlockF6 MidBlockF6 LockF6 LiveAgree AddrAgree AddrAgreeNoArgv
  StackOwned VFrameCover)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 OracleFrom6)
open Equiv.Whole.GlueF6Step (StepF6 R_F6R ExcusedV6 AtTermF6 RetK6 RetValOk6 RetLive6)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6Lock (TermStep6)

open Equiv.Sim.TermF5 (atomValT5 phiVals5)
open Equiv.Whole.RelF3 (dvPtrs dvAids)
open Equiv.Sim.LocalsLive4 (GlobalPtr)

open Equiv.Whole.TermStepF6Ret (leave_ret_inv noInr_termB meta_pop meta_pop_rev)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.TermStepF6RetW

section Pop

/-- **`LiveValF6 … wild` survives the callee frame's pop** (`TermStepF6Ret.liveValF6_pop` at every
`wild`; the leaf clause passes through). -/
theorem liveValF6_popW {wild : Bool} {q : mcfg dtyp} {μ : MemMap} {y : VPos} {m m' : Mem} {fr : LLVM2Lean.IR.Frame}
    {frs : List LLVM2Lean.IR.Frame} {v : dvalue} (hl : Equiv.Whole.GlueF6Step.LiveValF6 q μ y m v wild) (hw : m.Wf)
    (hf : m.frames = fr :: frs) (h : m.popFrame = .ok m') :
    Equiv.Whole.GlueF6Step.LiveValF6 q μ y m' v wild := by
  obtain ⟨h0, h1, h3, h4⟩ := hl
  refine ⟨h0, fun aid ha => ?_, fun aid ha hg => ?_, h4⟩
  · rcases h1 aid ha with ⟨b, r, k, hb, hk, hkind⟩ | ⟨b, r, k, fam, hb, hk, hkind, hpad, hlog⟩ |
      ⟨le, b, k, hl, hb, hk, hh, hr, hs, hp⟩
    · obtain ⟨k', hk', e1, -⟩ := meta_pop hf h hk
      exact .inl ⟨b, r, k', hb, hk', by rw [e1]; exact hkind⟩
    · obtain ⟨k', hk', e1, -⟩ := meta_pop hf h hk
      exact .inr (.inl ⟨b, r, k', fam, hb, hk', by rw [e1]; exact hkind, hpad, hlog⟩)
    · obtain ⟨k', hk', e1, e2, e3⟩ := meta_pop hf h hk
      exact .inr (.inr ⟨le, b, k', hl, hb, hk', by rw [e2]; exact hh, by rw [e3]; exact hr,
        by rw [e1]; exact hs, hp⟩)
  · obtain ⟨b, r, k', hb, hk', hkind'⟩ := hg
    obtain ⟨k, hk, e⟩ := meta_pop_rev hf h hk'
    have hkind : k.kind = .global ∨ k.kind = .const := by rw [← e]; exact hkind'
    obtain ⟨b2, r2, k2, hb2, hk2, hl2, hh2, hp2⟩ := h3 aid ha ⟨b, r, k, hb, hk, hkind⟩
    rw [hb] at hb2
    simp only [Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [hk] at hk2; cases hk2
    have hnb : b ∉ fr.blks := by
      intro hbf
      obtain ⟨k3, hk3, hst, -⟩ := hw.owned fr (by rw [hf]; simp) b hbf
      rw [hk] at hk3; cases hk3
      rcases hkind with hg | hg <;> rw [hg] at hst <;> cases hst
    refine ⟨b, r, k, hb, ?_, hl2, hh2, hp2⟩
    rw [LLVM2Lean.IR.Mem.meta?_popFrame hf h, hk]
    simp [hnb]

end Pop

section Ret
variable [Who]
open Equiv.Corr (mentionsD atomD5 opdPtrOkD)
open Equiv.Bridge (ValRel)

/-- **The pairing clause of a returned F5 atom** (`WildPairsF6.WildPairV`): a local operand is its
slot, which the block's `WildPairs6` covers; a constant's pointer leaves are `null`'s or a global's
(`horg`; its third alternative, a constant mentioning a local, is refuted by `opdPtrOkD`), none at
the wildcard provenance, and its LLVM2Lean value has
no `noprov` leaf (`constEval_noprov`), so `RelF6.wildPairV_of_rel` applies. -/
theorem wildPairV_ret {ws : List FnWit} {q : Equiv.Corr.VProg} {m : Module} {μ : MemMap}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {s : St} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : Vellvm.Semantics.Handlers.local_env} {ρ : Env} {o : Orc} {dt : dtyp} {e : exp dtyp}
    {op : Opd} {dv : dvalue} {w : Val}
    (hC : CorrWith ws q m) (hG : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s)
    (hE : WildPairsF6.EnvRel6 true μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc dt e op)
    (hp0 : opdPtrOkD (dt, e) = true)
    (hav : atomValT5 l genv (some dt) e = some dv) (hev : Equiv.Sim.InstrF4Mem.EvalsTo ρ op o s w)
    (hv : ValRel μ.ι dt dv w)
    (horg : ∀ p ∈ dvPtrs dv, p.2 = some [] ∨
      (∃ g gv, g ∈ Equiv.Corr.globNamesD q ∧ Maps.lookup g genv = some gv ∧ p ∈ dvPtrs gv) ∨
      ∃ y v', mentionsD y e = true ∧ Maps.lookup y l = some v' ∧ p ∈ dvPtrs v') :
    WildPairsF6.WildPairV dv w := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv', w', t', -, hρ, -⟩ := hE.1.2.2 lvl x hx
    have hw : w' = w := Equiv.Sim.CallF4.evalsTo_inj (o := o) (s := s)
      (Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ)) hev
    subst hw
    rw [WildPairsF6.atomValT5_local] at hav
    exact hE.2 lvl x dv w' hx hav hρ
  | const hK =>
    rename_i c
    have hnv : Equiv.Whole.RelF3.valNoprov w = false :=
      Equiv.Whole.MemF6InitF6NullCEval.constEval_noprov hK o s [] w s (Equiv.Sim.CallF4.evalsTo_run hev)
    refine Equiv.Whole.RelF6.wildPairV_of_rel hv (fun p hp => ?_) hnv
    rcases horg p hp with h | ⟨g, gv, hg, hlk, hp'⟩ | ⟨y, v', hym, -, -⟩
    · rw [h]; simp
    · obtain ⟨pv, hlk', addr, aid, -, -, -, rfl, -⟩ := Equiv.Sim.TermF4Edge.genv_global hC hG hg
      rw [hlk'] at hlk; cases hlk
      simp [dvPtrs] at hp'; subst hp'; simp
    · exfalso
      simp only [opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hp0
      rcases hp0 with (hpd | hloc) | ⟨hpf, -⟩
      · obtain rfl : dt = .DTYPE_Base .DTYPE_Pointer := by
          revert hpd; unfold Equiv.Corr.ptrD; split <;> simp_all
        cases hK <;> simp [mentionsD] at hym
      · cases hK <;> simp [Equiv.Corr.isLocalD] at hloc
      · obtain ⟨t0, ht0, -⟩ := Equiv.Bridge.ValRel.hasTy hv
        exact (Equiv.Sim.InstrF3.noPtr_of_valRel hv ht0
          (Equiv.Sim.InstrF3.tyNoPtr_of_ptrFree ht0 hpf)).1 p
          (Equiv.Whole.LiveBridgeF3.ptrIn_of_mem_dvPtrs hp)

end Ret

section Steps
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **`RetProd6 … true` holds** for every `InF6` program (`TermStepF6Ret.retProd6` at
`wild := true`): the producer of `CallStepWildF6.termStep6W`'s
named premise. Same premises as `retProd6`, no new named premise. At every request map `Rq`
the proof never reads `AtTermF6`'s oracle conjunct,
so no `RqStd` hypothesis is needed; `retProd6W` is the instance at `Rq6`. -/
theorem retProd6WRq {Rq : VPos → List Equiv.Whole.F6.Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) :
    TermStepF6.RetProd6 p ws m F genv o true (Rq := Rq) (Ad := Ad) := by
  intro μ x w d cv cl hH hRx hA v s' hrun'
  letI : Who := Who.main
  obtain ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩ := hH
  obtain ⟨lb, b, vb, sc0, st, ρ, s, hb, hvb, hcur, hsc, hE, hV, hFV, hFL, hMF, hGL4, hAd, hPd, hInv, hrun,
    hS, hpos, hRoots, hActs, hLGx, hMLG, hCG, -⟩ := hA
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  obtain ⟨d', w', hd', -, -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
  rw [hd] at hd'; cases hd'
  obtain ⟨vb', hvb', sc0', -, -, -, -, hsc', hterm⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0 = sc0' := List.append_cancel_right (Option.some.inj hsc')
  subst e0
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  obtain ⟨hpa0, hpa1, hfa⟩ := Equiv.Corr.FactsF6.hA_of_inF6 hp d hdm
  have hokt : Equiv.Corr.termOkD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) vb.blk_term.1.2 = true :=
    Equiv.Corr.FactsF6.termOkD5_of_inF6 hp hdm hmem
  have hFP := Equiv.Corr.FactsF6.termOpdPtrOk_of_inF6 hp hdm hmem
  have hGl : ∀ g ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p),
      Equiv.Sim.InstrF4Mem.GlobalOpd m (EXP_Ident (ID_Global g)) :=
    fun g hg => Equiv.Sim.TermF4Edge.globalOpd_of_mem hC hg
  have hva := hR.va
  have hra := hR.retAttrs_empty hpa0
  have hpa' : cl.fn.paramAttrs.all (· == {}) = true := by
    simpa [List.all_eq_true] using hR.paramAttrs_empty hpa1
  have hnr : cl.fn.attrs.noreturn = false := Equiv.Corr.inertAttrsL.noreturn (hR.attrs_inert hfa)
  have hX : (blockStep (termB {} m (Module.call {} m) cl.f cl.fn ρ b.term)).run o s =
      .ret [] (.ok (.inr (.ret v)), s') := by
    rw [← hrun' (Module.call {} m), hrun (Module.call {} m),
      Equiv.Whole.RelF1.termB_indep (Y := Module.call {} m) hterm, Equiv.Whole.GlueF4.declFix_call]
  have hnd0 : (∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
        Equiv.Corr.termMentionsD y vb.blk_term.1.2 = false) ∧
      (∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d, ∀ b ∈ d.df_instrs.blks,
        Equiv.Whole.RelF4.phisMentionsD y b.blk_phis = false) := by
    refine ⟨fun y hy => ?_, fun y hy b hb => ?_⟩
    · have h' := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hmem
      simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff] at h'
      exact h'.2
    · have h' := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hb
      simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff] at h'
      exact h'.1.1
  have hterm' := Equiv.Whole.RelF4.termRel_mask hnd0.1 hnd0.2 hterm
  have hA : ∀ p q, Equiv.Bridge.PtrRel μ.ι p q → (q.addr? s.mem).isSome = true :=
    fun _ _ hp => Equiv.Sim.TermF3.ptrAddr_of_memRel hMF.inv.rel hMF.inv.wf.nonnull hp
  -- `argv` is not mentioned by the block's terminator
  have hargv : ∀ y, Equiv.Corr.termMentionsD y vb.blk_term.1.2 = true → Equiv.Corr.argvOf d ≠ some y := by
    intro y hy hey
    have hnm := Equiv.Corr.argvUnusedD_of (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hey
    rw [List.any_eq_false] at hnm
    exact hnm vb hmem (by simp [Equiv.Corr.blockMentionsD, hy])
  have hwt := hfacts.term
  generalize hvt : vb.blk_term.1.2 = vt at hterm' hokt hFP hargv
  generalize htt : b.term = t at hterm' hwt hX
  cases hterm' with
  | @ret dt e op hty hO =>
    simp only [LLVM2Lean.IR.Term.wf, FVM.FrontendKit.Check.bind_eq_ok,
      LLVM2Lean.IR.Opd.checkAll_eq_ok, FVM.FrontendKit.Check.allOk_eq_ok] at hwt
    obtain ⟨hops, -, -⟩ := hwt
    simp only [Equiv.Corr.termOkD5, Equiv.Corr.tatomD5, Bool.and_eq_true] at hokt
    have hp0 : Equiv.Corr.opdPtrOkD (dt, e) = true := by simpa [Equiv.Corr.termOpdsD] using hFP
    obtain ⟨dv, w', hav, hev, hrel, -⟩ :=
      Equiv.Sim.TermF5Edge.opd_eval5 (o := o) hE.1 hO hokt.2 hokt.1 hp0 hGL4 hGl
    have hv := hrel cl.fn.ty.ret hty (hops (op, cl.fn.ty.ret) (by simp [LLVM2Lean.IR.Term.opdTys]))
    have hca := Equiv.Sim.TermF5Edge.checkAttrs_run_tyD5 hv hokt.1
      s!"return value of @{cl.fn.name}" o s hA
    have hL' : (blockStep (termB {} m (Module.call {} m) cl.f cl.fn ρ (.ret (some op)))).run o s =
        (blockStep (leaveB cl.fn ρ (.ret w'))).run o s := by
      simp only [termB, FVM.blockStep_lift_bind, bind_assoc, hra]
      rw [hev, FVM.SemM.run_bind, hca]
      simp only [FVM.T.ret_bind, FVM.T.prepend_nil]
    obtain ⟨rfl, fr, hfr, hpop⟩ := leave_ret_inv hva hnr hpa' hra hFL (hL'.symm.trans hX)
    have hvt' : vb.blk_term = ((vb.blk_term.1.1, TERM_Ret (dt, e)), vb.blk_term.2) := by rw [← hvt]
    have hdv : Equiv.Whole.RunHypF3.RunsTo F
        (denote_terminator ((vb.blk_term.1.1, TERM_Ret (dt, e)), vb.blk_term.2)) st (.inr dv) st :=
      fun r _ k => Equiv.Sim.TermF5Edge.VRun_term_ret5 r _ _ e _ k st dv (by rw [hFV.2.1]; exact hav)
    have horg := TermStepF6.ptrOrigin_atomVal5 (locals st) genv (some dt) e dv hokt.2 hav
    refine ⟨?_, fun v' st' h => ?_⟩
    · -- the pairing clause of the returned pair (`RetValOk6V dv w' true`)
      intro v' st' h
      rw [hpt, hpst, hvt'] at h
      obtain ⟨he, -⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det h hdv
      cases he
      exact wildPairV_ret hC hGL4 hE hO hp0 hav hev hv horg
    rw [hpt, hpst] at h
    rw [hvt'] at h
    obtain ⟨he, -⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det h hdv
    cases he
    have hy : ∀ y, Equiv.Corr.mentionsD y e = true → Equiv.Corr.argvOf d ≠ some y :=
      fun y hy => hargv y (by simpa [Equiv.Corr.termMentionsD] using hy)
    have hgx : globals x.st = genv := by rw [hpst]; exact hFV.2.1
    refine liveValF6_popW (wild := true) ⟨fun pt hpt' => ?_, fun aid ha => ?_, fun aid ha hgc => ?_, fun aid ha => ?_⟩
      hMF.inv.wf hfr hpop
    · rcases horg pt hpt' with h | ⟨g, gv, hg, hlk, hp'⟩ | ⟨y, v', -, hl, hp'⟩
      · exact .inr (.inl h)
      · obtain ⟨pv, hlk', addr, aid, -, -, -, rfl, -⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL4 hg
        rw [hlk'] at hlk; cases hlk
        simp [dvPtrs] at hp'; subst hp'
        exact .inl ⟨aid, rfl⟩
      · exact hInv.1.1.1 y v' (by rw [hpst]; exact hl) pt hp'
    · obtain ⟨pt, hpt', hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
      rcases horg pt hpt' with h | ⟨g, gv, hg, hlk, hp'⟩ | ⟨y, v', -, hl, hp'⟩
      · rw [hpa] at h; cases h
      · obtain ⟨pv, hlk', addr, aid', b, base, k, rfl, hb, hk, hkind, -⟩ :=
          Equiv.Sim.TermF4Edge.genv_global hC hGL4 hg
        rw [hlk'] at hlk; cases hlk
        simp [dvPtrs] at hp'; subst hp'
        obtain rfl : aid' = aid := by simpa using hpa
        exact .inl ⟨b, base, k, hb, hk, hkind⟩
      · exact hInv.1.1.2.2.1 y v' (by rw [hpst]; exact hl) aid
          (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp')
    · obtain ⟨pt, hpt', hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
      rcases horg pt hpt' with h | ⟨g, gv, hg, hlk, hp'⟩ | ⟨y, v', hym, hl, hp'⟩
      · rw [hpa] at h; cases h
      · obtain ⟨pv, hlk', addr, aid', b, base, k, rfl, hb, hk, -, hlv, hh, hpad⟩ :=
          Equiv.Sim.TermF4Edge.genv_global hC hGL4 hg
        rw [hlk'] at hlk; cases hlk
        simp [dvPtrs] at hp'; subst hp'
        obtain rfl : aid' = aid := by simpa using hpa
        exact ⟨b, base, k, hb, hk, hlv, hh, hpad⟩
      · exact hInv.1.2.2.2.1 y v' (by rw [hpst]; exact hl) (hy y hym) aid
          (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp') hgc
    · obtain ⟨pt, hpt', hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
      rcases horg pt hpt' with h | ⟨g, gv, hg, hlk, hp'⟩ | ⟨y, v', hym, hl, hp'⟩
      · rw [hpa] at h; cases h
      · obtain ⟨pv, hlk', addr, aid', -, -, -, rfl, -⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL4 hg
        rw [hlk'] at hlk; cases hlk
        simp [dvPtrs] at hp'; subst hp'
        obtain rfl : aid' = aid := by simpa using hpa
        exact Equiv.Whole.RelF4.logG_global hg (by rw [hgx]; exact hlk')
          (by simp [dvAids, Equiv.Bridge.VPtr.aid?])
      · exact hLGx y v' (by rw [hpst]; exact hl) (hy y hym) aid
          (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp')
  | retVoid h0 =>
    obtain ⟨rfl, fr, hfr, hpop⟩ := leave_ret_inv hva hnr hpa' hra hFL hX
    have hvt' : vb.blk_term = ((vb.blk_term.1.1, TERM_Ret_void), vb.blk_term.2) := by rw [← hvt]
    have hdv : Equiv.Whole.RunHypF3.RunsTo F
        (denote_terminator ((vb.blk_term.1.1, TERM_Ret_void), vb.blk_term.2)) st
        (.inr Vellvm.Semantics.Denotation.NONE) st :=
      fun r _ k => .of_eq (VRun_term_ret_void r _ _ k st)
    refine ⟨fun v' st' h => ?_, fun v' st' h => ?_⟩
    · -- `ret void` returns `NONE` against `unit`: no pointer leaf to pair
      rw [hpt, hpst, hvt'] at h
      obtain ⟨he, -⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det h hdv
      cases he
      trivial
    rw [hpt, hpst] at h
    rw [hvt'] at h
    obtain ⟨he, -⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det h hdv
    cases he
    refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;>
      simp [Vellvm.Semantics.Denotation.NONE, dvPtrs, dvAids] at h
  | condBr _ _ _ => exact absurd hX (noInr_termB (by simp) (by simp) (by simp) (by simp) o s _ _ _)
  | br _ => exact absurd hX (noInr_termB (by simp) (by simp) (by simp) (by simp) o s _ _ _)
  | switch _ _ _ => exact absurd hX (noInr_termB (by simp) (by simp) (by simp) (by simp) o s _ _ _)
  | unreachable => exact absurd hX (noInr_termB (by simp) (by simp) (by simp) (by simp) o s _ _ _)

/-- `retProd6WRq` at the default request map `Rq6`: the statement `GlueF6FullParts` consumes. -/
theorem retProd6W (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) :
    TermStepF6.RetProd6 p ws m F genv o true :=
  retProd6WRq p ws m F genv o hC hp

end Steps

end Equiv.Whole.TermStepF6RetW
