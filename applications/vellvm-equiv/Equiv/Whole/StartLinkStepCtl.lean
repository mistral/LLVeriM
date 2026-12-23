import Equiv.Whole.StartLinkRelCtlArms
import Equiv.Whole.StartLinkRelCtl
import Equiv.Whole.StartLinkStepMem
import Equiv.Whole.StartLinkByteReadReach
import Equiv.Whole.UBFreeOracleIndepAFnStepRetEnv

/-!
# The start link: `stepSim_stmt .ctl`, the instance

Option (4), address-free `MemRen`.

A configuration of class `.ctl` (`StartLinkRel.clsOf`) runs a defined function's frame, either at
an instruction of class `.ctl` (not a call, not a memory operation or intrinsic) or at its
terminator. `MRel` gives the linked frame `renFnFrame c.ren fr` over a `StackRel` stack, and
`StartLinkRelCtlArms.stepSim_of_RRAt` reduces `StepSim` to `RRAt` of the two `fnStep`s. The arms:

* an instruction other than `gep`: `rr_fnStep_inst` with `StartLinkRelCtlStep.rr_instBody`;
* a `gep`: `rr_fnStep_inst` with `rr_instBody_gep`. Its `hnp` (no `.noprov` register) is
  `topNP_env` of `StartLinkByteReadReach.topNPReachU` (under `Hyp` and (h)), its flag
  condition `NoWrapGepL m` (`StartLinkRelCtl.noWrapGepL_of_corrP`, from `NoWrapGep p`);
* `br`, `condBr`, `switch`, `unreachable`: `rr_fnStep_jump`;
* `ret`: `rrAt_fnStep_ret`. The plain-function facts are F4 class facts
  (`UBFreeOracleIndepAFnStep.varargs_of`, `attrs_of`), and `RetOk` is a reach fact: the memory
  frame from `StartLinkFramesU.framesU_of_hyp`, the activation from `ActsU_stmt` (below).

The static side facts: `Ext m lm` (`ext_of_F4`); `instL4`/`termL4` (`blockL4_of`); `opdG` of every
operand and jump argument from the module checker (`inst_opds_typed`, `term_opds_typed`,
`jump_typed`, then `constG_of_wf`; `c.g = m.globals.size` by `Cut.ofLink`). A reached function
frame is placed (`placedReach_of frameSteps_setting`): its function and block exist and
`pc ≤ insts.length`, so the `illFormed` default of `clsOf` never arises.

**`ActsU_stmt`** (reach fact, not a new hypothesis of any statement): at every reached unlinked
configuration running a function frame, `active` and `acts` are not empty. `activeActsU` proves it
(`StartLinkActsU.lean`). `stepSim_ctl_of_acts` takes it as an argument; `stepSim_ctl : stepSim_stmt .ctl` follows.
No `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel
open Equiv.Whole.StartLink (withStart startOf)

namespace Equiv.Whole.StartLinkStepCtl
open Equiv.Whole.StartLinkRelCtlArms
open Equiv.Whole.StartLinkStepMem (Hyp)
open Equiv.Whole.UBFreeOracleIndepAReach (InSetting)
set_option autoImplicit false

/-- **The activations at a reached function frame** (reach fact of the unlinked run; proof
`activeActsU`): the unlinked state has an active function and an activation. -/
def ActsU_stmt : Prop :=
  ∀ (m : Module) (f : FnId) (args : M (List Val)) (o : Orc) (fr : FnFrame) (st : List CallFrame)
    (s : St), InSetting m f args o → ReachL m f args o (.exec (.fn fr) st, s) →
      s.active ≠ [] ∧ s.acts ≠ []

/-! ## Static facts -/

/-- A checked operand names only the module's globals. -/
theorem opdG_of_hasTy {m : Module} {Γ : Ctx} {o : Opd} {t : Ty} (h : Opd.HasTy m Γ o t) :
    opdG m.globals.size o = true := by
  cases o with
  | loc _ => rfl
  | const cst =>
    simp only [Opd.HasTy] at h
    exact constG_of_wf m cst h.2.1

/-- Every jump of an F4 terminator is an edge's. -/
theorem edge_of_termJumps {Γ : Ctx} {t : Term} {j : Jump} (h : j ∈ termJumps t) :
    ∃ e ∈ t.edges Γ, e.jump = j := by
  refine ⟨⟨Γ, [], false, j⟩, ?_, rfl⟩
  cases t with
  | br j0 =>
    simp only [termJumps, List.mem_singleton] at h
    subst h
    simp [Term.edges]
  | condBr cc t0 e0 =>
    simp only [termJumps, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [Term.edges]
  | switch w cc d cs =>
    simp only [termJumps, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨p, hp, rfl⟩
    · simp [Term.edges]
    · simp only [Term.edges, List.mem_cons, List.mem_map]
      exact .inr ⟨p, hp, rfl⟩
  | ret _ => simp [termJumps] at h
  | invoke _ _ _ => simp [termJumps] at h
  | resume _ => simp [termJumps] at h
  | unreachable => simp [termJumps] at h
  | indirectbr _ _ => simp [termJumps] at h

/-- **The jump arguments of a checked terminator name only the module's globals.** -/
theorem opdG_jumps {m : Module} (hwf : m.wf = .ok ()) {g : FnId} {fn : Func} {l : Label}
    {b : Block} (hf : m.funcs[g]? = some fn) (hb : fn.blocks[l]? = some b) :
    ∀ j ∈ termJumps b.term, ∀ o ∈ j.args, opdG m.globals.size o = true := by
  intro j hj o ho
  obtain ⟨e, he, rfl⟩ := edge_of_termJumps (Γ := fn.endCtx l) hj
  obtain ⟨t, -, -, hlen, hargs, -⟩ := jump_typed hwf hf hb he
  have hfst : (e.jump.args.zip (t.params.drop e.extra.length)).map Prod.fst = e.jump.args :=
    List.map_fst_zip (by omega)
  rw [← hfst] at ho
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
  exact opdG_of_hasTy (hargs p hp)

/-- **The operands of a checked instruction name only the module's globals.** -/
theorem opdG_inst {m : Module} (hwf : m.wf = .ok ()) {g : FnId} {fn : Func} {l : Label}
    {b : Block} (hf : m.funcs[g]? = some fn) (hb : fn.blocks[l]? = some b) {pc : Nat} {i : Inst}
    (hi : b.insts[pc]? = some i) : ∀ o ∈ i.opdTys.map Prod.fst, opdG m.globals.size o = true := by
  intro o ho
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
  exact opdG_of_hasTy (inst_opds_typed hwf hf hb hi p hp)

/-- **The returned operand of a checked `ret` names only the module's globals.** -/
theorem opdG_ret {m : Module} (hwf : m.wf = .ok ()) {g : FnId} {fn : Func} {l : Label}
    {b : Block} (hf : m.funcs[g]? = some fn) (hb : fn.blocks[l]? = some b) {oo : Option Opd}
    (ht : b.term = .ret oo) : ∀ o, oo = some o → opdG m.globals.size o = true := by
  intro o ho
  subst ho
  have h := term_opds_typed hwf hf hb (o, fn.ty.ret) (by rw [ht]; simp [Term.opdTys])
  exact opdG_of_hasTy h

/-- A configuration of class `.ctl` runs a placed function frame at a `.ctl` instruction or at its
terminator. -/
theorem ctl_cases {m : Module} {fr : FnFrame} {fn : Func} {b : Block}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b) {st : List CallFrame}
    {s : St} (hcls : clsOf m (.exec (.fn fr) st, s) = .ctl) :
    (∃ i, b.insts[fr.pc]? = some i ∧ instCls i = .ctl) ∨ b.insts[fr.pc]? = none := by
  simp only [clsOf, hfn, hb] at hcls
  cases hi : b.insts[fr.pc]? with
  | none => exact .inr rfl
  | some i => rw [hi] at hcls; exact .inl ⟨i, rfl, hcls⟩

/-! ## The instance -/

/-- **`stepSim_stmt .ctl` from the activation reach fact** (`ActsU_stmt`, `activeActsU`). Every
other input is proved: `topNPReachU`, `framesU_of_hyp`,
`placedReach_of`, the F4 class facts and the module checker. -/
theorem stepSim_ctl_of_acts (hActs : ActsU_stmt) : stepSim_stmt .ctl := by
  intro p m lm file f args o h1 h2 h3 h4 h5 h6 hAc h7 h8 h9 h10
  have h : Hyp p m lm file f args o := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  intro δ Z sf xU xL hP _hIn hcls _hO hRel
  letI : Who := Who.main
  have hC : InSetting m f args o := StartLinkByteReadReach.inSetting_of_hyp h hAc
  have hm : Equiv.Corr.InF4L m :=
    Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 p h.inF4) h.inF4 h.sp h.corr
  have hwf : m.wf = .ok () := UBFreeOracleIndepAFnStepRet.wf_of_setting hC
  have hext : StartLinkWf.Ext m lm := ext_of_F4 h1 h3 h8
  have hR := hP.1
  obtain ⟨mcU, sU⟩ := xU
  obtain ⟨mcL, sL⟩ := xL
  -- the class `.ctl` configuration is a function frame
  cases mcU with
  | call c st => simp [clsOf] at hcls
  | ret r st => simp [clsOf] at hcls
  | exec cf st =>
  cases cf with
  | env e => simp [clsOf] at hcls
  | fn fr =>
  obtain ⟨hs, hcfg⟩ := hRel
  cases mcL with
  | call _ _ => exact hcfg.elim
  | ret _ _ => exact hcfg.elim
  | exec cfL stL =>
  obtain ⟨rfl, hst⟩ := hcfg
  -- the frame is placed
  obtain ⟨fn, hfn, b, hb, _hpc, _⟩ :=
    UBFreeOracleIndepAFnStepRetPlaced.placedReach_of
      UBFreeOracleIndepAFnStepRetEnv.frameSteps_setting m f args o hC fr st sU hR
  have hbl := UBFreeOracleIndepAFnStep.blockL4_of hm (Array.mem_of_getElem? hfn)
    (Array.mem_of_getElem? hb)
  have hcg : (Cut.ofLink m lm).g = m.globals.size := rfl
  refine stepSim_of_RRAt (I := SInv.top) (Z := Z) hst ?_
  rcases ctl_cases hfn hb hcls with ⟨i, hi, hc⟩ | hi
  · -- an instruction
    have hl4 : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) i = true :=
      List.all_eq_true.mp hbl.1 i (List.mem_of_getElem? hi)
    have hG : ∀ o ∈ i.opdTys.map Prod.fst, opdG (Cut.ofLink m lm).g o = true := by
      rw [hcg]; exact opdG_inst hwf hfn hb hi
    refine rr_fnStep_inst hext hfn hb hi hc ?_ Z sU sL hs trivial
    by_cases hgep : ∃ fl t b0 is as, i = .gep fl t b0 is as
    · obtain ⟨fl, t, b0, is, as, rfl⟩ := hgep
      have hnp := topNP_env (StartLinkByteReadReach.topNPReachU h hAc) hR rfl
      have hg : (fl.inbounds || !(fl.nusw || fl.nuw)) = true := by
        have := StartLinkRelCtl.noWrapGepL_of_corrP h3 h6 fn
          (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfn)) b
          (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)) _ (List.mem_of_getElem? hi)
        simpa [UBFreeOracleIndepB.gepOkL] using this
      exact StartLinkRelCtlStep.rr_instBody_gep {} m lm fn fr.blk rfl hnp _ fl t b0 is as hl4 hg hG
    · exact StartLinkRelCtlStep.rr_instBody {} m lm fn fr.blk rfl _ i hl4 hc
        (fun fl t b0 is as he => hgep ⟨fl, t, b0, is, as, he⟩) hG
  · -- a terminator
    cases hterm : b.term with
    | ret oo =>
      have hva := UBFreeOracleIndepAFnStep.varargs_of hm (Array.mem_of_getElem? hfn)
      obtain ⟨hpa, hra, -⟩ := UBFreeOracleIndepAFnStep.attrs_of hm (Array.mem_of_getElem? hfn)
      have hfr := StartLinkFramesU.framesU_of_hyp h hAc (.exec (.fn fr) st, sU) fr st hR rfl
      obtain ⟨ha, hac⟩ := hActs m f args o fr st sU hC hR
      have hG : ∀ o, oo = some o → opdG (Cut.ofLink m lm).g o = true := by
        rw [hcg]; exact opdG_ret hwf hfn hb hterm
      exact rrAt_fnStep_ret hext hfn hb hi hterm hbl.2 hG hva hpa hra hs ⟨hfr, ha, hac⟩
    | _ =>
      refine rr_fnStep_jump hext hfn hb hi hbl.2 ?_ (by intro cc hcc; rw [hterm] at hcc; cases hcc)
        Z sU sL hs trivial
      intro t ht _ j hj o ho
      rw [hcg]; subst ht; exact opdG_jumps hwf hfn hb j hj o ho

end Equiv.Whole.StartLinkStepCtl
