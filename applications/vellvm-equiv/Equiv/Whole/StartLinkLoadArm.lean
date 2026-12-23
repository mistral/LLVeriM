import Equiv.Whole.StartLinkLoadBody
import Equiv.Whole.StartLinkStepMem
import Equiv.Whole.Scope
import Equiv.Sim.Instr
import Equiv.Sim.CodeCall
import Equiv.Whole.StartLinkByteReadReach

/-!
# The `load` arm (`MemCase QLoad`) from its body: the glue

Option (4), address-free `MemRen`.
`memCase_load` proves `StartLinkStepMem.MemCase QLoad` from

* `loadBody_stmt` (StartLinkLoadBody): the pinned `Inst.exec` bodies;
* `accessFreeL_stmt` (StartLinkStepMemProps): the fast path on both sides (`accessFree_pair`);
* `byteReadReach_stmt RdLoad` (StartLinkStepMemProps; via
  `StartLinkByteReadReach.byteReadReach_rdLoad`): `ByteReadOk` at the loaded pointer;
* `TopNPReachU_stmt` under `Hyp` and `ArgcFileOk` (StartLinkRelCtlArms; via
  `topNPReachU`): no `.noprov` register.

The rest is static: `instL4` fixes the `load`'s shape (not volatile, `md = {}`, not atomic,
`sp = {}`), `Func.wf` gives `opdG` of the pointer operand (`Opd.check`'s `Const.wf`,
`StartLinkRel.constG_of_wf`), and `StartLinkGenericArm.stepSim_of_body` turns the pinned bodies into
`MemCase`'s three clauses. `memCase_load_of` plugs in `topNPReachU` and
`byteReadReach_rdLoad` (StartLinkByteReadReach), leaving `loadBody_stmt`, `accessFreeL_stmt` and
`ReadOffZ RdLoad`. The premises are the named internal `Prop`s above; none is new and none
is a premise of `startLink`/`e1okLinked`. No `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkLoadArm
open Equiv.Whole.StartLinkStepMem
open Equiv.Whole.StartLinkRelCtlArms (TopNPReachU_stmt topNP_env)
set_option autoImplicit false

/-- A well-formed function's instruction is well formed in some context (as
`ArgvStrEq.inst_wf_at`, without its module's imports). -/
theorem inst_wf_at {m : Module} {fn : Func} (hW : Func.wf m fn = .ok ()) {l : Nat} {b : Block}
    (hb : fn.blocks[l]? = some b) {pc : Nat} {i : Inst} (hi : b.insts[pc]? = some i) :
    ∃ Γ, LLVM2Lean.IR.Inst.wf m Γ i = .ok () := by
  have hw0 := (LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)).insts
  obtain ⟨isp, isr, hins⟩ := List.append_of_mem (List.mem_of_getElem? hi)
  rw [hins] at hw0
  exact ⟨_, (Equiv.Sim.Instr.wfList_cons (m := m) (Equiv.Sim.CodeCall.wfList_append hw0).2).1⟩

/-- **The pointer operand of a `load` of `m` names only `m`'s globals** (`opdG`, from `Func.wf`). -/
theorem opdG_load {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat} {b : Block}
    (hb : fn.blocks[l]? = some b) {pc : Nat} {t : Ty} {q : Opd} {al : Nat} {vol : Bool}
    {md : ValMd} {atm : Option Atomic} {sp : AccSpace}
    (hi : b.insts[pc]? = some (.load t q al vol md atm sp)) :
    opdG m.globals.size q = true := by
  obtain ⟨ws, hCW⟩ := hc.1
  obtain ⟨-, -, -, -, -, hW⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨Γ, hw⟩ := inst_wf_at hW hb hi
  have hck := (Equiv.Sim.Instr.Inst.wf_ok hw).1 (q, .ptr sp.via) (by simp [Inst.opdTys])
  cases q with
  | loc _ => simp [opdG]
  | const cst =>
    simp only [LLVM2Lean.IR.Opd.check, FVM.FrontendKit.req] at hck
    have hwf : cst.wf m = true := by
      cases hq : cst.wf m
      · simp [hq] at hck
      · rfl
    exact constG_of_wf m cst hwf

/-- **`MemCase QLoad`** (the `load` arm) from its body (`loadBody_stmt`), the fast path
(`accessFreeL_stmt`), the read site (`byteReadReach_stmt RdLoad`) and the registers
(`TopNPReachU_stmt`, under `startLink_stmt`'s premises `Hyp` and (h)). -/
theorem memCase_load (hB : StartLinkLoadBody.loadBody_stmt) (hAF : accessFreeL_stmt)
    (hRd : byteReadReach_stmt RdLoad)
    (hTop : ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId)
      (args : M (List Val)) (o : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file →
      TopNPReachU_stmt m lm file f args o) :
    MemCase QLoad := by
  intro p m lm file f args o h hAc δ Z sf xU xL fr st fn b i hP _hIn hx hfn hb hi hl4 hQ _hO hR
  letI : Who := Who.main
  obtain ⟨t, q, al, vol, md, atm, sp, rfl⟩ := hQ
  have hl4' := hl4
  simp only [Equiv.Corr.instL4, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    Option.isNone_iff_eq_none] at hl4'
  obtain ⟨⟨⟨⟨⟨ht, hq⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hl4'
  have hext : StartLinkWf.Ext m lm := ext_of_F4 h.inF4 h.corr h.link
  obtain ⟨hU, hL⟩ := accessFree_pair hAF h hP hR
  refine StartLinkGenericArm.stepSim_of_body (I := SInv.top) hext hR hx hfn hb hi
    (fun cc hc => by cases hc) (fun _ _ _ _ _ hc => by cases hc) ?_
  refine StartLinkGenericArm.RRAt.instBody_load hU hL ?_
  exact hB SInv.top _ _ δ _ _ _ fn fr.blk m.target lm.target fr.env t q al Z xU.2 xL.2 ht hq
    (opdG_load h.corr hfn hb hi) (topNP_env (hTop p m lm file f args o h hAc) hP.1.1 hx)
    hR.st trivial
    (fun q' l' s1 he => hRd p m lm file f args o h hAc δ Z sf xU xL hP hR q' t.storeSize
      ⟨fr, st, fn, b, t, q, al, false, {}, none, {}, l', s1, hx, hfn, hb, hi, he, rfl⟩)

/-- **`MemCase QLoad` with the discharges plugged in** (`StartLinkByteReadReach`:
`topNPReachU`, and `byteReadReach_rdLoad` modulo `ReadOffZ RdLoad`). Open inputs:
`loadBody_stmt`, `accessFreeL_stmt`, `ReadOffZ RdLoad`. -/
theorem memCase_load_of (hB : StartLinkLoadBody.loadBody_stmt) (hAF : accessFreeL_stmt)
    (hz : StartLinkByteReadReach.ReadOffZ RdLoad) : MemCase QLoad :=
  memCase_load hB hAF (StartLinkByteReadReach.byteReadReach_rdLoad hz)
    fun _ _ _ _ _ _ _ h hA => StartLinkByteReadReach.topNPReachU h hA

end Equiv.Whole.StartLinkLoadArm
