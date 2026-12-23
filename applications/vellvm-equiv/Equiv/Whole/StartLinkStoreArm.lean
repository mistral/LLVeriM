import Equiv.Whole.StartLinkLoadArm
import Equiv.Whole.StartLinkStoreBody
import Equiv.Whole.StartLinkStoreReach

/-!
# The `store` arm (`MemCase QStore`) from its body: the glue

The `MemRen` is address-free.
The twin of `StartLinkLoadArm.memCase_load`. `memCase_store` proves
`StartLinkStepMem.MemCase QStore` from

* `storeBody_stmt` (StartLinkStoreBody): the `Inst.exec` bodies;
* `accessFreeL_stmt` (StartLinkStepMemProps): the fast path on both sides (`accessFree_pair`);
* `TopNPReachU_stmt` under `Hyp` and `ArgcFileOk` (StartLinkRelCtlArms): no `.noprov` register.

S1 at the written pointer is proved: `StartLinkStoreReach.wrStore_notDead` at
`RdStore`. The rest is static: `instL4` fixes the `store`'s shape (not volatile, not atomic,
`sp = {}`), and `Func.wf` gives `opdG` of both operands (`opdG_store`).
`memCase_store_of` plugs in `topNPReachU`. The inputs are `storeBody_stmt` and
`accessFreeL_stmt` (`StartLinkAFL.accessFreeL`). None is a premise of `startLink`/`e1okLinked`.
No `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkStoreArm
open Equiv.Whole.StartLinkStepMem
open Equiv.Whole.StartLinkRelCtlArms (TopNPReachU_stmt topNP_env)
open Equiv.Whole.StartLinkLoadArm (inst_wf_at)
set_option autoImplicit false

/-- An operand checked by `Opd.check` names only `m`'s globals (`opdG`). -/
theorem opdG_of_check {m : Module} {Γ : Ctx} {q : Opd} {ty : Ty}
    (hck : LLVM2Lean.IR.Opd.check m Γ q ty = .ok ()) : opdG m.globals.size q = true := by
  cases q with
  | loc _ => simp [opdG]
  | const cst =>
    simp only [LLVM2Lean.IR.Opd.check, FVM.FrontendKit.req] at hck
    have hwf : cst.wf m = true := by
      cases hq : cst.wf m
      · simp [hq] at hck
      · rfl
    exact constG_of_wf m cst hwf

/-- **Both operands of a `store` of `m` name only `m`'s globals** (`opdG`, from `Func.wf`). -/
theorem opdG_store {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat} {b : Block}
    (hb : fn.blocks[l]? = some b) {pc : Nat} {t : Ty} {v q : Opd} {al : Nat} {vol : Bool}
    {atm : Option Atomic} {sp : AccSpace}
    (hi : b.insts[pc]? = some (.store t v q al vol atm sp)) :
    opdG m.globals.size v = true ∧ opdG m.globals.size q = true := by
  obtain ⟨ws, hCW⟩ := hc.1
  obtain ⟨-, -, -, -, -, hW⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨Γ, hw⟩ := inst_wf_at hW hb hi
  have hok := (Equiv.Sim.Instr.Inst.wf_ok hw).1
  exact ⟨opdG_of_check (hok (v, t) (by simp [Inst.opdTys])),
    opdG_of_check (hok (q, .ptr sp.via) (by simp [Inst.opdTys]))⟩

/-- **`MemCase QStore`** (the `store` arm) from its body (`storeBody_stmt`), the fast path
(`accessFreeL_stmt`) and the registers (`TopNPReachU_stmt`, under `startLink_stmt`'s premises
`Hyp` and (h)). S1 at the written pointer is `wrStore_notDead` (proved). -/
theorem memCase_store (hB : StartLinkStoreBody.storeBody_stmt) (hAF : accessFreeL_stmt)
    (hTop : ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId)
      (args : M (List Val)) (o : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file →
      TopNPReachU_stmt m lm file f args o) :
    MemCase QStore := by
  intro p m lm file f args o h hAc δ Z sf xU xL fr st fn b i hP _hIn hx hfn hb hi hl4 hQ _hO hR
  letI : Who := Who.main
  obtain ⟨t, v, q, al, vol, atm, sp, rfl⟩ := hQ
  have hl4' := hl4
  simp only [Equiv.Corr.instL4, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    Option.isNone_iff_eq_none] at hl4'
  obtain ⟨⟨⟨⟨⟨ht, hv⟩, hq⟩, rfl⟩, rfl⟩, rfl⟩ := hl4'
  have hext : StartLinkWf.Ext m lm := ext_of_F4 h.inF4 h.corr h.link
  obtain ⟨hU, hL⟩ := accessFree_pair hAF h hP hR
  obtain ⟨hGv, hGq⟩ := opdG_store h.corr hfn hb hi
  refine StartLinkGenericArm.stepSim_of_body (I := SInv.top) hext hR hx hfn hb hi
    (fun cc hc => by cases hc) (fun _ _ _ _ _ hc => by cases hc) ?_
  refine StartLinkGenericArm.RRAt.instBody_store hU hL ?_
  exact hB _ _ δ _ _ _ fn fr.blk m.target lm.target fr.env t v q al Z xU.2 xL.2 ht hv hq hGv hGq
    (topNP_env (hTop p m lm file f args o h hAc) hP.1.1 hx) hR.st
    (fun q' l' s1 he => StartLinkStoreReach.wrStore_notDead h hAc hP
      ⟨fr, st, fn, b, t, v, q, al, false, none, {}, l', s1, hx, hfn, hb, hi, he⟩)

/-- **`MemCase QStore` with `topNPReachU` plugged in** (StartLinkByteReadReach). Open
inputs: `storeBody_stmt` and `accessFreeL_stmt` (`StartLinkAFL.accessFreeL`,
until it is on the base). -/
theorem memCase_store_of (hB : StartLinkStoreBody.storeBody_stmt) (hAF : accessFreeL_stmt) :
    MemCase QStore :=
  memCase_store hB hAF fun _ _ _ _ _ _ _ h hA => StartLinkByteReadReach.topNPReachU h hA

end Equiv.Whole.StartLinkStoreArm
