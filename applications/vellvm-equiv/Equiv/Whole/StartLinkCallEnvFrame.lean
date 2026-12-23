import Equiv.Whole.StartLinkStepKit

/-!
# StartLink R, `.call` arm: entering an environment frame (option (4))

A `.call c st` configuration steps by `init {} m c`
(`mstep_call`, FVM Machine/Frame.lean:182; `sem`'s `init`, Sem/Env.lean:192), which for a callee
that is not a defined function is pure (Sem/Frame.lean:1501-1514):

* `c.code = .decl d`: `m.decl? d`, then the environment frame
  `.env { decl := d, args := c.args, argTys := c.argTys, attrs := dc.attrs.meet c.site }`;
* `c.code = .block f l`: UB `"call: the callee is a block address"`.

Under the renaming the linked call target is `CallRel`-related (`StartLinkRel.CallRel`: same code,
arguments renamed, same site and, for a non-function callee, the same `argTys`), and `lm` extends
`m` (`StartLinkWf.Ext`, `ext_of_F4`), so the linked declaration `d` is the unlinked one. Hence the
two frames are related by `renCallFrame` (`renEnvFrame` renames only `args`) and the state is not
touched: `RR` for every side invariant `I`.

* `rr_init_decl`: the `.decl` case; it needs `m.decls[d]? = some dc` (else the unlinked side is
  `illFormed` while the linked one may find a start declaration at `d`).
* `rr_init_block`: the `.block` case, UB on both sides.
* `stepSim_of_RRAt_call`: `StepSim`'s three conclusions at a `.call` configuration from `RRAt` of
  `init` (the `.call` analogue of `StartLinkRelCtlArms.stepSim_of_RRAt`; the stack is kept).
* `stepSim_call_env`: the two cases at the machine, from `Rel` at `(.call ct st, sU)`.

No new hypothesis: `hext` is `ext_of_F4` of `stepSim_stmt`'s premises, `hc` is `MRel`'s `.call`
case. `hdc` (`m.decls[d]? = some dc`) is a lemma premise the `.call` arm discharges
at a reached configuration: a `.decl d` callee comes from a call instruction's `.external d`
operand of `m` (Step.lean:191), a declaration of `m`. It is not a `stepSim_stmt` premise.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen

namespace Equiv.Whole.StartLinkCallEnvFrame
open Equiv.Whole.StartLinkRel
set_option autoImplicit false

section
variable [Who] {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

/-- **A1, `.decl`**: entering the environment frame of declaration `d` under the renaming. -/
theorem rr_init_decl {m lm : Module} (hext : StartLinkWf.Ext m lm) {ct ct' : CallTarget}
    {d : DeclId} {dc : Decl} (hc : CallRel c.ren ct ct') (hd : ct.code = .decl d)
    (hdc : m.decls[d]? = some dc) :
    RR I c k δ startFn oU oL (fun cf cf' => cf' = renCallFrame c.ren cf)
      (IR.init (H := Mem) {} m ct : M CallFrame) (IR.init (H := Mem) {} lm ct') := by
  obtain ⟨hcode, hargs, hsite, hty⟩ := hc
  rw [hd] at hty
  have hd' : ct'.code = .decl d := hcode.trans hd
  have hdcL : lm.decls[d]? = some dc := hext.d _ _ hdc
  simp only [IR.init, hd, hd', Module.decl?, hdc, hdcL, pure_bind]
  refine RR.pure ?_
  simp [renCallFrame, renEnvFrame, hargs, hsite, hty]

/-- **A1, `.block`**: a block address is not callable; UB on both sides. -/
theorem rr_init_block {m lm : Module} {ct ct' : CallTarget} {f : FnId} {l : Label}
    (hc : CallRel c.ren ct ct') (hb : ct.code = .block f l) :
    RR I c k δ startFn oU oL (fun cf cf' => cf' = renCallFrame c.ren cf)
      (IR.init (H := Mem) {} m ct : M CallFrame) (IR.init (H := Mem) {} lm ct') := by
  have hb' : ct'.code = .block f l := hc.1.trans hb
  simp only [IR.init, hb, hb', ub]
  exact RR.throw _

end

/-! ## The machine step -/

theorem machineT_call (m : Module) (o : Orc) (ct : CallTarget) (st : List CallFrame) (s : St) :
    machineT {} m o (.call ct st, s) =
      (letI : Who := Who.main
       route <$> (((fun fr => .inl (.exec fr st)) <$> (IR.init (H := Mem) {} m ct : M CallFrame) :
         M (MState CallTarget CallFrame Ret ⊕ Ret)).run o s)) := rfl

/-- **The step simulation at a `.call` configuration from `RRAt` of `init`**: related frames give
`StepSim`'s three conclusions (the stack is kept, so `StackRel` carries over). -/
theorem stepSim_of_RRAt_call {m lm : Module} {oU oL : Orc} {I : SInv} {c : Cut} {k : Off}
    {δ : Nat} {Z : List (BlockId × Nat)} {startFn : FnId} {sf : FnFrame} {ct ct' : CallTarget}
    {st stL : List CallFrame} {sU sL : St}
    (hst : StackRel c.ren sf st stL)
    (h : letI : Who := Who.main
      RRAt I c k δ startFn oU oL (fun cf cf' => cf' = renCallFrame c.ren cf)
        (IR.init (H := Mem) {} m ct : M CallFrame) (IR.init (H := Mem) {} lm ct') Z sU sL) :
    (∀ l yU, machineT {} m oU (.call ct st, sU) = .ret l (.inl yU) →
      ∃ Z' yL, machineT {} lm oL (.call ct' stL, sL) = .ret l (.inl yL) ∧
        Rel c k δ Z' startFn sf yU yL) ∧
    (∀ l r, machineT {} m oU (.call ct st, sU) = .ret l (.inr r) →
      ∃ r', machineT {} lm oL (.call ct' stL, sL) = .ret l (.inr r') ∧
        r'.1 = r.1.map (renRet c.ren)) ∧
    (∀ d, machineT {} m oU (.call ct st, sU) = .div d →
      machineT {} lm oL (.call ct' stL, sL) = .div d) := by
  letI : Who := Who.main
  obtain ⟨hR, hD⟩ := h
  refine ⟨fun l yU hy => ?_, fun l r hy => ?_, fun d hy => ?_⟩
  · rw [machineT_call, SemM.run_map] at hy
    cases hrun : (IR.init (H := Mem) {} m ct : M CallFrame).run oU sU with
    | div d => rw [hrun] at hy; cases hy
    | ret l0 p =>
      obtain ⟨r, t⟩ := p
      rw [hrun, T.map_ret, T.map_ret] at hy
      obtain ⟨Z', r', t', hL, hrel, hs, _⟩ := hR l0 r t hrun
      refine ⟨Z', ?_⟩
      rw [machineT_call, SemM.run_map, hL, T.map_ret, T.map_ret]
      cases r with
      | error e => cases hy
      | ok a =>
        cases r' with
        | error e => exact hrel.elim
        | ok b =>
          simp only [ExRel] at hrel
          subst hrel
          cases hy
          exact ⟨_, rfl, ⟨hs, rfl, hst⟩⟩
  · rw [machineT_call, SemM.run_map] at hy
    cases hrun : (IR.init (H := Mem) {} m ct : M CallFrame).run oU sU with
    | div d => rw [hrun] at hy; cases hy
    | ret l0 p =>
      obtain ⟨r0, t⟩ := p
      rw [hrun, T.map_ret, T.map_ret] at hy
      obtain ⟨Z', r', t', hL, hrel, hs, _⟩ := hR l0 r0 t hrun
      rw [machineT_call, SemM.run_map, hL, T.map_ret, T.map_ret]
      cases r0 with
      | ok a => cases hy
      | error e =>
        cases r' with
        | ok b => exact hrel.elim
        | error e' =>
          simp only [ExRel] at hrel
          subst hrel
          cases hy
          exact ⟨_, rfl, rfl⟩
  · rw [machineT_call, SemM.run_map] at hy
    cases hrun : (IR.init (H := Mem) {} m ct : M CallFrame).run oU sU with
    | ret l0 p => rw [hrun, T.map_ret, T.map_ret] at hy; cases hy
    | div d0 =>
      rw [hrun] at hy
      cases hy
      rw [machineT_call, SemM.run_map, hD _ hrun]
      rfl

/-- **A1 at the machine**: a `Rel`-related `.call` of a declaration of `m`, or of a block address,
steps in lock-step (`StepSim`'s three conclusions at this configuration). -/
theorem stepSim_call_env {m lm : Module} (hext : StartLinkWf.Ext m lm) {oU oL : Orc}
    {c : Cut} {k : Off} {δ : Nat} {Z : List (BlockId × Nat)} {startFn : FnId} {sf : FnFrame}
    {ct : CallTarget} {st : List CallFrame} {sU : St} {xL : MCfg}
    (hR : Rel c k δ Z startFn sf (.call ct st, sU) xL)
    (hcode : (∃ d dc, ct.code = .decl d ∧ m.decls[d]? = some dc) ∨
      ∃ f l, ct.code = .block f l) :
    (∀ l yU, machineT {} m oU (.call ct st, sU) = .ret l (.inl yU) →
      ∃ Z' yL, machineT {} lm oL xL = .ret l (.inl yL) ∧ Rel c k δ Z' startFn sf yU yL) ∧
    (∀ l r, machineT {} m oU (.call ct st, sU) = .ret l (.inr r) →
      ∃ r', machineT {} lm oL xL = .ret l (.inr r') ∧ r'.1 = r.1.map (renRet c.ren)) ∧
    (∀ d, machineT {} m oU (.call ct st, sU) = .div d → machineT {} lm oL xL = .div d) := by
  letI : Who := Who.main
  obtain ⟨hs, hcfg⟩ := hR
  obtain ⟨mcL, sL⟩ := xL
  cases mcL with
  | exec _ _ => exact hcfg.elim
  | ret _ _ => exact hcfg.elim
  | call ct' stL =>
    obtain ⟨hc, hst⟩ := hcfg
    have hrr : RR SInv.top c k δ startFn oU oL (fun cf cf' => cf' = renCallFrame c.ren cf)
        (IR.init (H := Mem) {} m ct : M CallFrame) (IR.init (H := Mem) {} lm ct') := by
      rcases hcode with ⟨d, dc, hd, hdc⟩ | ⟨f, l, hb⟩
      · exact rr_init_decl hext hc hd hdc
      · exact rr_init_block hc hb
    exact stepSim_of_RRAt_call hst (hrr Z sU sL hs trivial)

end Equiv.Whole.StartLinkCallEnvFrame
