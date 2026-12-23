import Equiv.Whole.StartLinkRetFrame
import Equiv.Whole.StartLinkRelCtlArms
import Equiv.Whole.StartLinkHideFrame
import Equiv.Whole.UBFreeOracleIndepBResume
import Equiv.Whole.UBFreeOracleIndepAFnStep

/-!
# StartLink R, `.ret` class, function-frame arm: `fnResume` under the address-free renaming

The
resume of a suspended function frame `fr` with a result `r` (`fnResume`, Step.lean:1268), at
`StRen`-related states, for the frame shape and result an F4 run produces (`FrameF4 fr`, `r` not an
unwind; reach facts, `StartLinkRetFrame.frameF4_of_pair`):

* `releaseCopies 0` is `pure ()` (`copyCharge = 0`);
* the function is found on both sides (`m.funcs[fr.fn]?`, and `lm` through `Ext`);
* a `tail` call's frame is revealed (`hideFrame fn ρ false`): `rrAt_hideFrame`,
  at `v = false`, so its `hva` is vacuous (no `StartActNoVa_stmt`); the function has no `byval`
  parameter (`UBFreeOracleIndepAFnStep.attrs_of`);
* the call result passes `callResult` at a plain site (`R.callResult_plain`), i.e. three
  `applyPoison {}` (`R.checkAttrsAll_empty`): `polP` on each side, which the renaming keeps
  (`polP_ren`: only `meta_rel`, no address is paired);
* the frame continues after its call (`k = .inst`), with the value pushed: the linked frame is the
  renamed one (`Array.map_push`; `renLate` of the empty claims is empty).

`rrAt_fnResume : StartLinkRetFrame.FnResumeRR_stmt` is the interface to the machine glue
(`retFnCase_of_rr`). No new hypothesis, no `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkStepRetFn
open Equiv.Whole.UBFreeOracleIndepB (FrameF4)
open Equiv.Whole.StartLinkRelCtlArms (polP_ren RRAt.of_run)
open Equiv.Whole.StartLinkPrologue (polP run_applyPoison_empty)
set_option autoImplicit false

section
variable [Who] {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

/-- **The call result at a plain site under the renaming**: `checkAttrsAll` at empty attributes is
three `applyPoison {}`, each `polP` of the current memory, which `polP_ren` relates. -/
theorem rrAt_callResult_plain (v : Val) {Z : List (BlockId × Nat)} {sU sL : St}
    (hs : StRen c k δ Z startFn sU sL) :
    RRAt SInv.top c k δ startFn oU oL (fun a a' => a' = renVal c.ren a)
      (checkAttrsAll "call result" [{}, {}] {} v : M Val)
      (checkAttrsAll "call result" [{}, {}] {} (renVal c.ren v)) Z sU sL := by
  rw [UBFreeOracleIndepB.R.checkAttrsAll_empty, UBFreeOracleIndepB.R.checkAttrsAll_empty]
  refine RRAt.bind (Rv := fun a a' => a' = renVal c.ren a)
    (RRAt.of_run (run_applyPoison_empty sU v) (run_applyPoison_empty sL _) (polP_ren hs.mem v) hs
      trivial) fun a a' Z1 t t' ha hs1 _ => ?_
  subst ha
  refine RRAt.bind (Rv := fun a a' => a' = renVal c.ren a)
    (RRAt.of_run (run_applyPoison_empty t a) (run_applyPoison_empty t' _) (polP_ren hs1.mem a) hs1
      trivial) fun b b' Z2 t2 t2' hb hs2 _ => ?_
  subst hb
  exact RRAt.of_run (run_applyPoison_empty t2 b) (run_applyPoison_empty t2' _)
    (polP_ren hs2.mem b) hs2 trivial

/-- `fnResume` with a value, at an F4-shaped frame of a found function: the reveal of a `tail`
call's frame, the plain call result, the push. -/
theorem fnResume_ret_F4 {m : Module} {fr : FnFrame} {fn : Func} (hf : m.funcs[fr.fn]? = some fn)
    (hF : FrameF4 fr) (v : Val) :
    (fnResume m fr (.ret v) : M (CallFrame ⊕ Ret)) =
      if fr.tail = true then
        (hideFrame fn fr.env false >>= fun _ =>
          checkAttrsAll "call result" [{}, {}] {} v >>= fun w =>
            pure (Sum.inl (CallFrame.fn
              { fn := fr.fn, blk := fr.blk, pc := fr.pc + 1, env := fr.env.push w })))
      else
        (checkAttrsAll "call result" [{}, {}] {} v >>= fun w =>
          pure (Sum.inl (CallFrame.fn
            { fn := fr.fn, blk := fr.blk, pc := fr.pc + 1, env := fr.env.push w }))) := by
  obtain ⟨hk, hsa, hsr, hmd, harg, hcc, hcr, hcl⟩ := hF
  have hk' : fr.k = .inst := by
    cases h : fr.k with
    | inst => rfl
    | invoke n u => exact absurd h (hk n u)
  simp only [fnResume, hcc, releaseCopies_zero, func?_of hf, pure_bind, hcr, hcl,
    UBFreeOracleIndepB.R.callResult_plain v hsa hsr hmd harg, hk']

omit [Who] in
/-- The renamed frame keeps the F4 shape (`renLate` of the empty claims is empty). -/
theorem frameF4_ren {fr : FnFrame} (ren : BlockId → BlockId) (hF : FrameF4 fr) :
    FrameF4 (renFnFrame ren fr) := by
  obtain ⟨hk, hsa, hsr, hmd, harg, hcc, hcr, hcl⟩ := hF
  refine ⟨hk, hsa, hsr, hmd, harg, hcc, hcr, ?_⟩
  show renLate ren fr.calleeLate = {}
  rw [hcl]; rfl

/-- **The continuation after the reveal**: the call result and the push, under the renaming. -/
theorem rrAt_resumeK {fr : FnFrame} (v : Val) {Z : List (BlockId × Nat)} {sU sL : St}
    (hs : StRen c k δ Z startFn sU sL) :
    RRAt SInv.top c k δ startFn oU oL
      (fun y y' => match y, y' with
        | .inl cf, .inl cf' => cf' = renCallFrame c.ren cf
        | .inr r0, .inr r0' => r0' = renRet c.ren r0
        | _, _ => False)
      (checkAttrsAll "call result" [{}, {}] {} v >>= fun w =>
        (pure (Sum.inl (CallFrame.fn
          { fn := fr.fn, blk := fr.blk, pc := fr.pc + 1, env := fr.env.push w })) :
          M (CallFrame ⊕ Ret)))
      (checkAttrsAll "call result" [{}, {}] {} (renVal c.ren v) >>= fun w =>
        pure (Sum.inl (CallFrame.fn
          { fn := (renFnFrame c.ren fr).fn, blk := (renFnFrame c.ren fr).blk,
            pc := (renFnFrame c.ren fr).pc + 1, env := (renFnFrame c.ren fr).env.push w })))
      Z sU sL := by
  refine RRAt.bind (rrAt_callResult_plain v hs) fun w w' Z1 t t' hw hs1 _ => ?_
  subst hw
  refine RRAt.pure ?_ hs1 trivial
  simp only [renCallFrame, renFnFrame, Array.map_push]
  rfl

end

/-- **`fnResume` under the renaming** (the interface `FnResumeRR_stmt` of
`retFnCase_of_rr`): at `StRen`-related states, a found function's F4-shaped frame resumed with a
value, against its renaming resumed with the renamed value. -/
theorem rrAt_fnResume : StartLinkRetFrame.FnResumeRR_stmt := by
  intro m lm hext hm fr fn r hf hF hr c k δ startFn oU oL Z sU sL hs
  letI : Who := Who.main
  cases r with
  | unwind e => exact absurd rfl (hr e)
  | ret v =>
  have hfL : lm.funcs[(renFnFrame c.ren fr).fn]? = some fn := hext.f _ _ hf
  have hbv := (UBFreeOracleIndepAFnStep.attrs_of hm (Array.mem_of_getElem? hf)).2.2
  show RRAt _ _ _ _ _ _ _ _ (fnResume m fr (.ret v)) (fnResume lm (renFnFrame c.ren fr)
    (.ret (renVal c.ren v))) _ _ _
  rw [fnResume_ret_F4 hf hF v, fnResume_ret_F4 hfL (frameF4_ren c.ren hF)]
  have htl : (renFnFrame c.ren fr).tail = fr.tail := rfl
  rw [htl]
  split
  · refine RRAt.bind (Equiv.Whole.StartLinkHideFrame.rrAt_hideFrame hbv fr.env
      (renFnFrame c.ren fr).env false hs (by simp)) fun _ _ Z1 t t' _ hs1 _ => ?_
    exact rrAt_resumeK v hs1
  · exact rrAt_resumeK v hs

/-- **The `.ret` function-frame arm** (`StartLinkStepRet.RetFnCase`): the machine-level
`retFnCase_of_rr` (StartLinkRetFrame) at `rrAt_fnResume`. No premise beyond `RetFnCase`'s own. -/
theorem retFnCase : StartLinkStepRet.RetFnCase :=
  StartLinkRetFrame.retFnCase_of_rr rrAt_fnResume

end Equiv.Whole.StartLinkStepRetFn
