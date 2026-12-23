import Equiv.Whole.ArgvStrChainRet

/-!
# argc-drop C, case 5: the `tail` variant of the L bridge

`ArgvStrChainRet.machineT_ret_fn` is the machine step at a return into the frame
`callSusp {} fr c ws false` that a non-`tail` direct call suspends. F6 also admits a `tail` call
of a defined function when the caller has no `alloca` (`callOkD5`'s `ANN_tail` arm), and then
`fnStep` suspends `callSusp {} fr c ws true`. On the return, `fnResume` first reveals the caller's
frame (`hideFrame … false`, CallF3's `run_hideFrame`), so the state becomes
`s.setMem (s.hideMem false)`; the rest is as in the non-`tail` case.

* `fnResume_call_def_tail`: `fnResume` at `callSusp {} fr c ws true` for a plain result `w`
  (at the revealed state), for a caller with no `byval` parameter (`run_hideFrame`'s premise).
* `machineT_ret_fn_tail`: the machine step `.ret (.ret w) (.fn (callSusp … true) :: st)` to
  `.exec (.fn (resumeFr … w)) st` at `s.setMem (s.hideMem false)`.

Rule 6 for `machineT_ret_fn` is in `ArgvStrChainRetLExamples`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.ChainRet

open Equiv.Sim.CallF4 (CallF4)
open Equiv.Sim.CallF3 (PlainVS)

section L
variable [Who]

/-- **`fnResume` at a suspended direct `tail` call of a defined function** (F4's `CallF4`) on a
plain result `w`: the caller's frame is revealed, then the caller resumes after the call with `w`
bound. -/
theorem fnResume_call_def_tail {o : Orc} {m : Module} {fr : FnFrame} {caller : Func}
    {c : Call} {g : FnId} {fn : Func} {ws : List Val} {s0 s : St} {w : Val}
    (hf : m.funcs[fr.fn]? = some caller) (hbv : caller.paramAttrs.all (·.byval.isNone) = true)
    (hC : CallF4 (o := o) m fr.env c g fn ws s0)
    (hw : PlainVS (o := o) (s.setMem (s.hideMem false)) w) :
    (fnResume m (callSusp {} fr c ws true) (.ret w) : M (CallFrame ⊕ Ret)).run o s =
      .ret [] (.ok (.inl (.fn (resumeFr (callSusp {} fr c ws true) w))), s.setMem (s.hideMem false)) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨hce, hg, hfty, hva, hat, hattrs, hra, hmd, hcc, hfp, hfr, hlen, _, _⟩ := hC
  simp only at hce hfty hva hat hattrs hra hmd hcc hlen
  subst hce hattrs hra hmd hcc
  have hch : Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, none⟩ {} = 0 := by
    simp only [Call.copyCharge, byvalBytes]
    refine Equiv.Sim.L.byvalBytes_plain _ _ 0 ?_
    simpa [List.all_map] using hat
  simp only [fnResume, callSusp, hch, releaseCopies_zero, func?_of hf, pure_bind, ↓reduceIte]
  rw [run_bind_ret (Equiv.Sim.L.run_hideFrame hbv s)]
  simp only [callResult, Equiv.Sim.L.checkReturnedArgs_plain _ _ hat,
    Equiv.Sim.L.returnedArgsBad_plain _ _ hat]
  have h1 : ({} : CalleeLate).retdBad w = false := rfl
  have h2 : ({} : CalleeLate).why? w = none := rfl
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, bind_pure, pure_bind]
  rw [run_bind_ret (hw _ false)]
  rfl

end L

/-- **One machine step at a return into a suspended direct `tail` call of a defined function**: the
caller's frame is revealed (`hideFrame … false`), then it is popped and runs again after its `call`,
with `w` bound. -/
theorem machineT_ret_fn_tail {m : Module} {o : Orc} {fr : FnFrame} {caller : Func}
    {c : Call} {g : FnId} {fn : Func} {ws : List Val} {st : List CallFrame} {s0 s : St} {w : Val}
    (hf : m.funcs[fr.fn]? = some caller) (hbv : caller.paramAttrs.all (·.byval.isNone) = true)
    (hC : haveI : Who := Who.main; CallF4 (o := o) m fr.env c g fn ws s0)
    (hw : haveI : Who := Who.main; PlainVS (o := o) (s.setMem (s.hideMem false)) w) :
    machineT {} m o (.ret (.ret w) (.fn (haveI : Who := Who.main; callSusp {} fr c ws true) :: st), s) =
      .ret [] (.inl (.exec (.fn (resumeFr (haveI : Who := Who.main; callSusp {} fr c ws true) w)) st,
        s.setMem (s.hideMem false))) := by
  letI : Who := Who.main
  unfold machineT SemM.cstep
  simp only [mstep_ret_cons, SemM.run_map]
  change route <$> (fun p => (Except.map (FVM.retK st) p.fst, p.snd)) <$>
    (fnResume m (callSusp {} fr c ws true) (.ret w) : M (CallFrame ⊕ Ret)).run o s = _
  rw [fnResume_call_def_tail hf hbv hC hw]
  rfl

end Equiv.Whole.ArgvStrEq.ChainRet
