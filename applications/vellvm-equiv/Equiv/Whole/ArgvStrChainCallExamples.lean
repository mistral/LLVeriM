import Equiv.Whole.ArgvStrChainCall
import Equiv.Whole.ExamplesRunF1

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# argc-drop C, case 4: rule 6 for the L bridge

These are LLVM2Lean's own runs of callchain.ll (`ExamplesRunF1.callchainM`). Each run starts with
`@main`'s call at the zero oracle `o0`: `initModule`, then the call. Every run fact is checked by
kernel evaluation (`callDefB`, `initFnB`, `mustB`, `specB`).

**Instances**
* `cc_call_def`: after 3 machine steps, `@f` is at `%a = call i32 @g(i32 %x)`, two frames deep.
  `CallF4`'s premises hold there (direct, defined callee, `%x` a local bound to the integer 4), and
  the call is neither `tail` nor `musttail`. So `machineT_call_def` applies: the next configuration
  is the pending call of `@g` above `callSusp {} fr c ws false`, with the state unchanged.
* `cc_init_fn`: after 4 machine steps, the pending call of `@g` meets `machineT_init_fn`'s premises
  (`entryOKr`, no roots, `ArgsOKrP6 … true` and `NorecOK`). The machine enters `@g`'s block 0 with
  `runFr 0 0 0 vs.toArray`, at `enterSt`.

**Mutations**
* `ccMust_not_suspended` (`hmt : c.tail ≠ .musttail` is load-bearing): with `@f`'s call made
  `musttail`, at the same configuration the machine suspends `@f` with `tail = true`. That frame is
  not `callSusp {} fr c ws false` for any `ws`.
* `ccSpec_not_entered` (`hok : entryOKr … = true` is load-bearing): with `@g` made `speculatable`,
  `entryOKr` fails at the same pending call, and the machine's step is an error, not a continuing
  `.inl` step.

The helpers `intvB`, `argsLocB` and `callF4B` are the ones in case 5's
`ArgvStrChainRetLExamples`.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`decide +kernel`, no `ofReduceBool`).
-/

namespace Equiv.Whole.ArgvStrEq.ChainCallExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Sim.CallF4 (CallF4)
open Equiv.Sim.CallF3 (PlainVS)

/-- The zero oracle. -/
def o0 : Orc := ⟨fun _ => 0, fun _ => 0⟩

/-- LLVM2Lean's set-up of a function `f` with no arguments: `initModule`, then the call. -/
def setupOf (m : Module) (f : FnId) : M CallTarget := letI : Who := Who.main; do
  initModule m
  return { code := .fn f, args := [] }

/-- callchain.ll's LLVM2Lean module (`@g` = 0, `@f` = 1, `@main` = 2). -/
abbrev ccM : Module := Equiv.Whole.ExamplesRunF1.callchainM

/-- The configuration after `n` machine steps from `@main`'s call. -/
def cfgAt (m : Module) (n : Nat) : Exec.Halt Event MCfg MEnd × Unit :=
  Exec.run {} m (setupOf m 2) o0 (fun _ _ _ => ()) n ()

/-! ## Plain arguments and `CallF4` by evaluation -/

section
variable [Who]

/-- An integer that is not poison passes the plain checks of a result. -/
theorem plainV_intv {n : Nat} (nb : BitVec n) : Equiv.Sim.InstrF2.PlainV (.int n (.val nb)) :=
  fun what _ => by
    unfold checkAttrsAll
    simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl,
      ValMd.applyLeaf]
    intro h; exact absurd rfl h

end

/-- An integer value that is not poison. -/
def intvB : Val → Bool
  | .int _ (.val _) => true
  | _ => false

theorem plainVS_of_intvB {o : Orc} {s : St} {w : Val} (h : intvB w = true) :
    haveI : Who := Who.main; PlainVS (o := o) s w := by
  letI : Who := Who.main
  match w, h with
  | .int _ (.val nb), _ => intro what pend; rw [plainV_intv nb what pend]; rfl

/-- The arguments are locals bound in `ρ` to `ws`, pairwise. -/
def argsLocB (ρ : Env) : List Arg → List Val → Bool
  | [], [] => true
  | a :: as, w :: ws => (match a.val with
      | .loc l => decide (ρ[l]? = some w)
      | _ => false) && argsLocB ρ as ws
  | _, _ => false

theorem evalsTo_of_argsLocB {o : Orc} {s : St} {ρ : Env} :
    ∀ {as : List Arg} {ws : List Val}, argsLocB ρ as ws = true →
      ∀ (j : Nat) (a : Arg) (w : Val), as[j]? = some a → ws[j]? = some w →
        haveI : Who := Who.main; Equiv.Sim.InstrF4Mem.EvalsTo ρ a.val o s w
  | [], [], _, j, a, w, ha, _ => by simp at ha
  | a0 :: as, w0 :: ws, h, j, a, w, ha, hw => by
    letI : Who := Who.main
    simp only [argsLocB, Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hw
      subst ha hw
      split at h
      · rename_i l hl
        rw [hl]
        exact Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (Opd.eval_loc (of_decide_eq_true h.1))
      · simp at h
    | succ j =>
      simp only [List.getElem?_cons_succ] at ha hw
      exact evalsTo_of_argsLocB h.2 j a w ha hw
  | [], _ :: _, h, _, _, _, _, _ => by simp [argsLocB] at h
  | _ :: _, [], h, _, _, _, _, _ => by simp [argsLocB] at h

theorem argsLocB_len {ρ : Env} : ∀ {as : List Arg} {ws : List Val}, argsLocB ρ as ws = true →
    ws.length = as.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [argsLocB, Bool.and_eq_true] at h
    simp [argsLocB_len h.2]
  | [], _ :: _, h => by simp [argsLocB] at h
  | _ :: _, [], h => by simp [argsLocB] at h

/-- `CallF4`'s premises at a call site, with local arguments and non-poison integers. -/
def callF4B (m : Module) (ρ : Env) (c : Call) (ws : List Val) : Bool :=
  match c.callee with
  | .defined g => match m.funcs[g]? with
    | some fn => decide (fn.ty = c.fty) && !c.fty.varargs && c.args.all (fun a => a.attrs == {}) &&
        decide (c.attrs = {}) && decide (c.retAttrs = {}) && decide (c.md = {}) && c.cc.isNone &&
        fn.paramAttrs.all (· == {}) && decide (fn.retAttrs = {}) && argsLocB ρ c.args ws &&
        ws.all intvB
    | none => false
  | _ => false

theorem of_callF4B {o : Orc} {s : St} {m : Module} {ρ : Env} {c : Call} {ws : List Val}
    (h : callF4B m ρ c ws = true) :
    ∃ g fn, c.callee = .defined g ∧ haveI : Who := Who.main; CallF4 (o := o) m ρ c g fn ws s := by
  unfold callF4B at h
  split at h
  · rename_i g hg
    split at h
    · rename_i fn hfn
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        Option.isNone_iff_eq_none] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hty, hva⟩, hat⟩, hattrs⟩, hra⟩, hmd⟩, hcc⟩, hfp⟩, hfr⟩, hloc⟩, hpl⟩ := h
      letI : Who := Who.main
      exact ⟨g, fn, hg, ⟨hg, hfn, hty, hva, hat, hattrs, hra, hmd, hcc, hfp, hfr, argsLocB_len hloc,
        evalsTo_of_argsLocB hloc, fun w hw => plainVS_of_intvB (List.all_eq_true.1 hpl w hw)⟩⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- The local arguments' values in `ρ` (constants are dropped; `argsLocB` then fails). -/
def locVals (ρ : Env) (as : List Arg) : List Val :=
  as.filterMap fun a => match a.val with
    | .loc l => ρ[l]?
    | _ => none

/-! ## Instance: the suspending step (`machineT_call_def`) -/

/-- After `n` steps, a function frame is at a `call` whose premises `machineT_call_def` reads hold:
the caller has a suspended frame below it, the caller and its block exist, the instruction is `.call c`, `c` is neither `tail` nor `musttail`,
and `CallF4` holds at the arguments' values. -/
def callDefB (m : Module) (n : Nat) : Bool :=
  match cfgAt m n with
  | (.outOfFuel _ (.exec (.fn fr) st, _), _) =>
    match m.funcs[fr.fn]? with
    | some caller => match caller.blocks[fr.blk]? with
      | some b => match b.insts[fr.pc]? with
        | some (.call c) => !st.isEmpty && decide (c.tail ≠ .tail) && decide (c.tail ≠ .musttail) &&
            callF4B m fr.env c (locVals fr.env c.args)
        | _ => false
      | none => false
    | none => false
  | _ => false

theorem cc_callDefB : callDefB ccM 3 = true := by decide +kernel

/-- **Instance** (`machineT_call_def` on callchain.ll): after 3 machine steps, `@f` is at
`%a = call i32 @g(i32 %x)` above `@main`'s suspended frame. `CallF4`'s premises hold there, and
the call is neither `tail` nor `musttail`. `machineT_call_def` gives the machine's next
configuration: the pending call of `@g` with `ws` above `callSusp {} fr c ws false`, with no events
and the state unchanged. -/
theorem cc_call_def : ∃ evs fr st s caller b c g fn ws,
    cfgAt ccM 3 = (.outOfFuel evs (.exec (.fn fr) st, s), ()) ∧ st ≠ [] ∧
    ccM.funcs[fr.fn]? = some caller ∧ caller.blocks[fr.blk]? = some b ∧
    b.insts[fr.pc]? = some (.call c) ∧ c.callee = .defined g ∧
    (haveI : Who := Who.main; CallF4 (o := o0) ccM fr.env c g fn ws s) ∧
    c.tail ≠ .tail ∧ c.tail ≠ .musttail ∧
    machineT {} ccM o0 (.exec (.fn fr) st, s) =
      .ret [] (.inl (.call ⟨.fn g, ws, c.args.map (·.ty), {}⟩
        (.fn (callSusp {} fr c ws false) :: st), s)) := by
  have h := cc_callDefB
  unfold callDefB at h
  split at h
  · rename_i evs fr st s u hr
    split at h
    · rename_i caller hf
      split at h
      · rename_i b hb
        split at h
        · rename_i c hi
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            List.isEmpty_eq_false_iff] at h
          obtain ⟨⟨⟨hst, htl⟩, hmt⟩, hC⟩ := h
          obtain ⟨g, fn, hg, hC4⟩ := of_callF4B (o := o0) (s := s) hC
          exact ⟨evs, fr, st, s, caller, b, c, g, fn, _, by cases u; exact hr, hst, hf, hb, hi, hg,
            hC4, htl, hmt, machineT_call_def hf hb hi hC4 htl hmt⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## Instance: the entry step (`machineT_init_fn`) -/

/-- After `n` steps, the configuration is a pending call of a defined function with an empty site,
and `machineT_init_fn`'s premises hold: `entryOKr`, no roots, every argument passes its entry check
(`argOK`), and the callee is not active (so `NorecOK`). -/
def initFnB (m : Module) (n : Nat) : Bool :=
  match cfgAt m n with
  | (.outOfFuel _ (.call t _, s), _) =>
    match t.code with
    | .fn g => match m.funcs[g]? with
      | some fng => decide (t.site = {}) && entryOKr {} fng t.args {} &&
          !rootsNeeded {} fng {} t.args &&
          (argPairs fng.paramAttrs t.args).all (fun x => argOK x.1 x.2.forEntry) &&
          decide (g ∉ s.active)
      | none => false
    | _ => false
  | _ => false

theorem cc_initFnB : initFnB ccM 4 = true := by decide +kernel

/-- **Instance** (`machineT_init_fn` on callchain.ll): after 4 machine steps, `@g`'s call from
`@f` is pending. `entryOKr`, `rootsNeeded … = false`, `ArgsOKrP6 … true` and `NorecOK` hold there,
and `machineT_init_fn` gives the machine's next configuration: `@g` at block 0 with the arguments as
its registers, at `enterSt {} g (fng.attrs.meet {}) s1`. -/
theorem cc_init_fn : ∃ evs g vs tys st s1 fng,
    cfgAt ccM 4 = (.outOfFuel evs (.call ⟨.fn g, vs, tys, {}⟩ st, s1), ()) ∧
    ccM.funcs[g]? = some fng ∧ entryOKr {} fng vs {} = true ∧ rootsNeeded {} fng {} vs = false ∧
    Equiv.Whole.GlueF6ArgsW.ArgsOKrP6 s1.mem (argPairs fng.paramAttrs vs) true ∧
    NorecOK ccM g s1 ∧
    machineT {} ccM o0 (.call ⟨.fn g, vs, tys, {}⟩ st, s1) =
      .ret [] (.inl (.exec (.fn (runFr g 0 0 vs.toArray)) st,
        (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s1))) := by
  have h := cc_initFnB
  unfold initFnB at h
  split at h
  · rename_i evs t st s1 u hr
    split at h
    · rename_i g hc
      split at h
      · rename_i fng hg
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨hsite, hok⟩, hrn⟩, hA⟩, hna⟩ := h
        obtain ⟨code, vs, tys, site⟩ := t
        simp only at hc hsite hok hrn hA
        subst hc hsite
        have hA' : Equiv.Whole.GlueF6ArgsW.ArgsOKrP6 s1.mem (argPairs fng.paramAttrs vs) true :=
          fun x hx => Or.inl (Or.inl (hA x hx))
        have hnr : NorecOK ccM g s1 := NorecOK.of_not_mem hna
        exact ⟨evs, g, vs, tys, st, s1, fng, by cases u; exact hr, hg, hok, hrn, hA', hnr,
          machineT_init_fn hg hok hrn hA' hnr⟩
      · cases h
    · cases h
  · cases h

/-! ## Mutation: a `musttail` call -/

/-- callchain.ll with `@f`'s call of `@g` made `musttail` (`@f` = 1, block 0, instruction 0). -/
def ccMustM : Module :=
  let fs := ccM.funcs.modify 1 (fun fn => { fn with blocks := fn.blocks.modify 0 (fun b =>
      { b with insts := b.insts.modify 0 (fun i => match i with
        | .call c => .call { c with tail := .musttail }
        | i => i) }) })
  { ccM with funcs := fs }

/-- After `n` steps, a function frame is at a `musttail` call, and the machine's next step suspends
it with `tail = true`. -/
def mustB (m : Module) (n : Nat) : Bool :=
  match cfgAt m n with
  | (.outOfFuel _ (.exec (.fn fr) st, s), _) =>
    (match m.funcs[fr.fn]? with
     | some caller => match caller.blocks[fr.blk]? with
       | some b => match b.insts[fr.pc]? with
         | some (.call c) => decide (c.tail = .musttail)
         | _ => false
       | none => false
     | none => false) &&
    (match machineT {} m o0 (.exec (.fn fr) st, s) with
     | .ret _ (.inl (.call _ (.fn fr' :: _), _)) => fr'.tail
     | _ => false)
  | _ => false

theorem ccMust_mustB : mustB ccMustM 3 = true := by decide +kernel

/-- **Mutation** (`machineT_call_def`'s `hmt : c.tail ≠ .musttail` is load-bearing): in callchain.ll
with `@f`'s call of `@g` made `musttail`, at the same configuration after 3 steps the call is
`musttail`. Every suspended frame the machine pushes is not `callSusp {} fr c ws false`, for any
`ws`. -/
theorem ccMust_not_suspended : ∃ evs fr st s caller b c,
    cfgAt ccMustM 3 = (.outOfFuel evs (.exec (.fn fr) st, s), ()) ∧
    ccMustM.funcs[fr.fn]? = some caller ∧ caller.blocks[fr.blk]? = some b ∧
    b.insts[fr.pc]? = some (.call c) ∧ c.tail = .musttail ∧
    ∀ l t fr' st' s' (ws : List Val),
      machineT {} ccMustM o0 (.exec (.fn fr) st, s) = .ret l (.inl (.call t (.fn fr' :: st'), s')) →
      fr' ≠ (haveI : Who := Who.main; callSusp {} fr c ws false) := by
  have h := ccMust_mustB
  unfold mustB at h
  split at h
  · rename_i evs fr st s u hr
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · rename_i caller hf
      split at h1
      · rename_i b hb
        split at h1
        · rename_i c hi
          refine ⟨evs, fr, st, s, caller, b, c, by cases u; exact hr, hf, hb, hi,
            of_decide_eq_true h1, fun l t fr' st' s' ws he hfr => ?_⟩
          rw [he] at h2
          simp only at h2
          rw [hfr] at h2
          simp [callSusp] at h2
        · cases h1
      · cases h1
    · cases h1
  · cases h

/-! ## Mutation: a `speculatable` callee -/

/-- callchain.ll with `@g` (= 0) made `speculatable`, an attribute entry refuses
(`FnAttrs.unchecked`). -/
def ccSpecM : Module :=
  { ccM with funcs := ccM.funcs.modify 0 (fun fn => { fn with attrs := { fn.attrs with speculatable := true } }) }

/-- After `n` steps, a call of a defined function is pending, its `entryOKr` fails, and the
machine's step is an error. -/
def specB (m : Module) (n : Nat) : Bool :=
  match cfgAt m n with
  | (.outOfFuel _ (.call t st, s), _) =>
    (match t.code with
     | .fn g => match m.funcs[g]? with
       | some fng => !entryOKr {} fng t.args t.site
       | none => false
     | _ => false) &&
    (match machineT {} m o0 (.call t st, s) with
     | .ret _ (.inr (.error _, _)) => true
     | _ => false)
  | _ => false

theorem ccSpec_specB : specB ccSpecM 4 = true := by decide +kernel

/-- **Mutation** (`machineT_init_fn`'s `hok : entryOKr … = true` is load-bearing): in callchain.ll
with `@g` made `speculatable`, at the same pending call after 4 steps `entryOKr` fails. The
machine's step is not a continuing one: entering `@g` is refused. -/
theorem ccSpec_not_entered : ∃ evs t st s1 g fng,
    cfgAt ccSpecM 4 = (.outOfFuel evs (.call t st, s1), ()) ∧ t.code = .fn g ∧
    ccSpecM.funcs[g]? = some fng ∧ entryOKr {} fng t.args t.site = false ∧
    ∀ l x', machineT {} ccSpecM o0 (.call t st, s1) ≠ .ret l (.inl x') := by
  have h := ccSpec_specB
  unfold specB at h
  split at h
  · rename_i evs t st s1 u hr
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · rename_i g hc
      split at h1
      · rename_i fng hg
        simp only [Bool.not_eq_true'] at h1
        refine ⟨evs, t, st, s1, g, fng, by cases u; exact hr, hc, hg, h1, fun l x' he => ?_⟩
        rw [he] at h2; cases h2
      · cases h1
    · cases h1
  · cases h

end Equiv.Whole.ArgvStrEq.ChainCallExamples
