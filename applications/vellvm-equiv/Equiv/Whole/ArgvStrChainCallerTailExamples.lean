import Equiv.Whole.ArgvStrChainCallerExamples
import Equiv.Whole.ArgvStrOracle6Examples

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# Rule 6 for `CallSuspPin`'s tail clauses

`CallSuspPin o m fr c` (ArgvStrChainClauses) has two clauses that only bind at a `tail` call:
`tl = true → caller.paramAttrs.all (·.byval.isNone)` and `tl = true → hasAllocaL caller = false`
(the second one is case 5's `machineT_ret_fn_tail` clause, D-0021's F3 tail condition). At
`ptr_callee_out.ll` (ArgvStrChainCallerExamples) every suspended frame has `tl = false`, so both hold
vacuously there. The two argc programs use the `"todo"` file. The instance is at the real witness
oracle `oracleOf6 tailP tailM "todo"` (`oR`), through ArgvStrOracle6Examples; the mutations,
which are outside F6, run at stand-in oracles `oT`/`oB` of `oracleOf6`'s shape.

**Instance** (`argc_tail.ll`: `@main(i32 %argc, ptr %argv)` with no `alloca` and no `byval`
parameter does `%v = tail call i32 @get(i32 %argc)`):
* `tM_callSuspPin`: at **every** configuration reached at `oR`, every function frame below the top is
  `CallSuspPin oR tailM fr fr.site`, checked at the frame's own `tail` flag (`pinTB`, `tl := fr.tail`);
* `tM_tail_reached`: the run's 3rd configuration is a pending `.call` of `@get` above `@main`'s frame
  with `fr.tail = true`, so both tail clauses are read (`callSuspPin_tail`: no `byval`, and
  `hasAllocaL @main = false`).

The taps give F6 = 1, corrP ok, and `all_premises = 1` on `argc_tail.ll`, so the
program is inside F6.

**Mutation** (`aM_tail_not_pin`, the `alloca` clause is load-bearing): `argc_tail_alloca.ll` adds
`%p = alloca i32` to `@main`. The run's 4th configuration is the same pending `tail` call, with
`fr.tail = true`, but now `hasAllocaL @main = true`, so the reached frame is `CallSuspPin` at **no**
call (`not_callSuspPin_tail_alloca`). This program is outside F3 (D-0021: `tail` only in a function
without `alloca`), and so outside F6 (F6 = 0). That is the point of the mutation: the
clause is what keeps such a frame out of `CallerF6`.

**Mutation** (`bM_tail_not_pin`, the `byval` clause is load-bearing): in `argc_tail_byval.ll`,
`@main` passes its `alloca` `byval` to `@f(ptr byval(i32) align 4 %q)`, which has no `alloca` and
does `tail call i32 @get`. The run's 8th configuration (at `oB`, `oT` extended to the `alloca` and
the `byval` copy's ticks) is the pending call of `@get` above `@f`'s `tail` frame. There
`hasAllocaL @f = false`, so the `alloca` clause holds, but `@f` has a `byval` parameter, so the frame
is `CallSuspPin` at **no** call (`not_callSuspPin_tail_byval`). The program is outside every
fragment (`fn.paramAttrs.all (· = {})`, FragmentF3:747), which is where the clause is needed: a
`tail` call hides the caller's `byval` copies.

**Not here.** The mutations' `oT`/`oB` are not `oracleOf6 p m "todo"`: their programs are outside
F6, where `oracleOf6`'s witness property does not apply, and the clause fails at the frame for every
oracle (`∀ c, ¬ CallSuspPin _ _ fr c` is oracle-free once the frame is reached).

`callF4TB` / `of_callF4TB` extend ArgvStrChainCallerExamples' `callF4PB` (pointer arguments) to
integer arguments (`valB`); the integer case of `PlainVS` is `plainV_int`'s proof at any width.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`decide +kernel`, no `ofReduceBool`).
-/

namespace Equiv.Whole.ArgvStrChainCallerTailExamples

open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx (closedB)
open Equiv.Whole.ArgvStrChainCallerExamples (runG reachG_mem reach_of_runG argsLocB
  evalsTo_of_argsLocB argsLocB_len belowTop)
open Equiv.Sim.CallF4 (CallF4)

/-! ## The tail clauses, read -/

/-- **A pinned `tail` frame's caller** has no `byval` parameter and no `alloca`: `fr.tail` is the
pin's `tl` (`callSusp` sets it), so both tail clauses fire. -/
theorem callSuspPin_tail [Who] {o : Orc} {m : Module} {fr : FnFrame} {c : Call}
    (h : CallSuspPin o m fr c) (ht : fr.tail = true) :
    ∃ caller, m.funcs[fr.fn]? = some caller ∧
      caller.paramAttrs.all (·.byval.isNone) = true ∧ Equiv.Corr.hasAllocaL caller = false := by
  obtain ⟨fr0, g, fng, vs, tl, caller, b, s0, hfr, hf, hb, hi, hC, hby, hal⟩ := h
  have htl : tl = true := by rw [hfr] at ht; exact ht
  have hfn : fr.fn = fr0.fn := by rw [hfr]; rfl
  exact ⟨caller, hfn ▸ hf, hby htl, hal htl⟩

/-- **No pin at a `tail` frame whose caller has an `alloca`.** -/
theorem not_callSuspPin_tail_alloca [Who] {o : Orc} {m : Module} {fr : FnFrame} {caller : Func}
    (ht : fr.tail = true) (hf : m.funcs[fr.fn]? = some caller)
    (ha : Equiv.Corr.hasAllocaL caller = true) : ∀ c, ¬ CallSuspPin o m fr c := by
  intro c h
  obtain ⟨caller', hf', -, ha'⟩ := callSuspPin_tail h ht
  rw [hf] at hf'
  cases hf'
  rw [ha] at ha'
  cases ha'

/-- **No pin at a `tail` frame whose caller has a `byval` parameter.** -/
theorem not_callSuspPin_tail_byval [Who] {o : Orc} {m : Module} {fr : FnFrame} {caller : Func}
    (ht : fr.tail = true) (hf : m.funcs[fr.fn]? = some caller)
    (hb : caller.paramAttrs.all (·.byval.isNone) = false) : ∀ c, ¬ CallSuspPin o m fr c := by
  intro c h
  obtain ⟨caller', hf', hb', -⟩ := callSuspPin_tail h ht
  rw [hf] at hf'
  cases hf'
  rw [hb] at hb'
  cases hb'

/-! ## `CallF4` by evaluation, integer or pointer arguments -/

/-- An integer, or a pointer with provenance into a live block. -/
def valB (s : St) : Val → Bool
  | .int _ (.val _) => true
  | .ptr (.val q) => (s.mem.meta? q.blk).isSome
  | _ => false

theorem plainVS_of_valB [Who] {o : Orc} {s : St} {w : Val} (h : valB s w = true) :
    Equiv.Sim.CallF3.PlainVS (o := o) s w := by
  match w, h with
  | .int n (.val b), _ =>
    refine Equiv.Sim.CallF3.plainVS_of_plainV (fun what _ => ?_)
    unfold checkAttrsAll
    simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl,
      ValMd.applyLeaf]
    intro h; exact absurd rfl h
  | .ptr (.val q), h =>
    simp only [valB, Option.isSome_iff_exists] at h
    obtain ⟨k, hk⟩ := h
    exact Equiv.Sim.CallF3.plainVS_ptr hk

/-- `CallF4`'s premises at a call site with local integer or pointer arguments. -/
def callF4TB (m : Module) (ρ : Env) (c : Call) (ws : List Val) (s : St) : Bool :=
  match c.callee with
  | .defined g => match m.funcs[g]? with
    | some fn => decide (fn.ty = c.fty) && !c.fty.varargs && c.args.all (fun a => a.attrs == {}) &&
        decide (c.attrs = {}) && decide (c.retAttrs = {}) && decide (c.md = {}) && c.cc.isNone &&
        fn.paramAttrs.all (· == {}) && decide (fn.retAttrs = {}) && argsLocB ρ c.args ws &&
        ws.all (valB s)
    | none => false
  | _ => false

theorem of_callF4TB [Who] {o : Orc} {s : St} {m : Module} {ρ : Env} {c : Call} {ws : List Val}
    (h : callF4TB m ρ c ws s = true) : ∃ g fn, CallF4 (o := o) m ρ c g fn ws s := by
  unfold callF4TB at h
  split at h
  · rename_i g hg
    split at h
    · rename_i fn hfn
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        Option.isNone_iff_eq_none] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hty, hva⟩, hat⟩, hattrs⟩, hra⟩, hmd⟩, hcc⟩, hfp⟩, hfr⟩, hloc⟩, hpl⟩ := h
      exact ⟨g, fn, ⟨hg, hfn, hty, hva, hat, hattrs, hra, hmd, hcc, hfp, hfr, argsLocB_len hloc,
        evalsTo_of_argsLocB hloc, fun w hw => plainVS_of_valB (List.all_eq_true.1 hpl w hw)⟩⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! ## The pin as a check, at the frame's own `tail` flag -/

/-- `fr` is pinned at its own call, with `tl := fr.tail`: the instruction at its position is the
call `fr.site`, `CallF4` holds, `fr = callSusp {} fr fr.site fr.callArgs fr.tail`, and if `fr.tail`
the caller has no `byval` parameter and no `alloca`. -/
def pinTB (m : Module) (s : St) (fr : FnFrame) : Bool :=
  match m.funcs[fr.fn]? with
  | some caller => match caller.blocks[fr.blk]? with
    | some b => match b.insts[fr.pc]? with
      | some (.call c) => decide (c = fr.site) && callF4TB m fr.env c fr.callArgs s &&
          decide (fr = callSusp {} fr c fr.callArgs fr.tail) &&
          (!fr.tail || caller.paramAttrs.all (·.byval.isNone)) &&
          (!fr.tail || !Equiv.Corr.hasAllocaL caller)
      | _ => false
    | none => false
  | none => false

theorem pinT_of [Who] {o : Orc} {m : Module} {s : St} {fr : FnFrame} (h : pinTB m s fr = true) :
    CallSuspPin o m fr fr.site := by
  unfold pinTB at h
  split at h
  · rename_i caller hf
    split at h
    · rename_i b hb
      split at h
      · rename_i c hi
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨hc, hC⟩, hfr⟩, hby⟩, hal⟩ := h
        subst hc
        obtain ⟨g, fn, hC4⟩ := of_callF4TB (o := o) hC
        refine ⟨fr, g, fn, fr.callArgs, fr.tail, caller, b, s, hfr, hf, hb, hi, hC4, ?_, ?_⟩
        · intro ht; rcases hby with h' | h'
          · rw [ht] at h'; cases h'
          · exact h'
        · intro ht; rcases hal with h' | h'
          · rw [ht] at h'; cases h'
          · exact h'
      · cases h
    · cases h
  · cases h

/-- Every function frame below the top is pinned. -/
def pinsTB (m : Module) (y : MCfg) : Bool :=
  (belowTop y).all fun
    | .fn fr => pinTB m y.2 fr
    | .env _ => true

/-! ## The programs and the oracle -/

/-- `argc_tail_alloca.ll`: `argc_tail.ll` with `%p = alloca i32` first in `@main`. -/
def aM : Module := ll_file% "docs/hypotheses/argc-drop-pin-tail/argc_tail_alloca.ll"

/-- `oracleOf6`'s shape: the `argv` ticks 4 and 5 (`initTicks` is 4 for both modules), then the
mutation's `alloca` at tick 6. -/
def oT : Orc :=
  ⟨fun n => if n = 4 then Equiv.Whole.F6.argvLow else if n = 5 then Equiv.Whole.F6.argvLow + 2^33
    else if n = 6 then 2^20 else 0, fun _ => 0⟩

/-! ## Instance: `argc_tail.ll`, at `oracleOf6 tailP tailM "todo"`

`tailP`/`tailM` and the oracle facts are ArgvStrOracle6Examples': `tail_reach_mem` puts every
configuration reached at `oracleOf6` in the closed 40-step run at `oTR`, whose answers agree with
`oracleOf6` at every counter that run reads, and `tail_reach_of_oTR` is the converse. -/

open Equiv.Whole.ArgvStrEq.Oracle6Examples (tailP tailM oTR tail_reach_mem tail_reach_of_oTR)

/-- `oracleOf6`, LLVM2Lean's witness oracle for `argc_tail.ll`'s `"todo"` run. -/
noncomputable abbrev oR : Orc := Equiv.Whole.F6.oracleOf6 tailP tailM "todo"

/-- Every configuration of the run at `oTR` has its suspended frames pinned. -/
theorem tailM_runPins : (runG tailM 0 "todo" oTR 40).all (pinsTB tailM) = true := by decide +kernel

/-- **Instance**: at every configuration reached at `oracleOf6 tailP tailM "todo"`, every function
frame below the top is `CallSuspPin`, checked at the frame's own `tail` flag (`pinTB`,
`tl := fr.tail`). -/
theorem tM_callSuspPin [Who] :
    ∀ y, ReachL tailM 0 (argcArgsL "todo") oR y → ∀ fr, CallFrame.fn fr ∈ belowTop y →
      CallSuspPin oR tailM fr fr.site := by
  intro y hy fr hfr
  have hy' := List.all_eq_true.1 tailM_runPins y (tail_reach_mem y hy)
  exact pinT_of (List.all_eq_true.1 hy' _ hfr)

/-- The run's 3rd configuration: the pending call of `@get` above `@main`'s `tail` frame. -/
def tAt2 : Option MCfg := (runG tailM 0 "todo" oTR 40)[2]?

/-- `tAt2` is a pending `.call` of a defined function above a `tail` frame. -/
def tAt2B : Bool :=
  match tAt2 with
  | some (.call t (.fn fr :: _), _) => fr.tail && match t.code with
    | .fn _ => true
    | _ => false
  | _ => false

theorem tAt2B_true : tAt2B = true := by decide +kernel

/-- **A reached pending call above a pinned `tail` frame** (both tail clauses are read), at
`oracleOf6`: the run's 3rd configuration is `.call t (.fn fr :: st)` with `t.code = .fn g` and
`fr.tail = true`; `fr` is `CallSuspPin`, so (`callSuspPin_tail`) `@main` has no `byval` parameter
and no `alloca`. -/
theorem tM_tail_reached [Who] : ∃ t fr st s g,
    ReachL tailM 0 (argcArgsL "todo") oR (.call t (.fn fr :: st), s) ∧ t.code = .fn g ∧
    fr.tail = true ∧ CallSuspPin oR tailM fr fr.site ∧
    ∃ caller, tailM.funcs[fr.fn]? = some caller ∧
      caller.paramAttrs.all (·.byval.isNone) = true ∧ Equiv.Corr.hasAllocaL caller = false := by
  have h := tAt2B_true
  unfold tAt2B at h
  split at h
  · rename_i t fr st s h2
    simp only [Bool.and_eq_true] at h
    obtain ⟨ht, hc⟩ := h
    split at hc
    · rename_i g hg
      have hm : ((MState.call t (.fn fr :: st), s) : MCfg) ∈ runG tailM 0 "todo" oTR 40 :=
        List.mem_of_getElem? h2
      have hr := tail_reach_of_oTR (reach_of_runG hm)
      have hP := tM_callSuspPin _ hr fr (by simp [belowTop])
      exact ⟨t, fr, st, s, g, hr, hg, ht, hP, callSuspPin_tail hP ht⟩
    · cases hc
  · cases h

/-! ## Mutation: `argc_tail_alloca.ll` -/

/-- The mutation run's 4th configuration: the pending call of `@get` above `@main`'s `tail` frame,
whose function has an `alloca`. -/
def aAt3 : Option MCfg := (runG aM 0 "todo" oT 40)[3]?

/-- `aAt3` is a pending `.call` above a `tail` frame whose function has an `alloca`. -/
def aAt3B : Bool :=
  match aAt3 with
  | some (.call _ (.fn fr :: _), _) => fr.tail && match aM.funcs[fr.fn]? with
    | some caller => Equiv.Corr.hasAllocaL caller
    | none => false
  | _ => false

theorem aAt3B_true : aAt3B = true := by decide +kernel

/-- **Mutation** (the `alloca` clause is load-bearing): with an `alloca` in `@main`, the reached
`tail` frame below the pending call is `CallSuspPin` at **no** call. -/
theorem aM_tail_not_pin [Who] : ∃ t fr st s,
    ReachL aM 0 (argcArgsL "todo") oT (.call t (.fn fr :: st), s) ∧ fr.tail = true ∧
    ∀ c, ¬ CallSuspPin oT aM fr c := by
  have h := aAt3B_true
  unfold aAt3B at h
  split at h
  · rename_i t fr st s h3
    simp only [Bool.and_eq_true] at h
    obtain ⟨ht, ha⟩ := h
    split at ha
    · rename_i caller hf
      have hm : ((MState.call t (.fn fr :: st), s) : MCfg) ∈ runG aM 0 "todo" oT 40 :=
        List.mem_of_getElem? h3
      exact ⟨t, fr, st, s, reach_of_runG hm, ht, not_callSuspPin_tail_alloca ht hf ha⟩
    · cases ha
  · cases h

/-! ## Mutation: `argc_tail_byval.ll` -/

/-- `argc_tail_byval.ll`: `@main` passes its `alloca` `byval` to `@f(ptr byval(i32) align 4 %q)`,
which has no `alloca` and does `tail call i32 @get`. -/
def bM : Module := ll_file% "docs/hypotheses/argc-drop-pin-tail/argc_tail_byval.ll"

/-- `oT` extended to every tick from 6 on (`@main`'s `alloca`, then the `byval` copy). -/
def oB : Orc :=
  ⟨fun n => if n = 4 then Equiv.Whole.F6.argvLow else if n = 5 then Equiv.Whole.F6.argvLow + 2^33
    else if n ≥ 6 then 2^20 + (n - 6) * 2^12 else 0, fun _ => 0⟩

/-- The mutation run's 8th configuration: the pending call of `@get` above `@f`'s `tail` frame. -/
def bAt7 : Option MCfg := (runG bM 0 "todo" oB 40)[7]?

/-- `bAt7` is a pending `.call` above a `tail` frame whose function has a `byval` parameter and no
`alloca` (so only the `byval` clause fails). -/
def bAt7B : Bool :=
  match bAt7 with
  | some (.call _ (.fn fr :: _), _) => fr.tail && match bM.funcs[fr.fn]? with
    | some caller => !caller.paramAttrs.all (·.byval.isNone) && !Equiv.Corr.hasAllocaL caller
    | none => false
  | _ => false

theorem bAt7B_true : bAt7B = true := by decide +kernel

/-- **Mutation** (the `byval` clause is load-bearing): the reached `tail` frame of `@f`, whose
function has a `byval` parameter but no `alloca`, is `CallSuspPin` at **no** call. -/
theorem bM_tail_not_pin [Who] : ∃ t fr st s caller,
    ReachL bM 0 (argcArgsL "todo") oB (.call t (.fn fr :: st), s) ∧ fr.tail = true ∧
    bM.funcs[fr.fn]? = some caller ∧ Equiv.Corr.hasAllocaL caller = false ∧
    ∀ c, ¬ CallSuspPin oB bM fr c := by
  have h := bAt7B_true
  unfold bAt7B at h
  split at h
  · rename_i t fr st s h7
    simp only [Bool.and_eq_true] at h
    obtain ⟨ht, hb⟩ := h
    split at hb
    · rename_i caller hf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
      obtain ⟨hb, ha⟩ := hb
      have hm : ((MState.call t (.fn fr :: st), s) : MCfg) ∈ runG bM 0 "todo" oB 40 :=
        List.mem_of_getElem? h7
      exact ⟨t, fr, st, s, caller, reach_of_runG hm, ht, hf, ha,
        not_callSuspPin_tail_byval ht hf hb⟩
    · cases hb
  · cases h

end Equiv.Whole.ArgvStrChainCallerTailExamples
