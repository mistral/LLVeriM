import Equiv.Whole.ArgvStrChainCaller
import Equiv.Whole.ArgvStrLockExamples

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# Rule 6 for `CallerF6`'s frame pins

The L side of `CallerF6`'s `fn` arm is `CallSuspPin o m fr c` (ArgvStrChainClauses): the suspended
caller frame `fr` is `callSusp {} fr0 c vs tl` at `fr0`'s call instruction `c`, with `CallF4`
there. These are LLVM2Lean's own runs of `ptr_callee_out.ll` (`docs/hypotheses/argc-drop-ltap/`,
`@main` is function 2 and calls `@put(ptr %slot, ptr %x)` and `@get(ptr %slot)`), on the `"todo"`
file at the stand-in oracle `oP` of `oracleOf6`'s shape.

**Instance** (`pco_callSuspPin`): at **every** `ReachL` configuration of the run, every function
frame below the top is `CallSuspPin oP pcoM fr fr.site`: at its own position, the instruction is the
call `fr.site`, `CallF4` holds at `fr.env` with the pending arguments `fr.callArgs` (pointer
arguments into `@main`'s live `alloca` blocks), and `fr = callSusp {} fr fr.site fr.callArgs false`.
The closed run has 19 configurations; a caller frame is suspended at 9 of them, across both calls
(`pco_suspended`: the first `.call` pending above `@main`'s frame is one of them).

**Mutation** (`pco_pc_succ_not_pin`: the `pc` pin is load-bearing): the suspended frame of the first
call (`@put`, at `pc = 3`) moved to `pc + 1` sits at `%v = call i32 @get(ptr %slot)`, which is a
call too, but not the frame's site, so the moved frame is `CallSuspPin` at **no** call
(`callSuspPin_site`: `fr.site = c`).

**Not here.** The statement-level reached `CallerF6` instance (the `fn` arm with its `CallResumeF6`
at a reached Vellvm/L pair) is a separate instance. `oP` is not
`oracleOf6 p m "todo"`, as in `ArgvStrChainExamples`.

**Dedupe.** `startG?`, `runG`, `reachG_mem`, `pcoM`, `oP` are copies of `ArgvStrChainExamples`;
`argsLocB`, `evalsTo_of_argsLocB`,
`argsLocB_len` are copies of `ArgvStrChainCallExamples`. They are in this file's own
namespace, so both can be imported.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`decide +kernel`, no `ofReduceBool`).
-/

namespace Equiv.Whole.ArgvStrChainCallerExamples

open Equiv.Whole (ReachL mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx (step? step?_eq step?_of_eq trace closedB mem_trace)
open Equiv.Sim.CallF4 (CallF4)

/-! ## The run (copies of `ArgvStrChainExamples`'s) -/

/-- The start configuration of an argc run of function `f` at `file`, if the set-up returns. -/
def startG? (m : Module) (f : FnId) (file : String) (o : Orc) : Option MCfg :=
  match (mainSetupG m f (argcArgsL file)).run o St.init with
  | .ret _ (.ok c, s) => some (.call c rootStack, s)
  | _ => none

/-- The run's configurations in at most `fuel` steps. -/
def runG (m : Module) (f : FnId) (file : String) (o : Orc) (fuel : Nat) : List MCfg :=
  match startG? m f file o with
  | some x0 => trace m o fuel x0
  | none => []

/-- A closed run holds every reached configuration. -/
theorem reachG_mem {m : Module} {f : FnId} {file : String} {o : Orc} {fuel : Nat}
    (hc : closedB m o (runG m f file o fuel) = true) :
    ∀ y, ReachL m f (argcArgsL file) o y → y ∈ runG m f file o fuel := by
  intro y hy
  induction hy with
  | start heq =>
    unfold runG startG?
    rw [heq]
    exact mem_trace fuel _
  | step _ hs ih =>
    have := List.all_eq_true.mp hc _ ih
    rw [step?_of_eq hs] at this
    simpa using this

/-- `ptr_callee_out.ll`: `@main` (function 2) passes pointers to its `alloca`s to `@put` (0) and
`@get` (1). -/
def pcoM : Module := ll_file% "docs/hypotheses/argc-drop-ltap/ptr_callee_out.ll"

/-- `oracleOf6`'s shape: the `argv` ticks 6 and 7, then `@main`'s `alloca`s at ticks 8 and 9. -/
def oP : Orc :=
  ⟨fun n => if n = 6 then Equiv.Whole.F6.argvLow else if n = 7 then Equiv.Whole.F6.argvLow + 2^33
    else if n = 8 then 2^20 else if n = 9 then 2^20 + 64 else 0, fun _ => 0⟩

/-! ## `CallF4` by evaluation, pointer arguments -/

/-- The arguments are locals bound in `ρ` to `ws`, pairwise (copy of `ArgvStrChainCallExamples`'s). -/
def argsLocB (ρ : Env) : List Arg → List Val → Bool
  | [], [] => true
  | a :: as, w :: ws => (match a.val with
      | .loc l => decide (ρ[l]? = some w)
      | _ => false) && argsLocB ρ as ws
  | _, _ => false

section
variable [Who]

theorem evalsTo_of_argsLocB {o : Orc} {s : St} {ρ : Env} :
    ∀ {as : List Arg} {ws : List Val}, argsLocB ρ as ws = true →
      ∀ (j : Nat) (a : Arg) (w : Val), as[j]? = some a → ws[j]? = some w →
        Equiv.Sim.InstrF4Mem.EvalsTo ρ a.val o s w
  | [], [], _, j, a, w, ha, _ => by simp at ha
  | a0 :: as, w0 :: ws, h, j, a, w, ha, hw => by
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

omit [Who] in
theorem argsLocB_len {ρ : Env} : ∀ {as : List Arg} {ws : List Val}, argsLocB ρ as ws = true →
    ws.length = as.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [argsLocB, Bool.and_eq_true] at h
    simp [argsLocB_len h.2]
  | [], _ :: _, h => by simp [argsLocB] at h
  | _ :: _, [], h => by simp [argsLocB] at h

end

/-- A pointer with provenance into a block that exists in `s` (`plainVS_ptr`'s premise). -/
def ptrLiveB (s : St) : Val → Bool
  | .ptr (.val q) => (s.mem.meta? q.blk).isSome
  | _ => false

theorem plainVS_of_ptrLiveB [Who] {o : Orc} {s : St} {w : Val} (h : ptrLiveB s w = true) :
    Equiv.Sim.CallF3.PlainVS (o := o) s w := by
  match w, h with
  | .ptr (.val q), h =>
    simp only [ptrLiveB, Option.isSome_iff_exists] at h
    obtain ⟨k, hk⟩ := h
    exact Equiv.Sim.CallF3.plainVS_ptr hk

/-- `CallF4`'s premises at a call site with local pointer arguments into live blocks. -/
def callF4PB (m : Module) (ρ : Env) (c : Call) (ws : List Val) (s : St) : Bool :=
  match c.callee with
  | .defined g => match m.funcs[g]? with
    | some fn => decide (fn.ty = c.fty) && !c.fty.varargs && c.args.all (fun a => a.attrs == {}) &&
        decide (c.attrs = {}) && decide (c.retAttrs = {}) && decide (c.md = {}) && c.cc.isNone &&
        fn.paramAttrs.all (· == {}) && decide (fn.retAttrs = {}) && argsLocB ρ c.args ws &&
        ws.all (ptrLiveB s)
    | none => false
  | _ => false

theorem of_callF4PB [Who] {o : Orc} {s : St} {m : Module} {ρ : Env} {c : Call} {ws : List Val}
    (h : callF4PB m ρ c ws s = true) : ∃ g fn, CallF4 (o := o) m ρ c g fn ws s := by
  unfold callF4PB at h
  split at h
  · rename_i g hg
    split at h
    · rename_i fn hfn
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        Option.isNone_iff_eq_none] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hty, hva⟩, hat⟩, hattrs⟩, hra⟩, hmd⟩, hcc⟩, hfp⟩, hfr⟩, hloc⟩, hpl⟩ := h
      exact ⟨g, fn, ⟨hg, hfn, hty, hva, hat, hattrs, hra, hmd, hcc, hfp, hfr, argsLocB_len hloc,
        evalsTo_of_argsLocB hloc, fun w hw => plainVS_of_ptrLiveB (List.all_eq_true.1 hpl w hw)⟩⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! ## The pin as a check -/

/-- The frames below the top of a configuration. -/
def belowTop : MCfg → List CallFrame
  | (.call _ st, _) => st
  | (.exec _ st, _) => st
  | (.ret _ st, _) => st

/-- `fr` is pinned at its own call: the instruction at its position is the call `fr.site`, `CallF4`
holds at `fr.env` and the pending arguments `fr.callArgs` in `s`, and `fr` is `callSusp` of itself,
not `tail`. -/
def pinB (m : Module) (s : St) (fr : FnFrame) : Bool :=
  match m.funcs[fr.fn]? with
  | some caller => match caller.blocks[fr.blk]? with
    | some b => match b.insts[fr.pc]? with
      | some (.call c) => decide (c = fr.site) && callF4PB m fr.env c fr.callArgs s &&
          decide (fr = callSusp {} fr c fr.callArgs false)
      | _ => false
    | none => false
  | none => false

theorem pin_of [Who] {o : Orc} {m : Module} {s : St} {fr : FnFrame} (h : pinB m s fr = true) :
    CallSuspPin o m fr fr.site := by
  unfold pinB at h
  split at h
  · rename_i caller hf
    split at h
    · rename_i b hb
      split at h
      · rename_i c hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hc, hC⟩, hfr⟩ := h
        subst hc
        obtain ⟨g, fn, hC4⟩ := of_callF4PB (o := o) hC
        exact ⟨fr, g, fn, fr.callArgs, false, caller, b, s, hfr, hf, hb, hi, hC4, by simp, by simp⟩
      · cases h
    · cases h
  · cases h

/-- Every function frame below the top is pinned. -/
def pinsB (m : Module) (y : MCfg) : Bool :=
  (belowTop y).all fun
    | .fn fr => pinB m y.2 fr
    | .env _ => true

/-- The run is closed and every configuration's suspended frames are pinned. -/
def runPinsB (m : Module) (f : FnId) (file : String) (o : Orc) (fuel : Nat) : Bool :=
  closedB m o (runG m f file o fuel) && (runG m f file o fuel).all (pinsB m)

/-- **Every reached suspended caller frame is `CallSuspPin`** (from a closed run). -/
theorem pins_of [Who] {m : Module} {f : FnId} {file : String} {o : Orc} {fuel : Nat}
    (h : runPinsB m f file o fuel = true) :
    ∀ y, ReachL m f (argcArgsL file) o y → ∀ fr, CallFrame.fn fr ∈ belowTop y →
      CallSuspPin o m fr fr.site := by
  intro y hy fr hfr
  simp only [runPinsB, Bool.and_eq_true] at h
  have hy' := List.all_eq_true.1 h.2 y (reachG_mem h.1 y hy)
  exact pin_of (List.all_eq_true.1 hy' _ hfr)

/-! ## Instance: `ptr_callee_out.ll` -/

theorem pco_runPins : runPinsB pcoM 2 "todo" oP 40 = true := by decide +kernel

/-- **Instance**: at every reached configuration of `ptr_callee_out.ll`'s `"todo"` run (at `oP`),
every function frame below the top is `CallSuspPin oP pcoM fr fr.site`. -/
theorem pco_callSuspPin [Who] :
    ∀ y, ReachL pcoM 2 (argcArgsL "todo") oP y → ∀ fr, CallFrame.fn fr ∈ belowTop y →
      CallSuspPin oP pcoM fr fr.site :=
  pins_of pco_runPins

/-- The number of reached configurations with a suspended function frame (non-vacuity). -/
theorem pco_suspended_count :
    ((runG pcoM 2 "todo" oP 40).filter fun y =>
      (belowTop y).any fun | .fn _ => true | .env _ => false).length = 9 := by
  decide +kernel

/-- The run's 6th configuration: the pending call of `@put` above `@main`'s suspended frame. -/
def at5 : Option MCfg := (runG pcoM 2 "todo" oP 40)[5]?

/-- `at5` is a pending `.call` of a defined function with a function frame below it. -/
def at5B : Bool :=
  match at5 with
  | some (.call t (.fn _ :: _), _) => match t.code with
    | .fn _ => true
    | _ => false
  | _ => false

theorem at5B_true : at5B = true := by decide +kernel

theorem reachG_of_mem {m : Module} {f : FnId} {file : String} {o : Orc} :
    ∀ (fuel : Nat) (x0 : MCfg), ReachL m f (argcArgsL file) o x0 →
      ∀ y ∈ trace m o fuel x0, ReachL m f (argcArgsL file) o y
  | 0, x0, h0, y, hy => by simp [trace] at hy; subst hy; exact h0
  | n + 1, x0, h0, y, hy => by
    simp only [trace, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h0
    · split at hy
      · rename_i l z hz
        exact reachG_of_mem n z (.step h0 (step?_eq hz)) y hy
      · cases hy

theorem reach_of_runG {m : Module} {f : FnId} {file : String} {o : Orc} {fuel : Nat} {y : MCfg}
    (h : y ∈ runG m f file o fuel) : ReachL m f (argcArgsL file) o y := by
  unfold runG at h
  split at h
  · rename_i x0 hx0
    unfold startG? at hx0
    split at hx0
    · rename_i l c s heq
      cases hx0
      exact reachG_of_mem fuel _ (.start heq) y h
    · cases hx0
  · cases h

/-- **A reached pending call above a pinned caller** (the instance is not vacuous): the run's 6th
configuration is `.call t (.fn fr :: st)` with `t.code = .fn g`, and `fr` is `CallSuspPin`. -/
theorem pco_suspended [Who] : ∃ t fr st s g, ReachL pcoM 2 (argcArgsL "todo") oP (.call t (.fn fr :: st), s) ∧
    t.code = .fn g ∧ CallSuspPin oP pcoM fr fr.site := by
  have h := at5B_true
  unfold at5B at h
  split at h
  · rename_i t fr st s h5
    split at h
    · rename_i g hg
      have hm : ((MState.call t (.fn fr :: st), s) : MCfg) ∈ runG pcoM 2 "todo" oP 40 :=
        List.mem_of_getElem? h5
      have hr := reach_of_runG hm
      exact ⟨t, fr, st, s, g, hr, hg, pco_callSuspPin _ hr fr (by simp [belowTop])⟩
    · cases h
  · cases h

/-! ## Mutation: the `pc` pin -/

/-- **The pin fixes the site**: a `CallSuspPin` frame's pending site is the pinned call. -/
theorem callSuspPin_site [Who] {o : Orc} {m : Module} {fr : FnFrame} {c : Call}
    (h : CallSuspPin o m fr c) : fr.site = c := by
  obtain ⟨fr0, -, -, -, -, -, -, -, rfl, -⟩ := h
  rfl

/-- The frame at `pc + 1` sits at a call other than its site (or at no call). -/
def offSiteB (m : Module) (fr : FnFrame) : Bool :=
  match m.funcs[fr.fn]? with
  | some caller => match caller.blocks[fr.blk]? with
    | some b => match b.insts[fr.pc]? with
      | some (.call c) => decide (c ≠ fr.site)
      | _ => true
    | none => true
  | none => true

theorem not_pin_of_offSite [Who] {o : Orc} {m : Module} {fr : FnFrame} (h : offSiteB m fr = true) :
    ∀ c, ¬ CallSuspPin o m fr c := by
  intro c hP
  have hs := callSuspPin_site hP
  obtain ⟨caller, b, hf, hb, hi⟩ := hP.inst
  simp only [offSiteB, hf, hb, hi, decide_eq_true_eq] at h
  exact h hs.symm

/-- `at5`'s suspended frame moved to `pc + 1`, and the check that it is off its site at a call. -/
def at5MutB : Bool :=
  match at5 with
  | some (.call _ (.fn fr :: _), _) =>
    offSiteB pcoM { fr with pc := fr.pc + 1 } &&
      (match pcoM.funcs[fr.fn]?.bind (·.blocks[fr.blk]?) |>.bind (·.insts[fr.pc + 1]?) with
       | some (.call _) => true
       | _ => false)
  | _ => false

theorem at5MutB_true : at5MutB = true := by decide +kernel

/-- **Mutation** (the `pc` pin is load-bearing): `@main`'s frame suspended at `@put`'s call, moved to
`pc + 1`, sits at `@get`'s call, and is `CallSuspPin` at no call, while the frame itself is pinned. -/
theorem pco_pc_succ_not_pin [Who] : ∃ t fr st s, ReachL pcoM 2 (argcArgsL "todo") oP (.call t (.fn fr :: st), s) ∧
    CallSuspPin oP pcoM fr fr.site ∧
    (∃ caller b c', pcoM.funcs[fr.fn]? = some caller ∧ caller.blocks[fr.blk]? = some b ∧
      b.insts[fr.pc + 1]? = some (.call c')) ∧
    ∀ c, ¬ CallSuspPin oP pcoM { fr with pc := fr.pc + 1 } c := by
  have h := at5MutB_true
  unfold at5MutB at h
  split at h
  · rename_i t fr st s h5
    simp only [Bool.and_eq_true] at h
    obtain ⟨hoff, hcall⟩ := h
    have hm : ((MState.call t (.fn fr :: st), s) : MCfg) ∈ runG pcoM 2 "todo" oP 40 :=
      List.mem_of_getElem? h5
    have hr := reach_of_runG hm
    refine ⟨t, fr, st, s, hr, pco_callSuspPin _ hr fr (by simp [belowTop]), ?_,
      not_pin_of_offSite hoff⟩
    cases hf : pcoM.funcs[fr.fn]? with
    | none => simp [hf] at hcall
    | some caller =>
      cases hb : caller.blocks[fr.blk]? with
      | none => simp [hf, hb] at hcall
      | some b =>
        cases hi : b.insts[fr.pc + 1]? with
        | none => simp [hf, hb, hi] at hcall
        | some i =>
          cases i <;> simp [hf, hb, hi] at hcall
          rename_i c'
          exact ⟨caller, b, c', rfl, hb, hi⟩
  · cases h

end Equiv.Whole.ArgvStrChainCallerExamples
