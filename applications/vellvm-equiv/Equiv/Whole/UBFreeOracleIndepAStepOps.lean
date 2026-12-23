import Equiv.Whole.UBFreeOracleIndepAStepKind
import Equiv.Whole.FnF4PtrLocalExamples

/-!
# Oracle independence (A): the piece `StepSimAOn .ops`, reduced to its two frame cases

The target is
`UBFreeOracleIndepAStepKind.StepSimAOn .ops`: this
file does not restate it. The reduction to `fnStep` follows `UBFreeOracleIndepAStepMem`'s
`UBFreeOracleIndepAStepMem`, whose `FnSim`/`machineT_fn` pattern is reused here.

* `exec_of_ops`: a machine state of kind `.ops` is a function frame `.exec (.fn fr) st`.
* `stepSimA_ops_of_fn : FnStepOpsStmt → StepSimAOn .ops`: such a state's machine step is
  `execK st <$> fnStep {} m fr`, so `StepSimAOn .ops` follows from `FnStepOpsStmt`, the same
  simulation stated on the run of `fnStep {} m fr` (`FnSim`).
* `fnStepOps_of_cases : InstCase → TermCase → FnStepOpsStmt`: at an `.ops` frame the function and
  the block exist, and either the instruction at `pc` exists and has `instKind .ops`
  (bin/icmp/cast/select/freeze/extract*/insert*/shuffle/gep), or there is none and the terminator
  has `termKind .ops` (br/condBr/switch/unreachable) (`lookup_of_ops`). `cases_of_fnStepOps` shows
  the two cases lose nothing.

The two cases are `Prop`s stated here and proved in their own files: `TermCase` in
`UBFreeOracleIndepAStepOpsTerm.termCase` and `InstCase` in
`UBFreeOracleIndepAStepOpsInst.instCase`, which also has `stepSimA_ops : StepSimAOn .ops`. The route
for both is a `SelfR (fun _ => True)`
fact for `fnStep {} m fr` at such frames (`RunSim.of_selfR` with `env_zero_of_libOk`): operand
evaluation through `RS.opdEval`, the pure operations through the `*_MG` lemmas, the gep base through
the registers' `NoNoprov` (from `InvOwn4`, `UBFreeOracleIndepAOps.noNoprov_of_vLive`) and `gepOkL`
(`noWrapGepL_of_setting`), and `freeze` excluded by `instL4 false`.

Notes for `TermCase` (`fnStep`'s terminator arm, `Sem/Step.lean:1250`):
* `condBr`/`switch` evaluate the condition with `(← c.eval ρ).asCond w why`, which is `Val.asInt`
  followed by `PVal.getDefined`; the B-side pattern is `UBFreeOracleIndepBFnStep.D.aa_asCond`
  (`BFnStep:254`). On the A side use `UBFreeOracleIndepAAlloc.RS.opdEval`, `RS.asInt` and
  `RS.getDefined` (`UBFreeOracleIndepAStep:112/120/128`), lifted with `RSI.of_RS`.
* `takeJump`'s block arguments go through `Opd.evalList` (`mapM` of `RS.opdEval`;
  `UBFreeOracleIndepAOps.keeps_opdEvalList` for the ownership side).
* `unreachable` is `ub`, so `SelfR.ub'` (`BWalk:169`).
* `ret` is `termKind .call`, not in this case.

Rule 6 is at the end: `@main` of `data/fn-call/fn_call_ptr_local.ll` at pc 4 (`add`) is `.ops`;
pc 0/1/2/3/5 are not, nor is a call state.

**Status: statements and proofs** of the reductions, with no `sorry`; the two
cases are proved in `UBFreeOracleIndepAStepOpsTerm` and `UBFreeOracleIndepAStepOpsInst`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepOps
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAAssemble Equiv.Whole.UBFreeOracleIndepACompose
open Equiv.Whole.UBFreeOracleIndepAStepKind
set_option autoImplicit false

/-! ## The frame-level statement -/

/-- **One `fnStep` at two oracles**: a run of `fnStep {} m fr` at `o` from `s` ends in `oom`, or
the run at `Orc.zero` from `s'` does, or the run at `Orc.zero` has the same events, a result related
by `ResRelU Eq` and a renamed final state. -/
def FnSim (m : Module) (fr : FnFrame) (o : Orc) (s s' : St) : Prop :=
  ∀ (l : List Event) (r : Except Outcome StepRes) (t : St),
    (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s = .ret l (r, t) →
      r = .error .oom ∨
        (∃ l' t', (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run Orc.zero s' =
          .ret l' (.error .oom, t')) ∨
        ∃ r' t', (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run Orc.zero s' =
          .ret l (r', t') ∧ ResRelU Eq r r' ∧ StRen t t'

/-- **`StepSimAOn .ops` at the frame**: `StepSimAOn .ops`'s premises at a function frame, with the
conclusion `FnSim` on `fnStep`. -/
def FnStepOpsStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String), UBFreeF4.Setting p m file →
    UBFreeOracleIndep.NoWrapGep p →
    ∀ (f : FnId) (args : M (List Val)), startL m file = some (f, args) →
    ∀ (o : Orc), LibOk m file o →
    ∀ (fr : FnFrame) (st : List CallFrame) (s s' : St),
      ReachL m f args o (.exec (.fn fr) st, s) → ReachL m f args Orc.zero (.exec (.fn fr) st, s') →
      stepKind m (.exec (.fn fr) st) = .ops → StRen s s' →
      InvOwn4 (.exec (.fn fr) st, s) → InvOwn4 (.exec (.fn fr) st, s') →
      FnSim m fr o s s'

/-! ## A `.ops` state is a function frame -/

/-- A machine state of kind `.ops` is a function frame. -/
theorem exec_of_ops {m : Module} {c : MState CallTarget CallFrame Ret} (h : stepKind m c = .ops) :
    ∃ fr st, c = .exec (.fn fr) st := by
  rcases c with ⟨c, st⟩ | ⟨fr, st⟩ | ⟨r, st⟩
  · simp [stepKind] at h
  · rcases fr with fr | e
    · exact ⟨fr, st, rfl⟩
    · simp only [stepKind] at h
      split at h
      · cases h
      · split at h
        · split at h <;> cases h
        · cases h
  · rcases st with _ | ⟨_, _⟩ <;> simp [stepKind] at h

/-! ## The machine step of a function frame -/

/-- The machine step of a function frame is the run of `fnStep`, rearranged by `execK`. -/
theorem machineT_fn (m : Module) (o : Orc) (fr : FnFrame) (st : List CallFrame) (s : St) :
    machineT {} m o (.exec (.fn fr) st, s) =
      FVM.route <$> (haveI : Who := Who.main;
        (FVM.execK st <$> (fnStep {} m fr : M StepRes) :
          M (MState CallTarget CallFrame Ret ⊕ Ret))).run o s := rfl

/-- **The reduction to the frame**: `FnStepOpsStmt` gives `StepSimAOn .ops`. -/
theorem stepSimA_ops_of_fn (h : FnStepOpsStmt) : StepSimAOn .ops := by
  intro p m file hs hg f args hst o hl x x' hx hx' h1 hk hr hi hi' l y hy
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at h1 hk hr
  subst h1
  obtain ⟨fr, st, rfl⟩ := exec_of_ops hk
  have hF := h p m file hs hg f args hst o hl fr st s s' hx hx' hk hr hi hi'
  rw [machineT_fn, SemM.run_map] at hy
  rw [machineT_fn, SemM.run_map]
  cases hrun : (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s with
  | div d =>
    rw [hrun] at hy
    cases hy
  | ret l0 q =>
    obtain ⟨r, t⟩ := q
    rw [hrun, T.map_ret, T.map_ret] at hy
    injection hy with hl hy
    subst hl
    subst hy
    rcases hF l0 r t hrun with hoom | ⟨l', t', hz⟩ | ⟨r', t', hz, hR, ht⟩
    · subst hoom
      exact .inl ⟨t, rfl⟩
    · refine .inr (.inl ⟨l', t', ?_⟩)
      rw [hz, T.map_ret, T.map_ret]
      rfl
    · refine .inr (.inr ⟨FVM.route (Except.map (FVM.execK st) r', t'), ?_, ?_⟩)
      · rw [hz, T.map_ret, T.map_ret]
      · cases r with
        | error e0 =>
          cases r' with
          | ok _ => exact hR.elim
          | error e1 => exact ⟨hR, ht⟩
        | ok a =>
          cases r' with
          | error _ => exact hR.elim
          | ok b =>
            cases hR
            rcases a with fr' | r0 | ⟨c0, su⟩
            · exact ⟨rfl, ht⟩
            · exact ⟨rfl, ht⟩
            · exact ⟨rfl, ht⟩

/-! ## The two frame cases -/

/-- At an `.ops` function frame, the function and the block exist, and either the instruction at
`pc` exists and is of kind `.ops`, or there is none and the terminator is of kind `.ops`. -/
theorem lookup_of_ops {m : Module} {fr : FnFrame} {st : List CallFrame}
    (h : stepKind m (.exec (.fn fr) st) = .ops) :
    ∃ fn b, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧
      ((∃ i, b.insts[fr.pc]? = some i ∧ instKind i = .ops) ∨
        (b.insts[fr.pc]? = none ∧ termKind b.term = .ops)) := by
  simp only [stepKind] at h
  split at h
  · cases h
  · rename_i fn hfn
    split at h
    · cases h
    · rename_i b hb
      split at h
      · rename_i i hi
        exact ⟨fn, b, hfn, hb, .inl ⟨i, hi, h⟩⟩
      · rename_i hi
        exact ⟨fn, b, hfn, hb, .inr ⟨hi, h⟩⟩

/-- **One case**: `FnStepOpsStmt` at a frame whose function and block exist and satisfy `P`. -/
def OpsCase (P : Block → Nat → Prop) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String), UBFreeF4.Setting p m file →
    UBFreeOracleIndep.NoWrapGep p →
    ∀ (f : FnId) (args : M (List Val)), startL m file = some (f, args) →
    ∀ (o : Orc), LibOk m file o →
    ∀ (fr : FnFrame) (st : List CallFrame) (s s' : St),
      ReachL m f args o (.exec (.fn fr) st, s) → ReachL m f args Orc.zero (.exec (.fn fr) st, s') →
      StRen s s' → InvOwn4 (.exec (.fn fr) st, s) → InvOwn4 (.exec (.fn fr) st, s') →
      ∀ (fn : Func) (b : Block), m.funcs[fr.fn]? = some fn →
        fn.blocks[fr.blk]? = some b → P b fr.pc →
        FnSim m fr o s s'

/-- The instruction case: the instruction at `pc` is of kind `.ops`. A `freeze` is of kind `.ops`
but not in `instL4 false` (F4 has `fr = false`), so at a reached F4 frame this case is vacuous for
it, not simulated. -/
abbrev InstCase : Prop := OpsCase (fun b pc => ∃ i, b.insts[pc]? = some i ∧ instKind i = .ops)
/-- The terminator case: there is no instruction at `pc`, and the terminator is of kind `.ops`. -/
abbrev TermCase : Prop := OpsCase (fun b pc => b.insts[pc]? = none ∧ termKind b.term = .ops)

/-- **The case split**: the two cases give `FnStepOpsStmt`. -/
theorem fnStepOps_of_cases (hI : InstCase) (hT : TermCase) : FnStepOpsStmt := by
  intro p m file hs hg f args hst o hl fr st s s' hx hx' hk hr hi hi'
  obtain ⟨fn, b, hfn, hb, h | h⟩ := lookup_of_ops hk
  · exact hI p m file hs hg f args hst o hl fr st s s' hx hx' hr hi hi' fn b hfn hb h
  · exact hT p m file hs hg f args hst o hl fr st s s' hx hx' hr hi hi' fn b hfn hb h

/-- **`StepSimAOn .ops` from its two cases.** -/
theorem stepSimA_ops_of_cases (hI : InstCase) (hT : TermCase) : StepSimAOn .ops :=
  stepSimA_ops_of_fn (fnStepOps_of_cases hI hT)

/-- **The cases lose nothing**: each is a consequence of `FnStepOpsStmt`. -/
theorem cases_of_fnStepOps (h : FnStepOpsStmt) : InstCase ∧ TermCase := by
  refine ⟨?_, ?_⟩
  · intro p m file hs hg f args hst o hl fr st s s' hx hx' hr hi hi' fn b hfn hb hP
    obtain ⟨i, hin, hik⟩ := hP
    refine h p m file hs hg f args hst o hl fr st s s' hx hx' ?_ hr hi hi'
    simp only [stepKind, hfn, hb, hin, hik]
  · intro p m file hs hg f args hst o hl fr st s s' hx hx' hr hi hi' fn b hfn hb hP
    obtain ⟨hin, htk⟩ := hP
    refine h p m file hs hg f args hst o hl fr st s s' hx hx' ?_ hr hi hi'
    simp only [stepKind, hfn, hb, hin, htk]

/-! ## Rule 6

`@main` (function 2, block 0) of `data/fn-call/fn_call_ptr_local.ll`
(`FnF4PtrLocalExamples.localM`) runs `alloca` (pc 0), `store` (pc 1), a call of the defined `@wr9`
(pc 2), `load` (pc 3) and `add` (pc 4), then `ret` (pc 5). -/

section Rule6
open Equiv.Whole.FnF4PtrLocalExamples (localM)

/-- A frame of `@main` of `fn_call_ptr_local.ll` at `pc`. -/
def opsMainAt (pc : Nat) : MState CallTarget CallFrame Ret :=
  .exec (.fn { fn := 2, blk := 0, pc := pc, env := #[] }) []

/-- Instance: the `add` frame is of kind `.ops`, and `lookup_of_ops` puts it in `InstCase`. -/
theorem ops_kind_add : stepKind localM (opsMainAt 4) = .ops := by decide +kernel

/-- The kinds of `@main`'s six steps: only the `add` is `.ops`. -/
theorem ops_kind_main : (List.range 6).map (fun pc => stepKind localM (opsMainAt pc)) =
    [.alloc, .mem, .call, .mem, .ops, .call] := by
  decide +kernel

theorem not_ops_alloca : stepKind localM (opsMainAt 0) ≠ .ops := by decide +kernel
theorem not_ops_store : stepKind localM (opsMainAt 1) ≠ .ops := by decide +kernel
theorem not_ops_call : stepKind localM (opsMainAt 2) ≠ .ops := by decide +kernel
theorem not_ops_load : stepKind localM (opsMainAt 3) ≠ .ops := by decide +kernel
theorem not_ops_ret : stepKind localM (opsMainAt 5) ≠ .ops := by decide +kernel

theorem not_ops_callState (c : CallTarget) (st : List CallFrame) :
    stepKind localM (.call c st) ≠ .ops := by
  simp [stepKind]

/-- Terminators: `ret` is `.call` (it leaves the frame), `br` and `unreachable` are `.ops`. -/
theorem termKind_ret (o : Option Opd) : termKind (.ret o) = .call := rfl
theorem termKind_br (j : Jump) : termKind (.br j) = .ops := rfl
theorem termKind_unreachable : termKind .unreachable = .ops := rfl

end Rule6

end Equiv.Whole.UBFreeOracleIndepAStepOps
