import Equiv.Whole.ArgvStrAccessFreeAsm
import Equiv.Whole.ArgvStrAccessFreeTermExamples
import Equiv.Whole.ArgvStrSimExamples
import Equiv.Whole.MemPtrsEntryF6Examples

/-!
# Rule 6 for the assembly of `FreeArms`

**Instances.**
- `freeFnStepInst_mainargs`: the generic arm at `mainargs.ll` (`ret i32 %argc`), which has no
  instruction (kernel-checked), so no premise is left there.
- `freeArms_mainargs`: `freeArms_of_ctxI` at `mainargs.ll` (`inF6_mainargs`, `corrP_mainargs`).
- `accessFree_mainargs`: `FreeMS` and `accessFree` at every `ReachL` configuration of
  `mainargs.ll`'s `"todo"` run, at any oracle (`accessFree_reachL` at `freeArms_mainargs`).
- `mainargs_run` / `accessFree_mainargs_env`: the run is not trivial. At `oM` it reaches `@main`'s
  frame (step 1) and the exit environment frame (step 3), and the instance holds at step 3.

**Mutations.**
- `brI_run` / `brI_reached_not_free`: a reached configuration (step 2 of `brMod inrC`'s run: a
  `br` whose argument is an `inrange` constant `gep`, not F6) off the fast path. So
  `accessFree_reachL`'s conclusion is not trivial.
- `not_freeArms_brI`: `FreeArms` fails at that module, through its `fnStep` field
  (`TermExamples.not_keepsFree_brRun_inr`). The assembly gets that field from `CorrP`.
- `frzRun_off` / `not_freeFnStepInst_frz`: the generic arm's statement `FreeFnStepInst` fails at a
  module whose one instruction is a `freeze` of the `inrange` constant. So the premise
  `accessFree_of_inst` takes is not trivial.

`stepN`, `nthCfg`, `reachL_stepN` and `reachL_of_nthCfg` repeat `ArgvStrShapeExamples`'s; they
belong with the shared examples-support module.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.AsmExamples

open Equiv.Ops Equiv.Whole.ArgvStrEq.LeaveExamples Equiv.Whole.ArgvStrEq.TermExamples
open Equiv.Whole (ReachL)
open Equiv.Whole.ExamplesRunF1 (mainargsP mainargsM corrP_mainargs)
open Equiv.Whole.MemPtrsEntryF6Examples (inF6_mainargs)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrSimExamples (oM)

local instance : Who := Who.main

/-- `n` continuing machine steps. -/
def stepN (m : Module) (o : Orc) : Nat → MCfg → Option MCfg
  | 0, x => some x
  | n + 1, x => match machineT {} m o x with
    | .ret _ (.inl x') => stepN m o n x'
    | _ => none

/-- The configuration `n` steps after the set-up. -/
def nthCfg (m : Module) (f : FnId) (args : M (List Val)) (o : Orc) (n : Nat) : Option MCfg :=
  (LibOkExact.startCfg m f args o).bind (stepN m o n)

theorem reachL_stepN {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} :
    ∀ n x y, ReachL m f args o x → stepN m o n x = some y → ReachL m f args o y := by
  intro n
  induction n with
  | zero => intro x y hx h; cases h; exact hx
  | succ n ih =>
    intro x y hx h
    unfold stepN at h
    split at h
    · exact ih _ _ (.step hx (by assumption)) h
    · cases h

theorem reachL_of_nthCfg {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {n : Nat}
    {x : MCfg} (h : nthCfg m f args o n = some x) : ReachL m f args o x := by
  unfold nthCfg at h
  cases h0 : LibOkExact.startCfg m f args o with
  | none => rw [h0] at h; cases h
  | some x0 =>
    rw [h0] at h
    exact reachL_stepN n x0 x (LibOkExact.reachL_start h0) h

/-- The accessFree bit of a configuration (`none`: `false`). -/
def afCfg? : Option MCfg → Bool
  | some x => x.2.accessFree
  | none => false

/-- Whether the configuration is a running function frame. -/
def fnCfg? : Option MCfg → Bool
  | some (.exec (.fn _) _, _) => true
  | _ => false

/-- Whether the configuration is a running environment frame. -/
def envCfg? : Option MCfg → Bool
  | some (.exec (.env _) _, _) => true
  | _ => false

theorem of_afCfg {ox : Option MCfg} (h : afCfg? ox = false) (hs : ox.isSome = true) :
    ∃ x, ox = some x ∧ x.2.accessFree = false := by
  cases ox with
  | none => cases hs
  | some x => exact ⟨x, rfl, h⟩

/-! ## The generic arm at `mainargs.ll` -/

/-- Every block of every function of `m` satisfies `P` on its instructions. -/
def instsAllB (m : Module) (P : Inst → Bool) : Bool :=
  m.funcs.all fun fn => fn.blocks.all fun b => b.insts.all P

theorem of_instsAllB {m : Module} {P : Inst → Bool} (h : instsAllB m P = true) {fr : FnFrame}
    {fn : Func} {b : Block} {i : Inst} (hfn : m.funcs[fr.fn]? = some fn)
    (hb : fn.blocks[fr.blk]? = some b) (hi : b.insts[fr.pc]? = some i) : P i = true := by
  unfold instsAllB at h
  rw [Array.all_eq_true] at h
  obtain ⟨hfl, hfe⟩ := Array.getElem?_eq_some_iff.mp hfn
  have h1 := h fr.fn hfl
  rw [hfe, Array.all_eq_true] at h1
  obtain ⟨hbl, hbe⟩ := Array.getElem?_eq_some_iff.mp hb
  have h2 := h1 fr.blk hbl
  rw [hbe, List.all_eq_true] at h2
  exact h2 i (List.mem_of_getElem? hi)

/-- `mainargs.ll` (`ret i32 %argc`) has no instruction, so its generic arm holds outright. -/
theorem freeFnStepInst_mainargs : FreeFnStepInst mainargsM := by
  intro fr fn b i hfn hb hi _ _
  have h := of_instsAllB (P := fun _ => false) (by decide +kernel) hfn hb hi
  cases h

/-! ## Instances -/

/-- **Instance**: `FreeArms` at `mainargs.ll`, from the assembly with no premise left. -/
theorem freeArms_mainargs : FreeArms mainargsM :=
  freeArms_of_ctxI inF6_mainargs corrP_mainargs freeFnStepInst_mainargs

/-- **Instance (reached)**: every configuration of `mainargs.ll`'s `"todo"` run, at any oracle, is
on the fast path and satisfies the frame invariant (`accessFree_reachL` at `freeArms_mainargs`). -/
theorem accessFree_mainargs (o : Orc) (x : MCfg)
    (hx : ReachL mainargsM 0 (argcArgsL "todo") o x) : FreeMS x.1 ∧ x.2.accessFree = true :=
  accessFree_reachL corrP_mainargs freeArms_mainargs hx

set_option maxRecDepth 100000 in
/-- The run is not trivial: at `oM` it reaches `@main`'s frame (step 1) and the exit environment
frame (step 3), and the instance's conclusion agrees with the kernel's evaluation there. -/
theorem mainargs_run :
    fnCfg? (nthCfg mainargsM 0 (argcArgsL "todo") oM 1) = true ∧
    afCfg? (nthCfg mainargsM 0 (argcArgsL "todo") oM 1) = true ∧
    envCfg? (nthCfg mainargsM 0 (argcArgsL "todo") oM 3) = true ∧
    afCfg? (nthCfg mainargsM 0 (argcArgsL "todo") oM 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem mainargs_env_some : (nthCfg mainargsM 0 (argcArgsL "todo") oM 3).isSome = true := by
  decide +kernel

/-- **Instance at a reached environment frame**: `accessFree_mainargs` at `mainargs.ll`'s exit
frame (step 3 of the `"todo"` run at `oM`). -/
theorem accessFree_mainargs_env : ∃ x, nthCfg mainargsM 0 (argcArgsL "todo") oM 3 = some x ∧
    envCfg? (some x) = true ∧ FreeMS x.1 ∧ x.2.accessFree = true := by
  cases hx : nthCfg mainargsM 0 (argcArgsL "todo") oM 3 with
  | none => have hs := mainargs_env_some; rw [hx] at hs; cases hs
  | some x =>
    have he := mainargs_run.2.2.1
    rw [hx] at he
    exact ⟨x, rfl, he, accessFree_mainargs oM x (reachL_of_nthCfg hx)⟩

/-! ## Mutations -/

/-- `brMod inrC`: `@f` jumps with a constant `gep` whose `inrange` is set (not F6). -/
abbrev brI : Module := brMod (.const inrC)

set_option maxRecDepth 100000 in
theorem brI_run : (nthCfg brI 0 (pure []) Orc.zero 2).isSome = true ∧
    afCfg? (nthCfg brI 0 (pure []) Orc.zero 2) = false := by
  decide +kernel

/-- **Mutation (reached)**: the run of `brI` leaves the fast path at its second step, so the
conclusion of `accessFree_reachL` is not trivial. -/
theorem brI_reached_not_free :
    ∃ x, ReachL brI 0 (pure []) Orc.zero x ∧ x.2.accessFree = false := by
  obtain ⟨x, hx, h⟩ := of_afCfg brI_run.2 brI_run.1
  exact ⟨x, reachL_of_nthCfg hx, h⟩

/-- **Mutation (the assembly's `fnStep` field)**: `FreeArms` fails at `brI`, whose terminator arm
does not keep the fast path (`TermExamples.not_keepsFree_brRun_inr`). The assembly gets that field
from `CorrP` (`freeFnStep_term`'s `TermPlain`), which `brI` does not satisfy. -/
theorem not_freeArms_brI : ¬ FreeArms brI := fun h =>
  not_keepsFree_brRun_inr (h.fnStep fr0).1

/-- A block whose one instruction freezes the `inrange` constant (not F6). -/
def frzBlk : Block :=
  { idom := none, inherit := 0, params := [], insts := [.freeze (.ptr 0) (.const inrC)],
    term := .ret none }

def frzMod : Module :=
  { funcs := #[{ name := "f", ty := { ret := .void, params := [] }, blocks := #[frzBlk] }] }

def frzRun : T Event (Except Outcome StepRes × St) :=
  (IR.fnStep (H := Mem) {} frzMod fr0 : M StepRes).run Orc.zero St.init

theorem frzRun_off : okAfter? frzRun = true ∧ afAfter? frzRun = false := by
  constructor <;> decide +kernel

/-- **Mutation (the generic arm)**: `FreeFnStepInst` is not trivial. At `frzMod`, whose
non-`call`, non-`alloca` instruction evaluates an `inrange` constant, `fnStep` ends with a value
off the fast path, so the generic arm (`freeFnStep_inst`'s statement) fails there. -/
theorem not_freeFnStepInst_frz : ¬ FreeFnStepInst frzMod := fun h => by
  have hk := (h (fr := fr0) (i := .freeze (.ptr 0) (.const inrC)) rfl rfl rfl
    (fun _ h => by cases h) (fun _ _ _ _ _ h => by cases h)).1
  have := afAfter_of_keepsFree hk (o := Orc.zero) init_free
  have h2 : afAfter? frzRun = false := frzRun_off.2
  unfold frzRun at h2
  rw [h2] at this
  cases this

end Equiv.Whole.ArgvStrEq.AsmExamples
