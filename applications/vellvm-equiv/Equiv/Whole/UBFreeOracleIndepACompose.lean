import Equiv.Whole.UBFreeOracleIndepAAssemble
import Equiv.Whole.UBFreeOracleIndepAReach

/-!
# Oracle independence (A): `RunMAStmt` from a one-step simulation (statement)

**Statement only**: `runMA_of_parts_stmt` is a `Prop`, with no
theorem in this file.

`runMA_of_parts_stmt` says that `UBFreeOracleIndepAAssemble.RunMAStmt` (the one hypothesis of
`ubfreeL_of_zero_of`) follows from two parts:
* `invOwn4_stmt` (`UBFreeOracleIndepARoute`), which `UBFreeOracleIndepAReach`'s `invOwn4_of_reach` gives from
  its six cases;
* `StepSimAStmt`: one machine step (`machineT {}`) at a `LibOk` oracle `o` and at `Orc.zero`, from
  two reached configurations with the same machine state and renamed states (`StRen`), both
  satisfying `InvOwn4`, ends in `oom` on one side or with the same events in related ends
  (`StepRelA`: the same next machine state, or results related by `ResRelU Eq`; renamed states).

The intended proof is an induction on the halting run of `runM = iter (mstep _)` at `o`
(`iter_eq_ret_iff_halts`), stepping both sides in lock step. Each side stays reached
(`ReachL.start` from the set-up runs in `RunMAStmt`'s premises, `ReachL.step`), and `InvOwn4`
holds on both sides by `invOwn4_stmt` at `o` and at `Orc.zero` (`libOk_zero`).

`StepSimAStmt`'s proof is the per-frame-operation work of (A). Each part below is an input to it,
not a premise here, because each holds at a reached configuration:
* (c1) `check_ren_vlive`;
* (c2) `MemJ4`;
* (c3) the allocation steps, where `free` needs malloc'd roots at offset 0;
* (c4) pop;
* the operand side facts `x.2.mem.Wf ∧ GlobOk x.2`;
* `UBFreeOracleIndepAOps`, `UBFreeOracleIndepAFnStep` and `UBFreeOracleIndepAEnvCase`.
-/

namespace Equiv.Whole.UBFreeOracleIndepACompose
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAAssemble
set_option autoImplicit false

/-- Related ends of one machine step: the same next machine state with renamed states, or related
results (`ResRelU Eq`) with renamed states. -/
def StepRelA : MCfg ⊕ MEnd → MCfg ⊕ MEnd → Prop
  | .inl x, .inl x' => x.1 = x'.1 ∧ StRen x.2 x'.2
  | .inr y, .inr y' => ResRelU Eq y.1 y'.1 ∧ StRen y.2 y'.2
  | _, _ => False

/-- **One machine step at two oracles** (the per-step part of (A)): in the setting of
`ubfreeL_of_zero_stmt`, from a configuration `x` reached at a `LibOk` oracle `o` and a
configuration `x'` reached at `Orc.zero`, with the same machine state, renamed states and
`InvOwn4` on both sides, a step at `o` ends in `oom`, or the step at `Orc.zero` does, or the step at
`Orc.zero` ends with the same events and a related end. -/
def StepSimAStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String), UBFreeF4.Setting p m file →
    UBFreeOracleIndep.NoWrapGep p →
    ∀ (f : FnId) (args : M (List Val)), startL m file = some (f, args) →
    ∀ (o : Orc), LibOk m file o →
    ∀ (x x' : MCfg), ReachL m f args o x → ReachL m f args Orc.zero x' →
      x.1 = x'.1 → StRen x.2 x'.2 → InvOwn4 x → InvOwn4 x' →
      ∀ (l : List Event) (y : MCfg ⊕ MEnd), machineT {} m o x = .ret l y →
        (∃ s, y = .inr (.error .oom, s)) ∨
          (∃ l' s', machineT {} m Orc.zero x' = .ret l' (.inr (.error .oom, s'))) ∨
          ∃ y', machineT {} m Orc.zero x' = .ret l y' ∧ StepRelA y y'

/-- **The composition (statement)**: `invOwn4_stmt` and the one-step simulation give
`RunMAStmt`. -/
def runMA_of_parts_stmt : Prop :=
  invOwn4_stmt → StepSimAStmt → RunMAStmt

end Equiv.Whole.UBFreeOracleIndepACompose
