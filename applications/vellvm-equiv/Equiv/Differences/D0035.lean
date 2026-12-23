import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0035: a silent cycle in a `mustprogress` function (DIFFERENCES.md)

Program `differences/D-0035.ll`, with the target lines `ll_def` requires; the rest is
unchanged. Form: whole program, as D-0001.

- LLVM2Lean's side is proved. The run never ends, so `Exec.runAt_of_done` does not apply; the
  statement goes through LLVM2Lean's own soundness theorem for its detector instead
  (`Exec.mpAfter_sound`, LLVM2Lean/IR/Progress/Detect.lean:238). The fuelled driver `Exec.run`,
  from the entry point's setup (`Exec.callSetup`, the setup of `IR.runAt`, Exec.lean:112-115), runs
  out of fuel, and the detector `Exec.mpAfter` hits; both are evaluated in the kernel
  (`decide +kernel`). So, from the configuration that setup produces, the run has a `mustprogress`
  violation (`MPViol`, or the loop violation `LoopMPViol`), under both readings of the carve-out:
  that is UB in LLVM2Lean's `HasUB` (Violation.lean:489-492), LangRef c46feed:2968-2969.
- The control is the same program without `mustprogress`: the driver also runs out of fuel, and the
  detector finds nothing (`D0035_llvm2lean_control`), so `llvm2lean-run` reports `timeout`, which is
  what Vellvm does on both programs. This is a statement about the detector, not a proof that the
  control has no violation.
- `br` makes no oracle choice; the statements are at `Orc.zero`.
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0035` (`Equiv/Differences/Vellvm/D0035.lean`).
-/

namespace Equiv.Differences.D0035
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() mustprogress {
entry:
  br label %h
h:
  br label %h
}
"

ll_def progControl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  br label %h
h:
  br label %h
}
"

/-- `@main` is the only function, 0. -/
abbrev mainFn : FnId := 0

/-- The driver's run of `@main` from the entry point's setup, 100 steps. -/
def runOf (m : Module) : Exec.Halt Event MCfg MEnd × Unit :=
  Exec.run {} m (Exec.callSetup m mainFn []) Orc.zero (fun _ _ _ => ()) 100 ()

/-- Whether the run ran out of fuel. -/
def outOfFuel : Exec.Halt Event MCfg MEnd → Bool
  | .outOfFuel .. => true
  | _ => false

set_option maxRecDepth 100000

/-- The run of `prog` runs out of fuel, evaluated in the kernel. -/
theorem prog_outOfFuel : outOfFuel (runOf prog).1 = true := by decide +kernel

/-- The detector hits on `prog`'s run (a silent cycle of 1 step), evaluated in the kernel. -/
theorem prog_hit : Exec.mpAfter {} prog Orc.zero 100 (runOf prog).1 = some (0, 1) := by
  decide +kernel

/-- **LLVM2Lean**: from the configuration the entry point's setup produces, the run of `@main`
violates `mustprogress` (a function's or a loop's), under either reading `rd` of the carve-out. -/
theorem D0035_llvm2lean (rd : Excuse) :
    ∃ l c s, ((Exec.callSetup prog mainFn []).run Orc.zero St.init : T Event _) = .ret l (.ok c, s) ∧
      (haveI : Who := Who.main;
        MPViol {} prog Orc.zero rd (.call c rootStack, s) ∨
          LoopMPViol {} prog Orc.zero rd (.call c rootStack, s)) :=
  Exec.mpAfter_sound (rd := rd) (rfl : runOf prog = _) prog_hit

/-- **LLVM2Lean**, the same as UB: `HasUB` (immediate UB or a progress violation) holds there. -/
theorem D0035_llvm2lean_hasUB (rd : Excuse) :
    ∃ l c s, ((Exec.callSetup prog mainFn []).run Orc.zero St.init : T Event _) = .ret l (.ok c, s) ∧
      (haveI : Who := Who.main; HasUB {} prog Orc.zero rd (.call c rootStack, s)) := by
  obtain ⟨l, c, s, h, hv⟩ := D0035_llvm2lean rd
  exact ⟨l, c, s, h, hv.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h)))⟩

/-- **LLVM2Lean**, the control: without `mustprogress` the driver also runs out of fuel and the
detector finds no violation, so `llvm2lean-run` reports `timeout`, as Vellvm does. -/
theorem D0035_llvm2lean_control :
    outOfFuel (runOf progControl).1 = true ∧
      Exec.mpAfter {} progControl Orc.zero 100 (runOf progControl).1 = none := by
  decide +kernel

end Equiv.Differences.D0035
