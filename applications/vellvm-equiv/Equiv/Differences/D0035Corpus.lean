import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import Equiv.Corr.Literal
import Equiv.Differences.MemKit

/-! # D-0035's corpus programs, LLVM2Lean side (DIFFERENCES.md)

D-0035's entry records six bench programs beside `D-0035.ll` (`Equiv/Differences/D0035.lean`):
`spin_cpp_nt.O0` (C++: `mustprogress` functions and a flagged loop; prints `1`, then cycles),
`spin_c_cond.O0` (C: a loop flagged `llvm.loop.mustprogress`; prints `1`, then cycles) and
`isqrt_newton_osc.{O0,O1,O2,O2nv}` (C: a flagged Newton loop that oscillates between two values,
silently). The files are read as they are, from
`third_party/llvm2lean/bench/cases/f5/ll/`.

- **LLVM2Lean**, the same form as `D0035_llvm2lean`. The fuelled driver `Exec.run` from the entry
  point's setup (`Exec.callSetup`, with `argc = 1` and a null `argv`, `MemKit.argsI32`, as the
  harness's single argument) runs out of fuel, and the detector `Exec.mpAfter` hits; both are
  evaluated in the kernel (`decide +kernel`). `Exec.mpAfter_sound` then gives a `mustprogress`
  violation (`MPViol` or `LoopMPViol`) from the configuration the setup produces, under both
  readings of the carve-out, which is UB in `HasUB` (`hasUB_of_hit`). The two `spin` programs'
  runs have written `1` (`putchar(48 + argc)`) when they reach the cycle (`*_stdout`).
- **Controls** (rule 6): each program with its `mustprogress` markers removed
  (`data/d0035/*.nomp.ll`: the loop's `!llvm.loop` attachment dropped and, for
  `spin_cpp_nt.O0`, the `mustprogress` function attribute too; nothing else changes). The driver
  also runs out of fuel at the same fuel, and the detector finds nothing. So the hit is due to the
  markers. As for D-0035.ll, this is a statement about the detector, not a proof that the control
  has no violation.
- `br` and `icmp`/`udiv`/`lshr` make no oracle choice here; the statements are at `Orc.zero`.
- Vellvm's side: see D-0035's `formal:` line.
-/

namespace Equiv.Differences.D0035Corpus
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit

/-- `spin_cpp_nt.O0` (bench f5). -/
def spinCppNt : Module := ll_file% "third_party/llvm2lean/bench/cases/f5/ll/spin_cpp_nt.O0.ll"
/-- `spin_c_cond.O0` (bench f5). -/
def spinCCond : Module := ll_file% "third_party/llvm2lean/bench/cases/f5/ll/spin_c_cond.O0.ll"
/-- `isqrt_newton_osc.O0` (bench f5). -/
def isqrtO0 : Module := ll_file% "third_party/llvm2lean/bench/cases/f5/ll/isqrt_newton_osc.O0.ll"
/-- `isqrt_newton_osc.O1` (bench f5). -/
def isqrtO1 : Module := ll_file% "third_party/llvm2lean/bench/cases/f5/ll/isqrt_newton_osc.O1.ll"
/-- `isqrt_newton_osc.O2` (bench f5). -/
def isqrtO2 : Module := ll_file% "third_party/llvm2lean/bench/cases/f5/ll/isqrt_newton_osc.O2.ll"
/-- `isqrt_newton_osc.O2nv` (bench f5). -/
def isqrtO2nv : Module := ll_file% "third_party/llvm2lean/bench/cases/f5/ll/isqrt_newton_osc.O2nv.ll"

/-- Control: `spin_cpp_nt.O0` without its `mustprogress` attributes and loop metadata. -/
def spinCppNtC : Module := ll_file% "data/d0035/spin_cpp_nt.O0.nomp.ll"
/-- Control: `spin_c_cond.O0` without its loop metadata. -/
def spinCCondC : Module := ll_file% "data/d0035/spin_c_cond.O0.nomp.ll"
/-- Control: `isqrt_newton_osc.O0` without its loop metadata. -/
def isqrtO0C : Module := ll_file% "data/d0035/isqrt_newton_osc.O0.nomp.ll"
/-- Control: `isqrt_newton_osc.O1` without its loop metadata. -/
def isqrtO1C : Module := ll_file% "data/d0035/isqrt_newton_osc.O1.nomp.ll"
/-- Control: `isqrt_newton_osc.O2` without its loop metadata. -/
def isqrtO2C : Module := ll_file% "data/d0035/isqrt_newton_osc.O2.nomp.ll"
/-- Control: `isqrt_newton_osc.O2nv` without its loop metadata. -/
def isqrtO2nvC : Module := ll_file% "data/d0035/isqrt_newton_osc.O2nv.nomp.ll"

/-- `@main` is function 1 in each program (after `_Z4spinj`, `spin` or `isqrt`). -/
abbrev mainFn : FnId := 1

/-- The driver's run of `@main(1, null)` from the entry point's setup, `n` steps. -/
def runOf (m : Module) (n : Nat) : Exec.Halt Event MCfg MEnd × Unit :=
  Exec.run {} m (Exec.callSetup m mainFn argsI32) Orc.zero (fun _ _ _ => ()) n ()

/-- The events of a run that ran out of fuel. -/
def outOfFuel : Exec.Halt Event MCfg MEnd → Option (Array Event)
  | .outOfFuel evs .. => some evs
  | _ => none

/-- The standard output of a run that ran out of fuel, as a list of bytes. -/
def oofStdout (h : Exec.Halt Event MCfg MEnd) : Option (List UInt8) :=
  (outOfFuel h).map fun evs => (Exec.stdout evs).data.toList

/-- **From a detector hit to the violation**: if the run of `m` runs out of fuel and the detector
hits, the configuration the entry point's setup produces violates `mustprogress`. -/
theorem viol_of_hit {m : Module} {n : Nat} {w : Nat × Nat}
    (h : Exec.mpAfter {} m Orc.zero 100 (runOf m n).1 = some w) (rd : Excuse) :
    ∃ l c s, ((Exec.callSetup m mainFn argsI32).run Orc.zero St.init : T Event _) =
        .ret l (.ok c, s) ∧
      (haveI : Who := Who.main;
        MPViol {} m Orc.zero rd (.call c rootStack, s) ∨
          LoopMPViol {} m Orc.zero rd (.call c rootStack, s)) :=
  Exec.mpAfter_sound (rd := rd) (rfl : runOf m n = _) h

/-- The same as UB: `HasUB` holds there. -/
theorem hasUB_of_hit {m : Module} {n : Nat} {w : Nat × Nat}
    (h : Exec.mpAfter {} m Orc.zero 100 (runOf m n).1 = some w) (rd : Excuse) :
    ∃ l c s, ((Exec.callSetup m mainFn argsI32).run Orc.zero St.init : T Event _) =
        .ret l (.ok c, s) ∧
      (haveI : Who := Who.main; HasUB {} m Orc.zero rd (.call c rootStack, s)) := by
  obtain ⟨l, c, s, hs, hv⟩ := viol_of_hit h rd
  exact ⟨l, c, s, hs, hv.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h)))⟩

set_option maxRecDepth 100000

/-! ## `spin_cpp_nt.O0` -/

/-- The run prints `1` and runs out of fuel. -/
theorem spinCppNt_stdout : oofStdout (runOf spinCppNt 100).1 = some [49] := by decide +kernel
/-- The detector hits (a silent cycle of 8 steps). -/
theorem spinCppNt_hit : Exec.mpAfter {} spinCppNt Orc.zero 100 (runOf spinCppNt 100).1 = some (7, 8) := by
  decide +kernel
/-- **LLVM2Lean**: `spin_cpp_nt.O0` violates `mustprogress` (UB), under either reading. -/
theorem spinCppNt_llvm2lean (rd : Excuse) :
    ∃ l c s, ((Exec.callSetup spinCppNt mainFn argsI32).run Orc.zero St.init : T Event _) =
        .ret l (.ok c, s) ∧
      (haveI : Who := Who.main; HasUB {} spinCppNt Orc.zero rd (.call c rootStack, s)) :=
  hasUB_of_hit spinCppNt_hit rd
/-- Control: without the markers, out of fuel with `1` printed, and no hit. -/
theorem spinCppNt_control : oofStdout (runOf spinCppNtC 100).1 = some [49] ∧
    Exec.mpAfter {} spinCppNtC Orc.zero 100 (runOf spinCppNtC 100).1 = none := by decide +kernel

/-! ## `spin_c_cond.O0` -/

/-- The run prints `1` and runs out of fuel. -/
theorem spinCCond_stdout : oofStdout (runOf spinCCond 100).1 = some [49] := by decide +kernel
/-- The detector hits (a silent cycle of 3 steps). -/
theorem spinCCond_hit : Exec.mpAfter {} spinCCond Orc.zero 100 (runOf spinCCond 100).1 = some (3, 3) := by
  decide +kernel
/-- **LLVM2Lean**: `spin_c_cond.O0` violates its loop's `mustprogress` (UB), under either reading. -/
theorem spinCCond_llvm2lean (rd : Excuse) :
    ∃ l c s, ((Exec.callSetup spinCCond mainFn argsI32).run Orc.zero St.init : T Event _) =
        .ret l (.ok c, s) ∧
      (haveI : Who := Who.main; HasUB {} spinCCond Orc.zero rd (.call c rootStack, s)) :=
  hasUB_of_hit spinCCond_hit rd
/-- Control: without the loop metadata, out of fuel with `1` printed, and no hit. -/
theorem spinCCond_control : oofStdout (runOf spinCCondC 100).1 = some [49] ∧
    Exec.mpAfter {} spinCCondC Orc.zero 100 (runOf spinCCondC 100).1 = none := by decide +kernel

/-! ## `isqrt_newton_osc.{O0,O1,O2,O2nv}`: `isqrt(3)` oscillates between 1 and 2, before any output -/

/-- The runs print nothing and run out of fuel. -/
theorem isqrt_stdout :
    oofStdout (runOf isqrtO0 300).1 = some [] ∧ oofStdout (runOf isqrtO1 300).1 = some [] ∧
      oofStdout (runOf isqrtO2 300).1 = some [] ∧ oofStdout (runOf isqrtO2nv 300).1 = some [] := by
  decide +kernel
theorem isqrtO0_hit : Exec.mpAfter {} isqrtO0 Orc.zero 100 (runOf isqrtO0 300).1 = some (15, 12) := by
  decide +kernel
theorem isqrtO1_hit : Exec.mpAfter {} isqrtO1 Orc.zero 100 (runOf isqrtO1 300).1 = some (15, 10) := by
  decide +kernel
theorem isqrtO2_hit : Exec.mpAfter {} isqrtO2 Orc.zero 100 (runOf isqrtO2 300).1 = some (15, 10) := by
  decide +kernel
theorem isqrtO2nv_hit : Exec.mpAfter {} isqrtO2nv Orc.zero 100 (runOf isqrtO2nv 300).1 = some (15, 10) := by
  decide +kernel

/-- **LLVM2Lean**: each `isqrt_newton_osc` program violates its loop's `mustprogress` (UB), under
either reading. -/
theorem isqrt_llvm2lean (rd : Excuse) :
    ∀ m ∈ [isqrtO0, isqrtO1, isqrtO2, isqrtO2nv],
      ∃ l c s, ((Exec.callSetup m mainFn argsI32).run Orc.zero St.init : T Event _) =
          .ret l (.ok c, s) ∧
        (haveI : Who := Who.main; HasUB {} m Orc.zero rd (.call c rootStack, s)) := by
  intro m hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact hasUB_of_hit isqrtO0_hit rd
  · exact hasUB_of_hit isqrtO1_hit rd
  · exact hasUB_of_hit isqrtO2_hit rd
  · exact hasUB_of_hit isqrtO2nv_hit rd

/-- Control: without the loop metadata, out of fuel, and no hit. -/
theorem isqrt_control :
    outOfFuel (runOf isqrtO0C 300).1 ≠ none ∧
      Exec.mpAfter {} isqrtO0C Orc.zero 100 (runOf isqrtO0C 300).1 = none ∧
    outOfFuel (runOf isqrtO1C 300).1 ≠ none ∧
      Exec.mpAfter {} isqrtO1C Orc.zero 100 (runOf isqrtO1C 300).1 = none ∧
    outOfFuel (runOf isqrtO2C 300).1 ≠ none ∧
      Exec.mpAfter {} isqrtO2C Orc.zero 100 (runOf isqrtO2C 300).1 = none ∧
    outOfFuel (runOf isqrtO2nvC 300).1 ≠ none ∧
      Exec.mpAfter {} isqrtO2nvC Orc.zero 100 (runOf isqrtO2nvC 300).1 = none := by
  decide +kernel

end Equiv.Differences.D0035Corpus
