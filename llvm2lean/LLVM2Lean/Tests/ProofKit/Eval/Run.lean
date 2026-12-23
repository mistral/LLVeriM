import LLVM2Lean.ProofKit.Eval.Run
import LLVM2Lean.Tests.ProofKit.Eval.Toy

/-!
# Tests of `LLVM2Lean.ProofKit.Eval.Run`: claims about one run, proved by evaluation

On the Core's toy language over `SemM String Unit Nat`, copied from FVM's tests into
`LLVM2Lean/Tests/ProofKit/Eval/Toy.lean`, whose primitives meet rule 2 (`toy_primsNoDivAll`), so a
second frame semantics besides LLVM's: `fact 2` returns `2` (`returns_of_retP`), `bad` jumps to a
block that does not exist and ends in an outcome (`fails_of_errP`), and `spin` runs out of fuel
after a finite run of the step sequence (`star_of_outOfFuel`). Each run is evaluated by the kernel.
-/

namespace ProofKitTests.Eval.Run

open FVM ProofKitTests.Eval.Toy ProofKit.Eval

/-- The toy's frame semantics. -/
abbrev toyF : FrameSem TM ProofKitTests.Eval.Toy.Call
    ProofKitTests.Eval.Toy.Frame Nat :=
  sem prog

/-- **`fact 2` returns `2`**, by evaluating the driver. -/
theorem fact2_returns :
    ∃ t s', (SemM.machineStep toyF Orc.zero).Halts (.call (0, [2]) [], ()) t (.ok 2, s') := by
  obtain ⟨t, r, s', hr, hh⟩ := returns_of_retP (F := toyF) (c := (0, [2])) (s := ()) (o := Orc.zero)
    (fuel := 100) (p := fun r => r == 2) toy_primsNoDivAll (by decide +kernel)
  obtain rfl : r = 2 := by simpa using hr
  exact ⟨t, s', hh⟩

/-- **`bad` ends in an outcome**: its jump target does not exist. -/
theorem bad_fails :
    ∃ t e s', (SemM.machineStep toyF Orc.zero).Halts (.call (5, []) [], ()) t (.error e, s') := by
  obtain ⟨t, e, s', -, hh⟩ := fails_of_errP (F := toyF) (c := (5, [])) (s := ()) (o := Orc.zero)
    (fuel := 10) (p := fun _ => true) toy_primsNoDivAll (by decide +kernel)
  exact ⟨t, e, s', hh⟩

/-- Whether a run ran out of fuel. -/
def ranOut {E X Y O : Type} : Exec.Halt E X Y × O → Bool
  | (.outOfFuel _ _, _) => true
  | _ => false

/-- **`spin` runs out of fuel** after a finite run of the step sequence. -/
theorem spin_star :
    ∃ x t, (SemM.machineStep toyF Orc.zero).Star (.call (4, []) [], ()) t x := by
  have hb : ranOut (driveCall toyF (4, []) () Orc.zero 10) = true := by decide +kernel
  revert hb
  cases hd : driveCall toyF (4, []) () Orc.zero 10 with
  | mk hl o' =>
    cases hl with
    | outOfFuel evs x => intro _; exact ⟨x, star_of_outOfFuel hd⟩
    | done evs y => intro hb; simp [ranOut] at hb
    | stuck evs => intro hb; simp [ranOut] at hb

end ProofKitTests.Eval.Run
