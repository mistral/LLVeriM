import LLVM2Lean.Tests.CaseStudies.F5.SpinCppNt
import LLVM2Lean.Kit.Eval.Tactic

/-! # Ported F5 `spin_cpp_nt`: the `mustprogress` violation in one line (`llvm_eval`)

The original reached the loop head in three steps stated by hand (six silent steps, `putchar`, two
silent steps), then ran the library's progress detector there. `llvm_eval` runs the driver `fuel`
steps from the start configuration (64: the run is in `spin`'s loop by then) and the detector from
where it stopped (`mpViol_of_mpHit`, the interpreter's own `mpAfter` verdict): no intermediate
configuration is named. -/

open LLVM2Lean FVM LLVM2Lean.IR

namespace CaseStudies.Ported.F5.SpinCppNt

open CaseStudies.F5.SpinCppNt (nt)

/-- The runs are the main thread's. -/
local instance : Who := Who.main

/-- The call of `main` (function `f`) as llubi makes it: `argc = 1`, `argv` a pointer into
block 5. -/
abbrev mainCall (f : FnId) (off : BitVec 64) : CallTarget :=
  { code := .fn f, args := [.int 32 (.val 1), .ptr (.val ⟨5, off, []⟩)], argTys := [.int 32, .ptr] }

/-- The start state: six blocks of null metadata, empty contents, nothing active. -/
def s0 : St :=
  { mem := { blocks := #[.null, .null, .null, .null, .null, .null], contents := ∅, frames := [],
             used := 0, peak := 0, mark := 0 },
    ticks := {}, addrs := {}, eh := [], active := [], acts := [], atexit := {}, nextAct := 1,
    tagged := false, envHeld := [] }

/-- The call of `main(1, argv)` from `s0`. -/
abbrev x0 : MCfg := (.call (mainCall 1 0) [], s0)

/-- **`spin_cpp_nt_mp_ub`: the run of `main(1, argv)` violates `mustprogress`**, under both
carve-out readings, at the zero oracle, from `s0`. -/
theorem spin_cpp_nt_mp_ub (rd : Excuse) : MPViol {} nt Orc.zero rd x0 := by
  llvm_eval (fuel := 64)

/-- ... so `main` is not `SafeCall` from `s0`, at every alias table. -/
theorem spin_cpp_nt_not_safe {T : AATable} : ¬ SafeCall nt T (mainCall 1 0) s0 := by
  llvm_eval (fuel := 64)

section PortCheck
example : type_of% @CaseStudies.F5.SpinCppNt.spin_cpp_nt_mp_ub = type_of% @spin_cpp_nt_mp_ub := rfl
example : type_of% @CaseStudies.F5.SpinCppNt.spin_cpp_nt_not_safe =
    type_of% @spin_cpp_nt_not_safe := rfl
end PortCheck

end CaseStudies.Ported.F5.SpinCppNt
