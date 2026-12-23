import LLVM2Lean.Tests.IR.Refine.Support

/-!
# (a) `freeze` folding

`freeze` of a defined operand is the operand: InstCombine replaces `freeze %x` by `%x` when `%x`
is `noundef` (here a `noundef` parameter) and folds `freeze` of a constant (`freeze i32 7` to
`7`). The source block has two more instructions than the target; its environment two more
slots.

The semantics draws one internal choice per scalar leaf of a `freeze` operand, whether or not it
is poison (`freezeVal`, `Val.freezeWith`: positions depend on the operand's shape only), and uses
it only for poison leaves. So the source is the target after two internal choices whose answers
are unused (`refine_norm`), and it refines by dropping them (`refines_drop_choose`).

The statement is for a defined argument: a poison argument is UB at entry on both sides
(`noundef`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM LLVM2Lean.Tests.IR.Logic LLVM2Lean.IR.Logic

namespace LLVM2Lean.Tests.IR.Refine.Freeze

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

ll_def freezeSrc "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @f(i32 noundef %x) {
  %y = freeze i32 %x
  %c = freeze i32 7
  %r = add i32 %y, %c
  ret i32 %r
}"

ll_def freezeTgt "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @f(i32 noundef %x) {
  %r = add i32 %x, 7
  ret i32 %r
}"

theorem headers : freezeSrc.SameHeaders freezeTgt :=
  ⟨rfl, fun g hs _ => by
    have : g = 0 := by simp [freezeSrc] at hs; omega
    subst this; rfl⟩

/-- **`freeze` folding refines**: for every defined argument, the call of the target refines the
call of the source (`Eq` on results, `IntEqv` on states: behaviour inclusion, `beh_of_refines`). -/
theorem freeze_fold (cfg : SemCfg) (x : BitVec 32) :
    RefinedBy Outcome.IsUB Eq IntEqv (Module.call cfg freezeSrc ⟨.fn 0, [.int 32 (.val x)], [], {}⟩)
      (Module.call cfg freezeTgt ⟨.fn 0, [.int 32 (.val x)], [], {}⟩) := by
  rw [Module.call_fn_entry freezeSrc.get_f0 rfl, runBM_unfold, Module.call_fn_entry freezeTgt.get_f0 rfl,
    runBM_unfold]
  refine_norm
  rw [headers.enterActive_eq]
  -- The entry (activation, limits, frame) is common.
  refine_common
  refine_common
  refine_common
  -- The two `freeze` choices are dropped.
  refine refines_choose_left 0 ?_ ?_
  · reloc
  refine refines_drop_choose (fun _ => rfl) ?_
  reloc

end LLVM2Lean.Tests.IR.Refine.Freeze
