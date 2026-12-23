import Equiv.Whole.ArgvStrLowClose
import Equiv.Whole.ArgvStrLowExamples
import Equiv.Whole.ArgvStrAvoidReached

/-!
# Rule 6 for `strLowStmt_of_rest`

**Instance at the real oracle** (`strLow_mainargs`): on `mainargs.ll`
(`@main(i32 %argc, ptr %argv)`, `ret i32 %argc`), in the real setting
`StrCtx mainargsP mainargsM 0 fn l s1` and at `oracleOf6 mainargsP mainargsM "todo"`,
`strLowStmt_of_rest hR` gives `StrLow s1.mem.blocks.size` at every `ReachL` configuration of the
`"todo"` run. `hR : NewLowRestStmt` is the only hypothesis:
* `StrCtx` is `ArgvStrAvoidReached.strCtx_mainargs` (unconditional).
* `StrLowStmt`'s `StrLockV` premise is `ArgvStrAvoidReached.strLockV_mainargs` (every oracle, string
  block and configuration: `mainargs.ll` has no instructions and no declarations).
The run is not empty: `ArgvStrAvoidReached.reach_mainargs` is the instance's first conjunct.

**Mutation** (`not_lockV_alloca_high`): on `argc_alloca.ll` (`%p = alloca i32`) at
`LowEx.oA (argvLow + 2^34)`, the reached `alloca` frame (configuration 1) breaks `StrLockV`. Its
placement answer is not `PlaceAt`: the 4-byte block would end above `argvLow`. The next reached
configuration breaks `StrLow 3` (`LowEx.not_strLow_alloca_high`). So `StrLowStmt`'s `StrLockV`
premise is load-bearing: without it the conclusion fails on a reached run. At the low answer
`2^20`, the same reached frame's placement answer is `PlaceAt` (`placeAt_alloca_low`), and
`StrLow 3` holds along the run (`LowEx.strLow_alloca_all`).

`oA` has `oracleOf6`'s shape but is not `oracleOf6` (`initModule`'s answers are `0`). The mutation is
on the premise that `strLowStmt_of_rest`'s conclusion rests on. On `mainargs.ll` that premise holds
unconditionally, so it cannot be mutated there.
-/

open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.CloseEx

open Equiv.Whole.F6 (argvLow oracleOf6)
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ExamplesRunF1 (mainargsP mainargsM)
open Equiv.Whole.ArgvStrAvoidReached (strCtx_mainargs strLockV_mainargs reach_mainargs)
open Equiv.Whole.ArgvStrEq.LockEx (at? reach_at opdVal_of)
open Equiv.Whole.ArgvStrEq.LowEx (aM oA)

/-- **Instance (real oracle)**: F5 on `mainargs.ll`'s `"todo"` run at
`oracleOf6 mainargsP mainargsM "todo"`, in the real `StrCtx`, from `NewLowRestStmt` alone. The first
conjunct (`reach_mainargs`) says that the run reaches a configuration, so the second is not vacuous. -/
theorem strLow_mainargs (hR : NewLowRestStmt) :
    (∃ x, ReachL mainargsM 0 (argcArgsL "todo") (oracleOf6 mainargsP mainargsM "todo") x) ∧
    ∃ fn l s1, StrCtx mainargsP mainargsM 0 fn l s1 ∧
      ∀ x, ReachL mainargsM 0 (argcArgsL "todo") (oracleOf6 mainargsP mainargsM "todo") x →
        StrLow s1.mem.blocks.size x.2.mem := by
  obtain ⟨fn, l, s1, hc⟩ := strCtx_mainargs
  exact ⟨reach_mainargs, fn, l, s1, hc,
    strLowStmt_of_rest hR mainargsP mainargsM 0 fn l s1 hc (fun x _ => strLockV_mainargs _ _ x)⟩

/-- At configuration 1 of `argc_alloca.ll`'s run at `o`: a frame at an `alloca` whose count
evaluates to `n` with the size below `maxAlloc`, and `PlaceAt`'s bound `c + size < argvLow` either
holds (`low = true`) or fails (`low = false`). -/
def allocaB (o : Orc) (low : Bool) : Bool :=
  match at? aM "todo" o 1 with
  | some (.exec (.fn fr) _, s) =>
    match headInst aM fr with
    | some (.alloca t cw count al _) =>
      match LockEx.opdVal? o s fr.env count with
      | some (.int cw' (.val n)) =>
        decide (cw' = cw) && decide (n.toNat * t.allocSize < Mem.maxAlloc) &&
        (if low then
          decide (Layout.Admissible Mem.layout s.mem.occupied (n.toNat * t.allocSize)
            (max (alignOr t al) 1) (o.int s.ticks.int)) &&
          decide (o.int s.ticks.int + n.toNat * t.allocSize < argvLow)
        else !decide (o.int s.ticks.int + n.toNat * t.allocSize < argvLow))
      | _ => false
    | _ => false
  | _ => false

set_option maxRecDepth 100000 in
theorem allocaB_high : allocaB (oA (argvLow + 2 ^ 34)) false = true := by decide +kernel

/-- **Mutation**: at the high `alloca` answer, the reached `alloca` frame of `argc_alloca.ll` is not
`StrLockV` (its answer is not `PlaceAt`), and a later reached configuration is not `StrLow 3`: the
`StrLockV` premise is load-bearing. -/
theorem not_lockV_alloca_high :
    (∃ x, ReachL aM 0 (argcArgsL "todo") (oA (argvLow + 2 ^ 34)) x ∧
      ¬ StrLockV aM (oA (argvLow + 2 ^ 34)) 3 x) ∧
    ∃ x, ReachL aM 0 (argcArgsL "todo") (oA (argvLow + 2 ^ 34)) x ∧ ¬ StrLow 3 x.2.mem := by
  refine ⟨?_, LowEx.not_strLow_alloca_high.2⟩
  have h := allocaB_high
  unfold allocaB at h
  split at h
  · rename_i fr st s hx
    split at h
    · rename_i t cw count al sd hi
      split at h
      · rename_i cw' n hv
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte,
          Bool.not_eq_true', decide_eq_false_iff_not] at h
        obtain ⟨⟨hcw, hmax⟩, hlt⟩ := h
        subst hcw
        refine ⟨_, reach_at hx, fun hV => hlt ?_⟩
        exact (hV.place.alloca fr st t cw' count al sd rfl hi n (opdVal_of hv) hmax).2
      · cases h
    · cases h
  · cases h

set_option maxRecDepth 100000 in
theorem allocaB_low : allocaB (oA (2 ^ 20)) true = true := by decide +kernel

/-- **Control**: at the low answer `2^20`, the same reached frame's placement is `PlaceAt`. -/
theorem placeAt_alloca_low : ∃ fr st s t cw count al sd n,
    ReachL aM 0 (argcArgsL "todo") (oA (2 ^ 20)) (.exec (.fn fr) st, s) ∧
    headInst aM fr = some (.alloca t cw count al sd) ∧
    OpdVal (oA (2 ^ 20)) s fr.env count (.int cw (.val n)) ∧
    PlaceAt s.mem (n.toNat * t.allocSize) (max (alignOr t al) 1) ((oA (2 ^ 20)).int s.ticks.int) := by
  have h := allocaB_low
  unfold allocaB at h
  split at h
  · rename_i fr st s hx
    split at h
    · rename_i t cw count al sd hi
      split at h
      · rename_i cw' n hv
        simp only [Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte] at h
        obtain ⟨⟨hcw, -⟩, hA, hlt⟩ := h
        subst hcw
        exact ⟨fr, st, s, t, cw', count, al, sd, n, reach_at hx, hi, opdVal_of hv, hA, hlt⟩
      · cases h
    · cases h
  · cases h

end Equiv.Whole.ArgvStrEq.CloseEx
