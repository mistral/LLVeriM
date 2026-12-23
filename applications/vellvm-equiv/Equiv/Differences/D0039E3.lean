import Equiv.Differences.D0039
import Equiv.Differences.D0047
import Equiv.Differences.MemKit
import Equiv.Differences.Vellvm.D0039
import Equiv.Whole.Glue

/-! # D-0039, E3: reached, only through D-0047's failing `malloc` (DIFFERENCES.md)

Program `differences/D-0039.ll`: `malloc(i64 8)`, `malloc(i64 16)`, then an `align 16`
`store i128 7` and `load` through the second block. Vellvm ends in UB (its `malloc` aligns to 8).

The claim ("not reached: LLVM2Lean never returns a `malloc` block that is not
16-aligned, whatever the oracle answers") is an argument from the code, and it is false as a
statement about E3. E3 is `∃ o, Agree (obsV p) (obsL m o)`
(`Equiv.Whole.E3`), and `End.Agree .ub .ub` holds whatever the two UB reasons are
(Equiv/Obs.lean:146-150). At an oracle whose internal choices answer `1`, `Libc.allocSucceeds`
fails (LLVM2Lean/IR/Sem/Libc/Base.lean:136), so a `malloc` returns null (D-0047) and the store
through it is UB "null pointer dereference". Both sides then end in UB with no output, and they
agree.

- `D0039_llvm2lean_mallocfail`: at `Orc.ofList [0,0,0,0,0,1] []` only the second `malloc`'s draw
  is `1`, and `runAt` ends in UB "null pointer dereference" (`decide +kernel`, `runAt_ub`).
- `D0039_llvm2lean_orcFail`, `obsL_orcFail`: the same at D-0047's `orcFail` (every internal
  choice `1`), as an `ObsL` of `runL`.
- `obs_runV_D0039`: Vellvm's observation of the file as Vellvm in Lean runs it (`Whole.runV`):
  `.fin {} .ub` (`vstep`).
- **`E3_D0039`**: E3 holds on D-0039.ll, at `orcFail`.
- **`not_agree_zero`**, the mutation (rule 6): the witness needs a failing `malloc`. At
  `Orc.zero`, a `LibOk` oracle (every `malloc` succeeds), LLVM2Lean returns `i32 7` (`obsL_zero`)
  and the two do not agree; `orcFail` is not `LibOk` (`not_libOk_orcFail`). Over *every* `LibOk`
  oracle this is still an argument from `place` (LLVM2Lean/IR/Memory/Mem.lean:547), not a theorem.
-/

namespace Equiv.Differences.D0039E3
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit Equiv.Whole
open Equiv.Differences.D0039 (prog mainFn)
open Equiv.Differences.D0047 (orcFail outLen)

set_option maxRecDepth 100000

/-- The run at `[0,0,0,0,0,1]`, evaluated in the kernel: the second `malloc`'s `allocSucceeds`
draw is `1`, so it returns null and the `align 16` store is UB. -/
theorem prog_run_fail2 : ubOf (Exec.run {} prog (Exec.callSetup prog mainFn [])
    (Orc.ofList [0,0,0,0,0,1] []) (fun _ _ _ => ()) 1000 ()) = some "null pointer dereference" := by
  decide +kernel

/-- **LLVM2Lean, the counterexample to "E3: not reached"**: at `Orc.ofList [0,0,0,0,0,1] []` the
second `malloc` fails, and D-0039.ll ends in UB "null pointer dereference" at the entry point. -/
theorem D0039_llvm2lean_mallocfail :
    ∃ evs s, runAt {} prog mainFn [] (Orc.ofList [0,0,0,0,0,1] []) =
      .ret evs (.error (.ub "null pointer dereference"), s) :=
  runAt_ub prog_run_fail2

/-- The run at D-0047's `orcFail`, evaluated in the kernel. -/
theorem prog_run_orcFail : ubOf (Exec.run {} prog (Exec.callSetup prog mainFn []) orcFail
    (fun _ _ _ => ()) 1000 ()) = some "null pointer dereference" := by decide +kernel

theorem len_orcFail : outLen (Exec.run {} prog (Exec.callSetup prog mainFn []) orcFail
    (fun _ _ _ => ()) 1000 ()) = some 0 := by decide +kernel

/-- **LLVM2Lean at `orcFail`**: both `malloc`s fail, and the store is UB "null pointer
dereference". -/
theorem D0039_llvm2lean_orcFail :
    ∃ evs s, runAt {} prog mainFn [] orcFail = .ret evs (.error (.ub "null pointer dereference"), s) :=
  runAt_ub prog_run_orcFail

/-- `ObsL` at `orcFail`: UB with no output. -/
theorem obsL_orcFail : ObsL (runL prog 0 (pure []) orcFail) = .fin {} .ub := by
  obtain ⟨out, s, hr⟩ := ubOf_some prog_run_orcFail
  have hl := len_orcFail
  rw [hr] at hl
  simp only [outLen, Option.some.injEq] at hl
  have e : out.toList = [] := by simp [Array.size_eq_zero_iff.mp hl]
  letI : Who := Who.main
  rw [Glue.runL_nil, Exec.runAt_of_done {} prog 0 [] orcFail _ 1000 () () out _ hr, e]
  rfl

theorem prog_run_zero : retOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 7)) := by decide +kernel

theorem len_zero : outLen (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some 0 := by decide +kernel

/-- `ObsL` at `Orc.zero`: `i32 7` with no output. -/
theorem obsL_zero : ObsL (runL prog 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 7))) := by
  obtain ⟨out, s, hr⟩ := retOf_some prog_run_zero
  have hl := len_zero
  rw [hr] at hl
  simp only [outLen, Option.some.injEq] at hl
  have e : out.toList = [] := by simp [Array.size_eq_zero_iff.mp hl]
  letI : Who := Who.main
  rw [Glue.runL_nil]
  exact Equiv.Sim.L.ObsL_of_ret (Exec.runAt_of_done {} prog 0 [] Orc.zero _ 1000 () () out _ hr |>.trans
    (by rw [e]; rfl)) rfl

theorem start_prog : startL prog "D-0039.ll" = some (0, pure []) :=
  Glue.startL_main0 (fn := prog.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

section V
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Equiv.Sim Equiv.Sim.Examples
open Equiv.Differences.Vellvm.D0039 (D0039 conv_D0039)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Vellvm.Syntax.ModuleRefs Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG in
set_option maxRecDepth 10000 in
/-- The same `mcfg` after Vellvm in Lean's `link_all` (`D0039` has no `#N`/`!N` reference). -/
theorem conv_linked_D0039 :
    convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [D0039] []))) =
      convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0039)) := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs D0039) =
    some ([], [[]]) := by simp only [D0039, vstr]; rfl
  simp only [link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs D0039 = C at h0 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp only [D0039, vstr, resolve_definition, expand_declaration, resolve_block, expand_fn_attrs,
    resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, h0, metadata_defs, attribute_groups, List.map, List.foldl]
  rfl

set_option maxRecDepth 200000 in
/-- **D-0039, Vellvm side, as Vellvm in Lean runs the file** (`Whole.runV`): UB, no output. -/
theorem obs_runV_D0039 : ObsV (runV D0039) (.fin {} .ub) := by
  unfold runV
  vstep [conv_linked_D0039, conv_D0039]
  simp only [ObsV_Tau, ObsV_Vis_UB, and_self]

/-- **E3 on D-0039.ll** (reached, only through D-0047): at `orcFail` both `malloc`s fail, the
store is UB in LLVM2Lean, and Vellvm's run is UB too; `End.Agree .ub .ub` holds. -/
theorem E3_D0039 (ι : Equiv.Bridge.PtrMap) : E3 ι D0039 prog "D-0039.ll" :=
  ⟨0, pure [], start_prog, _, obs_runV_D0039, orcFail, by rw [obsL_orcFail]; exact ⟨rfl, trivial⟩⟩

/-- **Mutation** (rule 6): at the `LibOk` oracle `Orc.zero`, where every `malloc` succeeds,
LLVM2Lean returns `i32 7` and does not agree with Vellvm's UB. The witness of `E3_D0039` needs
the failing `malloc`. -/
theorem not_agree_zero (ι : Equiv.Bridge.PtrMap) :
    LibOk prog "D-0039.ll" Orc.zero ∧
      ¬ Agree (RetRel ι) (.fin {} .ub) (ObsL (runL prog 0 (pure []) Orc.zero)) := by
  refine ⟨libOk_zero _ _, ?_⟩
  rw [obsL_zero]
  rintro ⟨-, h⟩
  exact h

/-- `orcFail` is not a `LibOk` oracle: the E3 witness is outside `E1ok`'s oracles. -/
theorem not_libOk_orcFail : ¬ LibOk prog "D-0039.ll" orcFail :=
  fun h => h.1 0 rfl

end V

end Equiv.Differences.D0039E3
