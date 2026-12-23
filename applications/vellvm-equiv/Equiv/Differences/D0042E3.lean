import Equiv.Differences.D0042
import Equiv.Differences.D0047
import Equiv.Differences.MemKit
import Equiv.Differences.Vellvm.D0042
import Equiv.Whole.Glue
import LLVM2Lean.Frontend.LLDef

/-! # D-0042, E3 on `dfree.ll` and `dfree_direct.ll`: reached, only through D-0047's failing `malloc`

Programs `dfree_direct.ll` (`free(p)`, `malloc(16)`,
`free(p)`, `ret 1`) and `dfree.ll` (`free(p)`, `q = malloc(16)`, `free(p)` if `p == q`, `ret 1`,
else `ret 2`). Vellvm returns `i32 1` on both (its `malloc` reuses `p`'s address).

"Not reached" is false as a statement about E3: an oracle list that places `q` at `p`'s address
makes LLVM2Lean give UB "double free", but this concerns only the oracles that place blocks.
E3 is `∃ o, Agree (obsV p) (obsL m o)` (`Equiv.Whole.E3`). At D-0047's `orcFail` (every internal
choice `1`) `Libc.allocSucceeds` fails (LLVM2Lean/IR/Sem/Libc/Base.lean:136), so both `malloc`s
return null (D-0047); `free(null)` does nothing; `dfree.ll`'s `p == q` holds (null = null). Both
programs then return `i32 1` with no output, as Vellvm does.

- `E3_dfreeDirect`, `E3_dfree`: E3 holds on each, at `orcFail`.
- The mutation (rule 6), `not_agree_zero_dfreeDirect`, `not_agree_zero_dfree`: at the `LibOk`
  oracle `Orc.zero` (every `malloc` succeeds) LLVM2Lean gives UB "double free" on
  `dfree_direct.ll` and `ret 2` on `dfree.ll`, so the two do not agree there. The witness needs the
  failing `malloc`.
- D-0042.ll itself and `free_oob16.ll` are not affected: at `orcFail`, `free(gep null, 16)` is UB
  (nonzero offset) and `free_oob16.ll` returns 2, while Vellvm returns 1.
-/

namespace Equiv.Differences.D0042E3
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit Equiv.Whole
open Equiv.Differences.D0042 (progDfree mainFn whyOf whyOf_some)
open Equiv.Differences.D0047 (orcFail outLen)

set_option maxRecDepth 100000

-- `dfree.ll`, with the target lines `ll_def` requires.
ll_def progDfreeBr "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 16)
  call void @free(ptr %p)
  %q = call ptr @malloc(i64 16)
  %eq = icmp eq ptr %p, %q
  br i1 %eq, label %a, label %b
a:
  call void @free(ptr %p)
  ret i32 1
b:
  ret i32 2
}
"

/-- A run that returns `v` with no output is observed as `.fin {} (.ret v)`. -/
theorem obsL_of_run {m : Module} {o : Orc} {v : Val}
    (h : retOf (Exec.run {} m (Exec.callSetup m 0 []) o (fun _ _ _ => ()) 1000 ()) = some v)
    (hl : outLen (Exec.run {} m (Exec.callSetup m 0 []) o (fun _ _ _ => ()) 1000 ()) = some 0) :
    ObsL (runL m 0 (pure []) o) = .fin {} (.ret v) := by
  obtain ⟨out, s, hr⟩ := retOf_some h
  rw [hr] at hl
  simp only [outLen, Option.some.injEq] at hl
  have e : out.toList = [] := by simp [Array.size_eq_zero_iff.mp hl]
  letI : Who := Who.main
  rw [Glue.runL_nil]
  exact Equiv.Sim.L.ObsL_of_ret (Exec.runAt_of_done {} m 0 [] o _ 1000 () () out _ hr |>.trans
    (by rw [e]; rfl)) rfl

/-! ## `dfree_direct.ll` -/

theorem dfreeDirect_run_orcFail : retOf (Exec.run {} progDfree (Exec.callSetup progDfree mainFn [])
    orcFail (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 1)) := by decide +kernel

theorem dfreeDirect_len_orcFail : outLen (Exec.run {} progDfree (Exec.callSetup progDfree mainFn [])
    orcFail (fun _ _ _ => ()) 1000 ()) = some 0 := by decide +kernel

/-- **LLVM2Lean, `dfree_direct.ll` at `orcFail`**: both `malloc`s return null, both `free`s do
nothing, and `main` returns `i32 1`. -/
theorem D0042_llvm2lean_dfreeDirect_orcFail :
    ∃ evs s, runAt {} progDfree mainFn [] orcFail = .ret evs (.ok (.ret (.int 32 (.val 1))), s) :=
  runAt_ret dfreeDirect_run_orcFail

theorem obsL_dfreeDirect_orcFail :
    ObsL (runL progDfree 0 (pure []) orcFail) = .fin {} (.ret (.int 32 (.val 1))) :=
  obsL_of_run dfreeDirect_run_orcFail dfreeDirect_len_orcFail

theorem dfreeDirect_len_zero : outLen (Exec.run {} progDfree (Exec.callSetup progDfree mainFn [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some 0 := by decide +kernel

/-- `ObsL` at `Orc.zero`: UB (\"double free\", `D0042_llvm2lean_dfree`) with no output. -/
theorem obsL_dfreeDirect_zero : ObsL (runL progDfree 0 (pure []) Orc.zero) = .fin {} .ub := by
  obtain ⟨out, s, hr⟩ := whyOf_some Equiv.Differences.D0042.progDfree_run
  have hl := dfreeDirect_len_zero
  rw [hr] at hl
  simp only [outLen, Option.some.injEq] at hl
  have e : out.toList = [] := by simp [Array.size_eq_zero_iff.mp hl]
  letI : Who := Who.main
  rw [Glue.runL_nil, Exec.runAt_of_done {} progDfree 0 [] Orc.zero _ 1000 () () out _ hr, e]
  rfl

theorem start_dfreeDirect : startL progDfree "dfree_direct.ll" = some (0, pure []) :=
  Glue.startL_main0 (fn := progDfree.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `dfree.ll` -/

theorem dfree_run_orcFail : retOf (Exec.run {} progDfreeBr (Exec.callSetup progDfreeBr 0 [])
    orcFail (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 1)) := by decide +kernel

theorem dfree_len_orcFail : outLen (Exec.run {} progDfreeBr (Exec.callSetup progDfreeBr 0 [])
    orcFail (fun _ _ _ => ()) 1000 ()) = some 0 := by decide +kernel

/-- **LLVM2Lean, `dfree.ll` at `orcFail`**: both `malloc`s return null, so `p == q`, the second
`free(p)` does nothing, and `main` returns `i32 1`. -/
theorem D0042_llvm2lean_dfree_orcFail :
    ∃ evs s, runAt {} progDfreeBr 0 [] orcFail = .ret evs (.ok (.ret (.int 32 (.val 1))), s) :=
  runAt_ret dfree_run_orcFail

theorem obsL_dfree_orcFail :
    ObsL (runL progDfreeBr 0 (pure []) orcFail) = .fin {} (.ret (.int 32 (.val 1))) :=
  obsL_of_run dfree_run_orcFail dfree_len_orcFail

theorem dfree_run_zero : retOf (Exec.run {} progDfreeBr (Exec.callSetup progDfreeBr 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 2)) := by decide +kernel

theorem dfree_len_zero : outLen (Exec.run {} progDfreeBr (Exec.callSetup progDfreeBr 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some 0 := by decide +kernel

/-- `ObsL` at `Orc.zero`: the second `malloc` places `q` elsewhere, and `main` returns `i32 2`. -/
theorem obsL_dfree_zero :
    ObsL (runL progDfreeBr 0 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 2))) :=
  obsL_of_run dfree_run_zero dfree_len_zero

theorem start_dfree : startL progDfreeBr "dfree.ll" = some (0, pure []) :=
  Glue.startL_main0 (fn := progDfreeBr.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

section V
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Equiv.Sim Equiv.Sim.Examples
open Equiv.Differences.Vellvm.D0042 (D0042_dfree D0042_dfree_direct conv_D0042_dfree
  conv_D0042_dfree_direct)
open Equiv.Bridge (PtrMap ValRel)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Vellvm.Syntax.ModuleRefs Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG in
set_option maxRecDepth 10000 in
/-- `dfree_direct`'s `mcfg` after Vellvm in Lean's `link_all` (no `#N`/`!N` reference). -/
theorem conv_linked_dfreeDirect :
    convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [D0042_dfree_direct] []))) =
      convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0042_dfree_direct)) := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc"))
      (callee_attrs D0042_dfree_direct) = some ([], [[]]) := by
    simp only [D0042_dfree_direct, vstr]; rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free"))
      (callee_attrs D0042_dfree_direct) = some ([], [[]]) := by
    simp only [D0042_dfree_direct, vstr]; rfl
  simp only [link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs D0042_dfree_direct = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp only [D0042_dfree_direct, vstr, resolve_definition, expand_declaration, resolve_block,
    expand_fn_attrs, resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata,
    merge_callee_attrs, expand_annotations, merge_arg_attrs,
    Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find, h0, h1, metadata_defs,
    attribute_groups, List.map, List.foldl]
  rfl

open Vellvm.Syntax.ModuleRefs Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG in
set_option maxRecDepth 10000 in
/-- `dfree`'s `mcfg` after Vellvm in Lean's `link_all`. -/
theorem conv_linked_dfree :
    convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [D0042_dfree] []))) =
      convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0042_dfree)) := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc"))
      (callee_attrs D0042_dfree) = some ([], [[]]) := by
    simp only [D0042_dfree, vstr]; rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free"))
      (callee_attrs D0042_dfree) = some ([], [[]]) := by
    simp only [D0042_dfree, vstr]; rfl
  simp only [link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs D0042_dfree = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp only [D0042_dfree, vstr, resolve_definition, expand_declaration, resolve_block,
    expand_fn_attrs, resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata,
    merge_callee_attrs, expand_annotations, merge_arg_attrs,
    Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find, h0, h1, metadata_defs,
    attribute_groups, List.map, List.foldl]
  rfl

set_option maxRecDepth 200000 in
/-- **`dfree_direct.ll`, Vellvm side, as Vellvm in Lean runs the file** (`Whole.runV`): `i32 1`. -/
theorem obs_runV_dfreeDirect :
    ObsV (runV D0042_dfree_direct) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))) := by
  unfold runV
  vstep [conv_linked_dfreeDirect, conv_D0042_dfree_direct, Std.TreeMap.maxKey?_eq_getLast?_keys]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- **`dfree.ll`, Vellvm side, as Vellvm in Lean runs the file** (`Whole.runV`): `i32 1`. -/
theorem obs_runV_dfree :
    ObsV (runV D0042_dfree) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))) := by
  unfold runV
  vstep [conv_linked_dfree, conv_D0042_dfree, Std.TreeMap.maxKey?_eq_getLast?_keys]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

/-- **E3 on `dfree_direct.ll`** (reached, only through D-0047): at `orcFail` both `malloc`s fail,
`free(null)` does nothing, and both sides return `i32 1` with no output. -/
theorem E3_dfreeDirect (ι : PtrMap) : E3 ι D0042_dfree_direct progDfree "dfree_direct.ll" :=
  ⟨0, pure [], start_dfreeDirect, _, obs_runV_dfreeDirect, orcFail, by
    rw [obsL_dfreeDirect_orcFail]
    exact ⟨rfl, ValRel.int (ι := ι) 32 (Integers.repr 32 1)⟩⟩

/-- **E3 on `dfree.ll`** (reached, only through D-0047): at `orcFail` both `malloc`s return null,
`p == q`, the second `free(p)` does nothing, and both sides return `i32 1` with no output. -/
theorem E3_dfree (ι : PtrMap) : E3 ι D0042_dfree progDfreeBr "dfree.ll" :=
  ⟨0, pure [], start_dfree, _, obs_runV_dfree, orcFail, by
    rw [obsL_dfree_orcFail]
    exact ⟨rfl, ValRel.int (ι := ι) 32 (Integers.repr 32 1)⟩⟩

/-- **Mutation** (rule 6), `dfree_direct.ll`: at the `LibOk` oracle `Orc.zero` LLVM2Lean gives UB
\"double free\" and does not agree with Vellvm's `i32 1`. -/
theorem not_agree_zero_dfreeDirect (ι : PtrMap) :
    LibOk progDfree "dfree_direct.ll" Orc.zero ∧
      ¬ Agree (RetRel ι) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1))))
        (ObsL (runL progDfree 0 (pure []) Orc.zero)) := by
  refine ⟨libOk_zero _ _, ?_⟩
  rw [obsL_dfreeDirect_zero]
  rintro ⟨-, h⟩
  exact h

/-- **Mutation** (rule 6), `dfree.ll`: at `Orc.zero` the second `malloc` places `q` elsewhere,
LLVM2Lean returns `i32 2`, and it does not agree with Vellvm's `i32 1`. -/
theorem not_agree_zero_dfree (ι : PtrMap) :
    LibOk progDfreeBr "dfree.ll" Orc.zero ∧
      ¬ Agree (RetRel ι) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1))))
        (ObsL (runL progDfreeBr 0 (pure []) Orc.zero)) := by
  refine ⟨libOk_zero _ _, ?_⟩
  rw [obsL_dfree_zero]
  rintro ⟨-, h⟩
  generalize hw : (LLVM2Lean.IR.Val.int 32 (.val 2#32)) = w at h
  cases h with
  | int => exact absurd hw (by decide)

/-- `orcFail` is not a `LibOk` oracle: the witnesses are outside `E1ok`'s oracles. -/
theorem not_libOk_orcFail_dfree : ¬ LibOk progDfreeBr "dfree.ll" orcFail ∧
    ¬ LibOk progDfree "dfree_direct.ll" orcFail :=
  ⟨fun h => h.1 0 rfl, fun h => h.1 0 rfl⟩

end V

end Equiv.Differences.D0042E3
