import Equiv.Whole.F6Full

/-!
# `equiv_F6F_stmt` without `ArgcFileOk` (statements)

`GlueF3.ArgcFileOk m file` asks that an argc `@main` (`i32 (i32, ptr)`) be run on the file name
`"todo"`. No witness inside F6 shows that the premise is
load-bearing: the only program that observes the name's bytes (`argv[0][0]`) is outside `InF6`
(`argvUnused`, D-0020). This file states the premise-free version and reduces it to one lemma.

* `equiv_F6F_noArgc_stmt`: `F6Full.equiv_F6F_stmt` with the `ArgcFileOk` premise dropped. `FileOk`
  stays: it bounds the name's block (`argvSetupL` allocates `len + 1` bytes) below `argvLow + 2^33`,
  where `initAns6` puts `argv`'s array.
* `ArgvFileIndep6`: at an argc `@main` of a program with `InF6`, `CorrP` and `RunHypF6`, and a
  `FileOk` name, Vellvm's observation agrees with LLVM2Lean's run on `file` as soon as it agrees with
  LLVM2Lean's run on `"todo"`, both at `oracleOf6` (which ignores the name, `F6.oracleOf6`'s
  `_file`). It is an LLVM2Lean–LLVM2Lean statement: the two runs differ only in the size and the
  bytes of the name's block, which no reachable instruction reads (`argvUnused`, `NoWildAccess`).
* `noArgc_of_indep`: `equiv_F6F_stmt → ArgvFileIndep6 → equiv_F6F_noArgc_stmt`, proved here. An
  argc `@main` on another name takes `equiv_F6F_stmt` at `"todo"` and transfers it; every other case
  has `ArgcFileOk` already (`argcFileOk_of_ne`).

**Why not generalise `EntryArgcF6`.** Its conclusion `MemF6` relates LLVM2Lean's name block to
Vellvm's `argv` string, which is `"todo"` (`MemRel.alive`, `bytesV`/`CellRel`, `SizeBound`); at any
other name it is false. So the generalisation goes through this L–L transfer and leaves `MemF6`, and
every preservation lemma that reads it, unchanged.

The existing `equiv_F6F_stmt` is unchanged; the new statement is additive. For the dropped premise,
`argv[0][0]` is outside `InF6`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (PtrMap)
open Equiv.Corr (CorrP)
open Equiv.Whole.F6 (RunHypF6 oracleOf6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.GlueF6Full

/-- LLVM2Lean's arguments of an argc `@main` run on the name `file` (`mainArgsL`'s first branch):
`argc = 1` and `argvSetupL file`. -/
abbrev argcArgsL (file : String) : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val) :=
  do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file]

/-- **`equiv_F6F_stmt` without `ArgcFileOk`** (module docstring). A `Prop`; nothing assumes it. -/
def equiv_F6F_noArgc_stmt : Prop :=
  ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
    Equiv.Fragment.InF6 p → CorrP p m → FileOk file → RunHypF6 p →
    ∃ f args, startL m file = some (f, args) ∧
      ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f args (oracleOf6 p m file)))

/-- **The name of the file does not change the agreement** (module docstring): at an argc `@main`
`f` of `m`, an observation `oV` of Vellvm's run that agrees with LLVM2Lean's run on `"todo"` agrees
with LLVM2Lean's run on any `FileOk` name, both at `oracleOf6`. A `Prop`; nothing assumes it. -/
def ArgvFileIndep6 : Prop :=
  ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (f : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func) (oV : Equiv.Obs dvalue),
    Equiv.Fragment.InF6 p → CorrP p m → RunHypF6 p → FileOk file →
    mainIdx m = some f → m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    ObsV (runV p) oV →
    Agree (RetRel ι) oV (ObsL (runL m f (argcArgsL "todo") (oracleOf6 p m "todo"))) →
    Agree (RetRel ι) oV (ObsL (runL m f (argcArgsL file) (oracleOf6 p m file)))

/-- `"todo"` is a `FileOk` name. -/
theorem fileOk_todo' : FileOk "todo" := by unfold FileOk; decide +kernel

/-- **Outside an argc `@main` on another name, `ArgcFileOk` holds**: if `ArgcFileOk m file` fails,
`m`'s `main` is an argc `@main` and `file ≠ "todo"`. -/
theorem argcFileOk_of_ne {m : LLVM2Lean.IR.Module} {file : String}
    (h : ¬ GlueF3.ArgcFileOk m file) :
    ∃ f fn, mainIdx m = some f ∧ m.funcs[f]? = some fn ∧
      fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ ∧ file ≠ "todo" := by
  unfold GlueF3.ArgcFileOk at h
  simp only [Classical.not_forall] at h
  obtain ⟨f, fn, hmi, hf, hty, hne⟩ := h
  exact ⟨f, fn, hmi, hf, hty, hne⟩

/-- **The reduction** (module docstring): `equiv_F6F_stmt` and `ArgvFileIndep6` give
`equiv_F6F_noArgc_stmt`. -/
theorem noArgc_of_indep (h : F6Full.equiv_F6F_stmt) (hI : ArgvFileIndep6) :
    equiv_F6F_noArgc_stmt := by
  intro ι p m file hp hc hF hR
  by_cases hA : GlueF3.ArgcFileOk m file
  · exact h ι p m file hp hc hF hA hR
  obtain ⟨f, fn, hmi, hf, hty, -⟩ := argcFileOk_of_ne hA
  obtain ⟨f', args, hs, oV, hV, hAg⟩ :=
    h ι p m "todo" hp hc fileOk_todo' (GlueF3.argcFileOk_todo m) hR
  rw [Glue.startL_argv hmi hf hty] at hs
  cases hs
  exact ⟨f, argcArgsL file, Glue.startL_argv hmi hf hty, oV, hV,
    hI ι p m file f fn oV hp hc hR hF hmi hf hty hV hAg⟩

end Equiv.Whole.GlueF6Full
