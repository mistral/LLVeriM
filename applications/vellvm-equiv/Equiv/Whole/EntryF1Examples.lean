import Equiv.Whole.EntryF1
import Equiv.Corr.FragmentExamples
import Equiv.Corr.Lower

/-!
# `entry_of_F1` on `recurse.ll`

Non-vacuity: on LLVM2Lean's corpus program `stage0/fidelity/recurse.ll` (`@f` recursive, `@main`
calling it), `entry_of_F1` applies with the premises discharged by `inF1_recurse`,
`corrP_recurse` and `lower_F1`, and its witnesses are `@main` at index 1 with `i32 ()`.

Mutation: the per-definition block check with calls *disallowed* (F0's `blockOkD false none`)
fails on `recurse.ll` (`not_F0blocks_recurse`), so `funcs_of_F1`'s calls-allowed conjunct is the
one F1 needs, and is not F0's.
-/

namespace Equiv.Whole.EntryF1Examples

open Equiv.Corr Equiv.Corr.Examples Equiv.Corr.FragmentExamples Equiv.Whole.EntryF1
open LLVM2Lean.IR
open Vellvm.Syntax.RawIdMaps Vellvm.Syntax.CFG Vellvm.Syntax.LLVMAst

/-- `entry_of_F1` on `recurse.ll`: `@main` is LLVM2Lean's function 1, of type `i32 ()`, and the
lowered program's definition 1 has no arguments and an entry block (`hb0`). -/
theorem entry_recurse :
    ∃ df fn, (lower recurseP).m_definitions[1]? = some df ∧ mainIdx recurseM = some 1 ∧
      recurseM.funcs[1]? = some fn ∧ df.df_args = [] ∧ fn.ty = ⟨[], .int 32, false⟩ ∧
      ∃ b0, RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0 := by
  obtain ⟨df, f, fn, -, -, hdf, -, -, -, -, -, -, -, -, hmi, hf, -, -, -, hb0, hcase⟩ :=
    entry_of_F1 recurseP recurseM inF1_recurse corrP_recurse (Equiv.Corr.lower_F1 _ inF1_recurse)
  have h1 : mainIdx recurseM = some 1 := by decide +kernel
  rw [h1] at hmi; cases hmi
  rcases hcase with ⟨hargs, hty, -⟩ | ⟨-, hty, -⟩
  · exact ⟨df, fn, hdf, h1, hf, hargs, hty, hb0⟩
  · exfalso
    have : recurseM.funcs[1]?.map (·.ty) = some ⟨[], .int 32, false⟩ := by decide +kernel
    rw [hf] at this; simp only [Option.map_some, Option.some.injEq] at this
    rw [hty] at this; cases this

/-- The callee `@f` of `recurse.ll` has index 0 on both sides (`callee_idx`). -/
theorem callee_f_recurse :
    ∃ (d : VDef) (fn : Func), (lower recurseP).m_definitions[0]? = some d ∧
      recurseM.funcs[0]? = some fn ∧ fn.name = "f" := by
  obtain ⟨ws, hcw⟩ := corrP_recurse.1
  have hg : Vellvm.Syntax.LLVMAst.Name (string.ofString "f") ∈ defNamesD (lower recurseP) := by
    rw [lower_recurse]; decide +kernel
  obtain ⟨k, d, fn, hd, hf, hn, he⟩ := callee_idx recurseP recurseM ws hcw hg
  have hnm : fn.name = "f" := by
    injection he with h; exact (ofString_inj h).symm
  have hk : k = 0 := by
    rcases k with _ | _ | k
    · rfl
    · exfalso
      have : recurseM.funcs[1]?.map (·.name) = some "main" := by decide +kernel
      rw [hf] at this; simp only [Option.map_some, Option.some.injEq] at this
      rw [hnm] at this; exact absurd this (by decide)
    · exfalso
      have : recurseM.funcs.size = 2 := by decide +kernel
      have := (Array.getElem?_eq_some_iff.1 hf).1; omega
  subst hk
  exact ⟨d, fn, hd, hf, hnm⟩

/-- Mutation: F0's block check (no calls) rejects `recurse.ll`'s definitions. -/
theorem not_F0blocks_recurse :
    ¬ (lower recurseP).m_definitions.all
      (fun d => d.df_instrs.blks.all (blockOkD false none)) = true := by
  rw [lower_recurse]; decide +kernel

end Equiv.Whole.EntryF1Examples
