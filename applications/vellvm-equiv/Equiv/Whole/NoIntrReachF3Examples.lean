import Equiv.Whole.NoIntrReachF3
import Equiv.Examples.P3d

/-!
# Rule 6 for `noIntrReach_of_inF3D`

**Instance.** `stage0/fidelity/recurse.ll` has a call head, `call i32 @f(i32 %m)`, and it is in F3. So
`noIntrReach_recurse` applies the lemma to a run that does reach call heads: `@main`'s first
instruction is one (`main_head_call`), and `libIntr?` is `none` there.

**Mutation.** `recurseMalloc` renames `@f` to `@malloc` in both the definition and the calls.
Every other part of the module is unchanged. The call head is now an intrinsic call
(`libIntr? = some "malloc"`, `malloc_head_intr`), and the module is not in F3
(`not_inF3D_recurseMalloc`): `f3frD?`'s clause that no defined name is an intrinsic, which
`noIntrReach_of_inF3D` relies on, rejects it.
-/

namespace Equiv.Whole.NoIntrReachF3Examples

open Equiv.Corr Equiv.Examples.P3d Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Syntax.CFG
open Equiv.Whole.GlueF4 (libIntr? NoIntrReach)

abbrev V := s0_fidelity_recurseV

theorem inF3D_recurse : InF3D (lower s0_fidelity_recurseP) := by
  rw [lower_s0_fidelity_recurse]; decide +kernel

/-- **The instance**: `recurse.ll`'s F3 run reaches no intrinsic call head. -/
theorem noIntrReach_recurse (F : Equiv.Whole.RunHypF3.FTab) : NoIntrReach s0_fidelity_recurseP F :=
  NoIntrReachF3.noIntrReach_of_inF3D inF3D_recurse F

/-- The head instruction of the entry block of `@main` (the module's last definition). -/
def mainHead (q : VProg) : Option Equiv.Whole.RunHypF3.VInstrT :=
  (q.m_definitions.getLast?).bind fun df => ((blks (df_instrs df)).head?).bind fun b => b.blk_code.head?

/-- `recurse.ll`'s `@main` starts with a call, which is not an intrinsic call. -/
theorem main_head_call : (mainHead V).map Equiv.Whole.RunHypF3.isCall = some true ∧
    (mainHead V).map libIntr? = some none := by decide +kernel

/-- `@f` renamed to `@malloc`. -/
def renG : raw_id → raw_id
  | Name s => if s = string% "f" then Name (string% "malloc") else Name s
  | r => r

def renI : instr dtyp → instr dtyp
  | INSTR_Call (t, EXP_Ident (ID_Global g)) a anns o => INSTR_Call (t, EXP_Ident (ID_Global (renG g))) a anns o
  | i => i

/-- **The mutation**: `recurse.ll` with `@f` named `@malloc`. -/
def recurseMalloc : VProg :=
  { V with m_definitions := V.m_definitions.map fun d =>
      { d with
        df_prototype := { d.df_prototype with dc_name := renG d.df_prototype.dc_name }
        df_instrs := { d.df_instrs with blks := d.df_instrs.blks.map fun b =>
          { b with blk_code := b.blk_code.map fun ((id, i), md) => ((id, renI i), md) } } } }

/-- The mutated call head is an intrinsic call. -/
theorem malloc_head_intr : (mainHead recurseMalloc).map libIntr? = some (some (string% "malloc")) := by
  decide +kernel

/-- The mutation is not in F3. -/
theorem not_inF3D_recurseMalloc : ¬ InF3D recurseMalloc := by decide +kernel

end Equiv.Whole.NoIntrReachF3Examples
