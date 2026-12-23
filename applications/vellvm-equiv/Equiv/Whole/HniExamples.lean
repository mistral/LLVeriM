import Equiv.Whole.F0
import Equiv.Corr.FragmentExamples
import Equiv.Whole.HniFX

/-!
# `hni_of_F1` on `recurse.ll` (D-0046)

Instance: on LLVM2Lean's corpus program `stage0/fidelity/recurse.ll` (`@f`, `@main`), `hni_of_F1`
applies (`hni_recurse`): no lowered definition has a Vellvm intrinsic name.

Mutation: `mallocP` is `recurse.ll` with `@f` renamed `@malloc` everywhere (definition and calls).
Every clause of `f1fr?` but D-0046's still holds (`mallocP_other_clauses`), and `@malloc` is a
Vellvm intrinsic name (`malloc_intrinsic`), so the D-0046 clause alone takes it out of F1
(`not_inF1_mallocP`).
-/

namespace Equiv.Whole.HniExamples

open Equiv.Fragment Equiv.Corr.FragmentExamples
open Vellvm.Syntax.LLVMAst

/-- `recurse.ll`'s definitions avoid Vellvm's intrinsic names. -/
theorem hni_recurse : ∀ d ∈ (Equiv.Corr.lower recurseP).m_definitions,
    Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false :=
  hni_of_F1 recurseP inF1_recurse

def renF (n : function_id) : function_id :=
  if n == Name (string% "f") then Name (string% "malloc") else n

def renI : instr typ → instr typ
  | INSTR_Call (t, EXP_Ident (ID_Global n)) args anns obs =>
      INSTR_Call (t, EXP_Ident (ID_Global (renF n))) args anns obs
  | i => i

def renB (b : block typ) : block typ :=
  { b with blk_code := b.blk_code.map fun ((id, i), md) => ((id, renI i), md) }

def renTle : toplevel_entity typ (block typ × List (block typ)) →
    toplevel_entity typ (block typ × List (block typ))
  | TLE_Definition d => TLE_Definition
      { d with df_prototype := { d.df_prototype with dc_name := renF d.df_prototype.dc_name },
               df_instrs := (renB d.df_instrs.1, d.df_instrs.2.map renB) }
  | t => t

/-- `recurse.ll` with `@f` renamed `@malloc`. -/
def mallocP : Prog := recurseP.map renTle

theorem mallocP_names :
    defNames mallocP = [Name (string% "malloc"), Name (string% "main")] := by decide +kernel

theorem malloc_intrinsic :
    Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (Name (string% "malloc")) = true := by
  decide +kernel

/-- Control: every clause of `f1fr? false` except D-0046's holds on `mallocP`. -/
theorem mallocP_other_clauses :
    (mallocP.all tleOk && (defNames mallocP).contains (Name (string% "main"))
      && (defNames mallocP).Nodup
      && (defs mallocP).all (defOk mallocP false (some (defSigs mallocP)))) = true := by
  decide +kernel

/-- Mutation: the D-0046 clause takes `mallocP` out of F1. -/
theorem not_inF1_mallocP : ¬ InF1 mallocP := by decide +kernel

/-! ### F2 … F6 -/

/-- Instance: `recurse.ll` is in F6fr (through F1 ⊆ … ⊆ F6fr), and `hni_of_FX` applies. -/
theorem hni_recurse_F6fr : ∀ d ∈ (Equiv.Corr.lower recurseP).m_definitions,
    Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false :=
  Equiv.Whole.HniFX.hni_of_F6fr recurseP (inF1_recurse.inF2.inF3 (by decide +kernel)).inF4.inF5.inF6.inF6fr

/-- Control: every clause of `fxfr? 6 true` except D-0046's holds on `mallocP`. -/
theorem mallocP_other_clauses_F6fr :
    (let gl := (Equiv.FragX.globals mallocP).map (·.g_ident)
     let names := defNames mallocP ++ (Equiv.FragX.decls mallocP).map (·.dc_name) ++ gl
     let env : Equiv.FragX.Env :=
       { sigs := defSigs mallocP ++ (Equiv.FragX.decls mallocP).map (fun d => (d.dc_name, d.dc_type)),
         gl, libs := (Equiv.FragX.decls mallocP).map (·.dc_name) }
     mallocP.all (Equiv.FragX.tleX 6 mallocP gl) && (defNames mallocP).contains (Name (string% "main"))
       && names.Nodup && (defs mallocP).all (Equiv.FragX.defX 6 mallocP true env)
       && (Equiv.FragX.globalsSmallX mallocP && Equiv.FragX.reservedOk 6 mallocP)) = true := by
  decide +kernel

/-- Mutation: the D-0046 clause takes `mallocP` out of the largest fragment, F6fr (so out of every
F`k` and F`k`fr). -/
theorem not_inF6fr_mallocP : ¬ InF6fr mallocP := by decide +kernel

end Equiv.Whole.HniExamples
