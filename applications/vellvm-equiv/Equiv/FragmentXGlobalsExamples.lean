import Equiv.Examples.P3dF4

/-!
# `globalsSmallX`, F4's globals clause (rule-6 pair)

The clause (`Equiv/FragmentX.lean`, last conjunct of `fxfr?`) keeps a module with a global below
`lowBoundX p < 2^62`, so that `MemInvInitF4.GlobalsLow` follows from the fragment and `equiv_F4`
takes no premise for it.

1. **Instance.** `global_array.ll` (`@a : [3 x i32]`, one definition `main`): `lowBoundX = 21 +
   16·1 + (4 + 12) = 53` (`lowBoundX_global_array`), so it passes and stays in F4 and F4fr
   (`inF4_F4_global_array`).
2. **Mutation.** `bigP`: the same program with `@a : [2^62 x i8]`. Every other clause of F4 still
   holds (`inF4Core_big`: F4 with this clause dropped, i.e. the other five conjuncts), but
   `lowBoundX bigP ≥ 2^62`, so `bigP ∉ F4` (`not_inF4_big`). The clause is what keeps it out, so
   it is not implied by the others.
-/

namespace Equiv.FragXGlobalsExamples

open Vellvm.Syntax.LLVMAst Equiv.Fragment Equiv.FragX Equiv.Examples.P3dF4

theorem lowBoundX_global_array : lowBoundX F4_global_arrayP = 53 := by decide +kernel

theorem globalsSmallX_global_array : globalsSmallX F4_global_arrayP = true := by decide +kernel

/-- `global_array.ll` with its global's type replaced by `[2^62 x i8]`. -/
def bigP : Prog :=
  F4_global_arrayP.map fun
    | TLE_Global g => TLE_Global { g with g_typ := TYPE_Array (N.ofNat (2 ^ 62)) (TYPE_I 8) }
    | e => e

/-- `fxfr? 4 false` without its last conjunct (`globalsSmallX` with the reserved-prefix clause
`reservedOk 4`). -/
def f4core? (p : Prog) : Bool :=
  let gl := (globals p).map (·.g_ident)
  let names := defNames p ++ (decls p).map (·.dc_name) ++ gl
  let env : Env :=
    { sigs := defSigs p ++ (decls p).map (fun d => (d.dc_name, d.dc_type)), gl,
      libs := (decls p).map (·.dc_name) }
  p.all (tleX 4 p gl) && (defNames p).contains (Name (string% "main")) && names.Nodup
  && (defs p).all (defX 4 p false env)
  && (defNames p).all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n)

theorem f4_eq_core (p : Prog) : f4? p = (f4core? p && (globalsSmallX p && reservedOk 4 p)) := rfl

/-- **Mutation, the other clauses**: `bigP` passes every other clause of F4 (`globalOk` checks
the type `[2^62 x i8]`, not its size). -/
theorem inF4Core_big : f4core? bigP = true := by decide +kernel

theorem lowBoundX_big : 2 ^ 62 ≤ lowBoundX bigP := by decide +kernel

/-- **Mutation**: `bigP` is out of F4, by the globals clause alone. -/
theorem not_inF4_big : ¬ InF4 bigP := by
  unfold InF4
  rw [f4_eq_core, inF4Core_big]
  simp only [Bool.true_and, Bool.and_eq_true, not_and]
  intro hg _
  simp only [globalsSmallX, Bool.or_eq_true, decide_eq_true_eq] at hg
  rcases hg with hg | hg
  · exact absurd hg (by decide +kernel)
  · have := lowBoundX_big; omega

end Equiv.FragXGlobalsExamples
