import Equiv.Sim.VGep
import Lean

/-!
# Re-typing dsimprocs for `vstep`

`veval` reduces values but keeps their proofs and type indices unreduced, so after a few steps a
term can carry a type that equals the expected one only at default transparency (for example a
range proof about `Z_mod_modulus 64 0`, or a `memory_byte` whose width is `xH.xO.xO.xO`).
`simp only [gep_steps_I]` then fails to type-check its instance, and `simp` rejects the term.
These dsimprocs make the steps definitional without unifying types at reducible transparency:

- `vretype`: re-proves the range proof of a closed `bit_int.mkint` by `decide`;
- `vgepI`, `vgepH`: `gep_steps_I`, `gep_steps_h_array` and `gep_steps_h_nil` as definitional steps;
- `vretypePair`: re-types constructor parameters at `Prod.mk` (the bytes of a store);
- `vretypeByte`: re-types the integer of a `BYTE_I` to the byte's width (the bytes of a load).

Use them as extra `vstep` lemmas: `vstep [conv_X, vretypePair, vretype, vgepI, vgepH]`
(D-0019's Vellvm side uses them; the tactic extension adds the law of an `IO_stdout` event).
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
set_option autoImplicit false

namespace Equiv.Sim
section
open Lean Meta in
/-- Re-type the range proof of a `bit_int` value: `veval` keeps proofs unreduced, so after
reduction `mkint ws v h` can carry an `h` whose type mentions the unreduced value (for example
`Z_mod_modulus 64 0` for `v = 0`). The two types are definitionally equal, but only at default
transparency; `simp` then rejects the term. This wraps `h` in a type hint (`id`) at the type
`-1 < v ∧ v < modulus ws`, a definitional step. -/
dsimproc_decl vretype (Vellvm.Numeric.Integers.bit_int.mkint _ _) := fun e => do
  let_expr Vellvm.Numeric.Integers.bit_int.mkint ws v h := e | return .continue
  if v.hasFVar || v.hasMVar || ws.hasFVar || ws.hasMVar then return .continue
  let ty := (← inferType e.getAppFn).bindingBody!.bindingBody!.bindingDomain!
  let want := ty.instantiateRev #[ws, v]
  if ← withReducible (isDefEq (← inferType h) want) then return .continue
  let pf ← mkAuxTheorem want (← mkDecideProof want)
  return .done (mkApp3 e.getAppFn ws v pf)
end
open Lean Meta in
/-- `gep_steps t (DVALUE_I sz i :: vs)` with a concrete `sz ≤ 64` is
`List.cons (signed i, Z.of_N (alloc_size_dtyp t)) <$> gep_steps_h t vs` (`gep_steps_I`), as a
definitional step. `simp only [gep_steps_I]` must type-check the whole target at instances
transparency, which fails when `veval` has left a value at a type equal only up to unfolding
(`dvalue_bv xH.xO.xO.xO` against `memory_byte`); this step does not unify types. -/
dsimproc_decl vgepI (Vellvm.Semantics.Operations.gep_steps (Pa := _) _ _) := fun e => do
  let_expr Vellvm.Semantics.Operations.gep_steps _ t vs := e | return .continue
  let_expr List.cons _ hd tl := vs | return .continue
  let_expr Vellvm.Semantics.DynamicValues.dvalue.DVALUE_Base _ b := hd | return .continue
  let_expr Vellvm.Semantics.DynamicValues.dvalue_base.DVALUE_I _ sz i := b | return .continue
  if sz.hasFVar || sz.hasMVar then return .continue
  -- `gep_steps_I`'s right-hand side at `t sz i tl`; its side condition `Z.leb sz 64 = true` is
  -- checked here by evaluation and holds by `rfl` (the step is definitional: `gep_steps` unfolds)
  let lem ← mkConstWithFreshMVarLevels ``Equiv.Sim.gep_steps_I
  let ty ← instantiateForall (← inferType lem) #[t, sz, i, tl]
  let .forallE _ cond body _ := ty | return .continue
  let_expr Eq _ lhsC _ := cond | return .continue
  unless ← withTransparency .default (isDefEq lhsC (mkConst ``Bool.true)) do return .continue
  let_expr Eq _ lhs rhs := body | return .continue
  unless ← withTransparency .default (isDefEq lhs e) do return .continue
  return .visit rhs

open Lean Meta in
/-- Re-type a constructor value to the type its context expects: `c ps xs : I ps'` where the
context wants `I ps` with `ps` and `ps'` equal only up to unfolding (`veval` leaves the width of a
`memory_byte` as `xH.xO.xO.xO`, the context has `dvalue_bv 8`). Replacing the parameters is a
definitional step. Used at `Prod.mk`, the place the mismatch shows up (the bytes of a store). -/
def retypeCtor (want a : Expr) : MetaM (Option Expr) := do
  let have_ ← inferType a
  if ← withReducible (isDefEq have_ want) then return none
  let .const c us := a.getAppFn | return none
  let some (.ctorInfo ci) := (← getEnv).find? c | return none
  let w ← whnfR want
  unless w.isAppOf ci.induct do return none
  unless ← withTransparency .default (isDefEq have_ want) do return none
  let ps := w.getAppArgs
  unless ps.size == ci.numParams do return none
  return some (mkAppN (mkConst c us) (ps ++ a.getAppArgs.extract ci.numParams a.getAppNumArgs))

open Lean Meta in
dsimproc_decl vretypePair (Prod.mk _ _) := fun e => do
  let_expr Prod.mk α β a b := e | return .continue
  let a' ← retypeCtor α a
  let b' ← retypeCtor β b
  if a'.isNone && b'.isNone then return .continue
  return .done (mkApp4 e.getAppFn α β (a'.getD a) (b'.getD b))

open Lean Meta in
/-- Re-type the integer of a byte: `BYTE_I (sz := w) (mkint ws v h)` where `veval` has left the
width as `ws` (`xH.xO.xO.xO`) and the byte expects `w` (`8`), equal only up to unfolding. Rebuilds
the integer at width `w`, with the range proof re-proved by `decide`, a definitional step. -/
dsimproc_decl vretypeByte (Vellvm.Semantics.DynamicValues.dvalue_bv.BYTE_I (Pa := _) _) := fun e => do
  let_expr Vellvm.Semantics.DynamicValues.dvalue_bv.BYTE_I pa w x := e | return .continue
  let_expr Vellvm.Numeric.Integers.bit_int.mkint ws v _ := x | return .continue
  if w == ws then return .continue
  if v.hasFVar || v.hasMVar || w.hasFVar || w.hasMVar then return .continue
  unless ← withTransparency .default (isDefEq w ws) do return .continue
  let mk := x.getAppFn
  let ty := (← inferType mk).bindingBody!.bindingBody!.bindingDomain!
  let want := ty.instantiateRev #[w, v]
  let pf ← mkAuxTheorem want (← mkDecideProof want)
  return .done (mkApp3 e.getAppFn pa w (mkApp3 mk w v pf))

open Lean Meta in
/-- `gep_steps_h_array` and `gep_steps_h_nil` as definitional steps, without unifying types
(the same reason as `vgepI`). -/
dsimproc_decl vgepH (Vellvm.Semantics.Operations.gep_steps_h (Pa := _) _ _) := fun e => do
  let_expr Vellvm.Semantics.Operations.gep_steps_h _ t vs := e | return .continue
  if vs.isAppOf ``List.nil then
    let ty ← instantiateForall (← inferType (← mkConstWithFreshMVarLevels ``Equiv.Sim.gep_steps_h_nil)) #[t]
    let_expr Eq _ lhs rhs := ty | return .continue
    unless ← withTransparency .default (isDefEq lhs e) do return .continue
    return .visit rhs
  let_expr List.cons _ hd tl := vs | return .continue
  let_expr Vellvm.Syntax.DynamicTypes.dtyp.DTYPE_Array pk n t' := t | return .continue
  let_expr Vellvm.Semantics.DynamicValues.dvalue.DVALUE_Base _ b := hd | return .continue
  let_expr Vellvm.Semantics.DynamicValues.dvalue_base.DVALUE_I _ sz i := b | return .continue
  unless pk.isConstOf ``Bool.false do return .continue
  let ty ← instantiateForall (← inferType (← mkConstWithFreshMVarLevels ``Equiv.Sim.gep_steps_h_array)) #[n, t', sz, i, tl]
  let .forallE _ cond body _ := ty | return .continue
  let_expr Eq _ lhsC _ := cond | return .continue
  unless ← withTransparency .default (isDefEq lhsC (mkConst ``Bool.true)) do return .continue
  let_expr Eq _ lhs rhs := body | return .continue
  unless ← withTransparency .default (isDefEq lhs e) do return .continue
  return .visit rhs

end Equiv.Sim
