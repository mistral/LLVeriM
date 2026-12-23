import Lean
import Vellvm

/-!
# `veval`: computing closed pure values during symbolic execution

Symbolic execution (`Equiv/Sim/VLaws.lean`) rewrites a tree; the pure values it meets on the way
(sizes, alignments, keys, the bytes of a store) are closed terms of first-order data types, which
reduce in milliseconds. `veval` is a `dsimproc` that reduces such a term — closed, of a type headed
by one of `evalTypes`, and not already a constructor value — at default transparency, and keeps the
result only if it is a constructor value. It is a definitional step (`dsimp`), so the proof term
records no evaluation: the kernel re-checks it by `rfl`, on a closed term of first-order data.
-/

open Lean Meta

namespace Equiv.Sim

/-- Heads of the data types whose closed terms `veval` computes. -/
def evalTypes : List Name := [``N, ``Z, ``positive, ``Bool, ``Nat,
  ``Vellvm.Semantics.EOU.EOU, ``Option, ``List, ``Prod, ``Sum, ``Ordering,
  ``Vellvm.Semantics.DynamicValues.dvalue, ``Vellvm.Semantics.DynamicValues.dvalue_base,
  ``Vellvm.Numeric.Integers.bit_int, ``Vellvm.Semantics.DynamicValues.dvalue_bv,
  ``Vellvm.Semantics.DynamicValues.memory_bit,
  ``Binary.binary_float]

/-- Further data types whose constructor terms count as values. -/
def valueTypes : List Name := [``string, ``ascii, ``Vellvm.Syntax.LLVMAst.raw_id, ``PUnit, ``Unit]

partial def isValue (e : Expr) : MetaM Bool := do
  match e with
  | .lit _ => return true
  | .sort _ => return true
  | _ =>
    let f := e.getAppFn
    match f with
    | .const c _ =>
      match (← getEnv).find? c with
      | some (.ctorInfo ci) =>
        -- only first-order data: a map's internal tree is not a value to compute to
        unless evalTypes.contains ci.induct || valueTypes.contains ci.induct do return false
        -- the inductive's parameters (types, instances) are not data
        (e.getAppArgs.extract ci.numParams e.getAppNumArgs).allM fun a => do
          if (← isType a) || (← isProof a) then return true else isValue a
      | _ => return false
    | _ => return false

def evalType? (e : Expr) : MetaM Bool := do
  let t ← whnfR (← inferType e)
  match t.getAppFn with
  | .const c _ => return evalTypes.contains c
  | _ => return false

/-- Reduce a closed pure term of a first-order data type to its constructor value. -/
dsimproc_decl veval (_) := fun e => do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return .continue
  if ← isValue e then return .continue
  unless ← evalType? e do return .continue
  tryCatchRuntimeEx (do
    let e' ← withTransparency .default <| reduce e (skipTypes := true) (skipProofs := true)
    if ← isValue e' then return .done e' else return .continue)
    (fun _ => return .continue)


/-- The constructor term of Rocq string `s`: one `ascii` per UTF-8 byte, as `string%`. -/
def stringLit (s : String) : Expr := Id.run do
  let mut t : Expr := mkConst ``string.EmptyString
  for byte in s.toUTF8.toList.reverse do
    let n := byte.toNat
    let b (i : Nat) : Expr := if n.testBit i then mkConst ``true else mkConst ``false
    t := mkApp2 (mkConst ``string.String)
      (mkAppN (mkConst ``ascii.Ascii) #[b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7]) t
  return t

/-- `string.ofString "…"` is the literal's constructor term (as `string% "…"`). `Meta` cannot
unfold `String.toUTF8`, the kernel can: the step is definitional and the kernel checks it. -/
dsimproc_decl vstr (string.ofString _) := fun e => do
  let_expr string.ofString a := e | return .continue
  let .lit (.strVal s) := a.consumeMData | return .continue
  return .done (Equiv.Sim.stringLit s)


/-- `RM.find k m` on a closed key and map (a function's block map, `ocfg_map`) computes to
`some b` or `none`. `RM` orders by `RawIDOrd.cmp`, which has no `Std.TransCmp` instance in the
port, so `Std.TreeMap.getElem?_insert` does not apply; the lookup is computed instead, which is a
definitional step. -/
dsimproc_decl vfind (Vellvm.Syntax.RawIdMaps.RM.find _ _) := fun e => do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return .continue
  tryCatchRuntimeEx (do
    let e' ← withTransparency .default <| whnf e
    match_expr e' with
    | Option.none _ => return .done e'
    | Option.some α b =>
      let b' ← withTransparency .default <| reduce b (skipTypes := true) (skipProofs := true)
      return .done (mkApp2 (mkConst ``Option.some e'.getAppFn.constLevels!) α b')
    | _ => return .continue)
    (fun _ => return .continue)

/-- Functions defined by well-founded recursion (or computed through one) that `veval` cannot
reduce at the default transparency: `eval_gep` (through `Store_size_dtyp`/`Dtyp_alignment` of a
struct or array), the size and alignment functions themselves. -/
def wfConsts : List Name := [``Vellvm.Semantics.Operations.Gep.eval_gep,
  ``Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp,
  ``Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment,
  ``Vellvm.Semantics.Implementations.Sizeof.Bit_sizeof_dtyp,
  ``Vellvm.Semantics.Implementations.Sizeof.max_preferred_dtyp_alignment,
  ``Vellvm.Semantics.Interfaces.Sizeof.max_preferred_dtyp_alignment,
  ``Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment,
  ``Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp,
  ``Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp,
  ``Vellvm.Semantics.Interfaces.Sizeof.Sizeof.bit_sizeof_dtyp,
  ``Vellvm.Semantics.Operations.Compare.eval_icmp]

/-- Reduce a closed pure term of a first-order data type that mentions a `wfConsts` function to
its constructor value, unfolding well-founded definitions (`.all` transparency). The step is
definitional and the kernel re-checks it; no native evaluation is used. -/
dsimproc_decl vwf (_) := fun e => do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return .continue
  unless (e.find? fun c => match c with
    | .const n _ => wfConsts.contains n
    | _ => false).isSome do return .continue
  if ← isValue e then return .continue
  unless ← evalType? e do return .continue
  tryCatchRuntimeEx (do
    let e' ← withTransparency .all <| reduce e (skipTypes := true) (skipProofs := true)
    if ← isValue e' then return .done e' else return .continue)
    (fun _ => return .continue)

/-- `memS_bind (Mret x) k` is `k x`, as a definitional step. The lemma `memS_bind_Mret` does the
same, but `simp` must first unify its type argument with the bound value's type, and a value
computed by `veval` can have a type that agrees with it only up to unfolding (`dvalue_bv 8` against
`dvalue_bv xH.xO.xO.xO`, the computed width): at `simp`'s transparency the rewrite then fails, and
a store or load of an integer byte stays stuck. This step does not unify types. -/
dsimproc_decl vbindRet (Vellvm.Semantics.Interfaces.Memory.memS_bind _ _) := fun e => do
  let_expr Vellvm.Semantics.Interfaces.Memory.memS_bind _ _ _ _ _ c k := e | return .continue
  let_expr Vellvm.Semantics.Interfaces.Memory.memS.Mret _ _ _ _ x := c | return .continue
  return .visit (k.beta #[x])

end Equiv.Sim
