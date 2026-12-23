import Equiv.Sim.Instr

/-!
# The pairing clause at `wild := true`

At `wild := true` a local may hold Vellvm's wildcard pointer `(a, none)` (an `inttoptr`
result) and LLVM2Lean's address without provenance `.noprov a ..`. `PtrRel` relates five shapes of
pointer pair (`Bridge/Val.lean`), and two of them break the byte lock at `true`
(`Ops.PtrBytesFrag … true` is exact per byte: a Vellvm byte with a provenance faces a fragment, one
with the wildcard provenance faces data bits):

* `nullBlockWild`: `(a, none)` against `.val ⟨0, a, []⟩`. Stored, Vellvm writes wildcard bytes and
  LLVM2Lean writes fragments.
* `noprovNil`: `(a, some [])` against `.noprov a ..`. Stored, Vellvm writes provenance-carrying
  bytes and LLVM2Lean writes data bits.

A store therefore keeps the lock only when every stored pointer leaf pair is (wildcard, `.noprov`) or
(provenance, `.val`). This file states that
condition on the locals in scope:

* `WildPair p q`: `p.2 = none ↔ q` is `.noprov`;
* `WildPairV v w`: `WildPair` at every pointer leaf pair of two values, position by position (the
  shapes `ValRel` relates; a non-pointer leaf, or a pair of mismatched shapes, is unconstrained);
* `WildPairs6 sc l ρ`: `WildPairV` at every level of the scope `sc` that names a local;
* `EnvRel6 wild ι sc Γ l ρ`: `EnvRel` at `false`, and `EnvRel ∧ WildPairs6` at `true`. It is
  reducible and defined by cases on `wild`, so at `false` it unfolds to `EnvRel` literally.
  It replaces the `EnvRel` conjunct of `RelF6.AtBlockF6`,
  `RelF6.MidBlockF6`, `GlueF6Step.AtTermF6`, the `CodeStep6`/`LibStep6` inputs and the
  `CodeOk6A`/`CodeOk6L` outputs, so the clause is on the input and the output of every step.

**Rule 6** (`wildPair_*` below): the two shapes at `wild := true`,
`(a, some [aid])` against `.val` and `(a, none)` against `.noprov`, meet it. The `nullBlockWild` and
`noprovNil` pairs are `PtrRel`-related but do not, so the clause is not implied by `EnvRel`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (PtrMap PtrRel ValRel VPtr)
open LLVM2Lean.IR (Env Ctx Val PPtr)

set_option autoImplicit false

namespace Equiv.Whole.WildPairsF6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **One pointer leaf pair**: Vellvm's pointer has the wildcard provenance exactly when LLVM2Lean's
is an address without provenance, whatever its `I2PStamp`. The stamp is quantified, not fixed to
`none`: every runtime `inttoptr` at a non-zero address is stamped (`PPtr.stampR`), and
`PtrRel.noprovNil`/`noprovWild` relate every `st`. Written this way the clause holds after every `inttoptr`. -/
def WildPair (p : VPtr) (q : PPtr) : Prop :=
  p.2 = none ↔ ∃ a res sole st, q = .noprov a res sole st

/-- **Every pointer leaf pair of two values**, position by position, at the shapes `ValRel` relates
(`DVALUE_Struct`/`DVALUE_Array false` against `.agg`, `DVALUE_Array true` against `.vec`). A
non-pointer leaf, and a pair of shapes `ValRel` does not relate, is unconstrained. -/
def WildPairV : dvalue → Val → Prop
  | .DVALUE_Base (.DVALUE_Pointer p), .ptr q => WildPair p q
  | .DVALUE_Struct _ vs, .agg ws => WildPairL vs ws
  | .DVALUE_Array false vs, .agg ws => WildPairL vs ws
  | .DVALUE_Array true vs, .vec ws => WildPairL vs ws
  | _, _ => True
where
  /-- `WildPairV` position by position. -/
  WildPairL : List dvalue → List Val → Prop
    | v :: vs, w :: ws => WildPairV v w ∧ WildPairL vs ws
    | _, _ => True

/-- **The pairing clause on the locals in scope**: at every level of `sc` that names a local `x`,
`x`'s Vellvm value and the level's LLVM2Lean value meet `WildPairV`. -/
def WildPairs6 (sc : Equiv.Corr.Scope) (l : local_env) (ρ : Env) : Prop :=
  ∀ (lvl : Nat) (x : local_id) (dv : dvalue) (w : Val), sc[lvl]? = some (some x) →
    Maps.lookup x l = some dv → ρ[lvl]? = some w → WildPairV dv w

/-- **The environment relation at `wild`**: `Sim.Instr.EnvRel` at `false` (F6a, literally), and
`EnvRel ∧ WildPairs6` at `true` (full F6). -/
@[reducible] def EnvRel6 : Bool → PtrMap → Equiv.Corr.Scope → Ctx → local_env → Env → Prop
  | false, ι, sc, Γ, l, ρ => Equiv.Sim.Instr.EnvRel ι sc Γ l ρ
  | true, ι, sc, Γ, l, ρ => Equiv.Sim.Instr.EnvRel ι sc Γ l ρ ∧ WildPairs6 sc l ρ

/-- `EnvRel6` gives `EnvRel` at every `wild`. -/
theorem EnvRel6.toEnvRel {wild : Bool} {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} (h : EnvRel6 wild ι sc Γ l ρ) : Equiv.Sim.Instr.EnvRel ι sc Γ l ρ := by
  cases wild
  · exact h
  · exact h.1

/-- At `true`, `EnvRel6` is `EnvRel6 false` with the pairing clause. -/
theorem EnvRel6.true_iff {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env} :
    EnvRel6 true ι sc Γ l ρ ↔ EnvRel6 false ι sc Γ l ρ ∧ WildPairs6 sc l ρ := Iff.rfl

/-! ## Rule 6 -/

/-- **Instance**: a pointer of an allocation against its `.val` (`PtrRel.alloc`) is a pair. -/
theorem wildPair_alloc (a : Z) (aid : N) (q : LLVM2Lean.IR.Ptr) : WildPair (a, some [aid]) (.val q) := by
  simp [WildPair]

/-- **Instance**: an `inttoptr` result, `(a, none)` against `.noprov` (`PtrRel.noprovWild`), is a
pair. -/
theorem wildPair_noprovWild (a : Z) (x : BitVec 64) (res : Option LLVM2Lean.IR.Ptr) (sole : Bool)
    (st : Option LLVM2Lean.IR.I2PStamp) : WildPair (a, none) (.noprov x res sole st) := by
  simp [WildPair]

/-- **Mutation**: `PtrRel.nullBlockWild`'s pair, `(a, none)` against the null block's `.val`, is
`PtrRel`-related but is not a pair. -/
theorem not_wildPair_nullBlockWild (ι : PtrMap) (a : Z) :
    PtrRel ι (a, none) (.val ⟨0, BitVec.ofInt 64 a.toInt, []⟩) ∧
      ¬ WildPair (a, none) (.val ⟨0, BitVec.ofInt 64 a.toInt, []⟩) :=
  ⟨.nullBlockWild a, by simp [WildPair]⟩

/-- **Mutation**: `PtrRel.noprovNil`'s pair, `(a, some [])` against `.noprov`, is `PtrRel`-related
but is not a pair. -/
theorem not_wildPair_noprovNil (ι : PtrMap) (a : Z) (res : Option LLVM2Lean.IR.Ptr) (sole : Bool) :
    PtrRel ι (a, some []) (.noprov (BitVec.ofInt 64 a.toInt) res sole) ∧
      ¬ WildPair (a, some []) (.noprov (BitVec.ofInt 64 a.toInt) res sole) :=
  ⟨.noprovNil a res sole, by simp [WildPair]⟩

/-- **The clause is not implied by `EnvRel`**: a one-local scope holding `nullBlockWild`'s pair
meets `EnvRel` but not `EnvRel6 true`. -/
theorem envRel6_true_strict (ι : PtrMap) (x : local_id) (a : Z) :
    let dv := DVALUE_Base (DVALUE_Pointer ((a, none) : VPtr))
    let w := Val.ptr (.val ⟨0, BitVec.ofInt 64 a.toInt, []⟩)
    Equiv.Sim.Instr.EnvRel ι [some x] #[.ptr 0] (Maps.add x dv Maps.empty) #[w] ∧
      ¬ EnvRel6 true ι [some x] #[.ptr 0] (Maps.add x dv Maps.empty) #[w] := by
  intro dv w
  have hE : Equiv.Sim.Instr.EnvRel ι [some x] #[.ptr 0] (Maps.add x dv Maps.empty) #[w] := by
    refine ⟨rfl, rfl, fun lvl y hy => ?_⟩
    match lvl, hy with
    | 0, hy =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
      subst hy
      exact ⟨dv, w, .ptr 0, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl, rfl, _, .ptr,
        .ptr _ _ (.nullBlockWild a)⟩
  refine ⟨hE, fun h => ?_⟩
  have := h.2 0 x dv w rfl (Equiv.Sim.RMLaw.lookup_add_eq _ _ _) rfl
  simp [dv, w, WildPairV, WildPair] at this

end Equiv.Whole.WildPairsF6
