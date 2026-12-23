import Equiv.Sim.OpdF5
import Equiv.Sim.TermF4

/-!
# F5's φ operands (`atomValT5`, `phiVals5`)

F5's φ operands are `Corr.atomD5 gl` (`phiOkD5`): F4's atoms plus decimal and `0x` literals at
`float`/`double`, also inside aggregate literals. Vellvm's value of such an operand is
`OpdF5.atomVal5`, which already reads `@g` from the global environment,
`null` at any depth and floating-point literals by `denote_float_syntax_as_float`. So
`atomValT5 := atomVal5` (no extra arm, unlike `TermF4.atomValT4` over `AtomF3.atomValT3`), and
`phiVals5` is `TermF4.phiVals4` over it.

`VRun_atomT5`/`VRun_phis5` are Vellvm's runs of these evaluators (`TermF4.VRun_atomT4`,
`TermF4.VRun_phis4`), from `OpdF5.VRun_atom5`.

Duplication: `phiVals5`, `VRun_phis_read5` and `VRun_phis5` are `TermF4`'s with `atomValT5`.

The relation adds:
* `atomValT5_of_atomValT4`/`phiVals5_of_phiVals4`: F5's evaluators extend F4's, so an F4 entry
  position is an F5 one (`RelF5.AtBlockF5.ofF4`).
* Rule 6 (`Examples`): `phi double [2.0, %entry]` has `phiVals5` value `2.0`'s bits and no `phiVals4`
  value.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr
open Vellvm.Utils.ListUtil (map_monad)
open Equiv.Sim.TermF4 (atomValT4 phiVals4)

set_option autoImplicit false

namespace Equiv.Sim.TermF5

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The value of an F5 φ (or `ret`) operand at type `t`: `OpdF5.atomVal5` (`@g` from `genv`,
floating-point literals, aggregates of F5 atoms, every other atom as `InstrF3.atomVal3`). -/
abbrev atomValT5 (l : local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (t : Option dtyp) (e : exp dtyp) : Option dvalue :=
  Equiv.Sim.OpdF5.atomVal5 l genv t e

/-- The φ values entering from block `f`, over `atomValT5` (`TermF4.phiVals4` at F5). -/
def phiVals5 (l : local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env) (f : block_id) :
    List ((local_id × phi dtyp) × List (metadata dtyp)) → Option (List (local_id × dvalue))
  | [] => some []
  | ((id, Phi _ dt args), _) :: ps =>
      match Vellvm.Utils.Assoc.assoc f args with
      | some op =>
          match atomValT5 l genv (some dt) op, phiVals5 l genv f ps with
          | some v, some vs => some ((id, v) :: vs)
          | _, _ => none
      | none => none

open Equiv.Sim.AtomF3 (atomValT3 atomValT3L) in
mutual
/-- `atomVal5` extends `AtomF3.atomValT3` (aggregate fields with `null`). -/
theorem atomVal5_of_atomValT3 {l : local_env} {genv : Vellvm.Semantics.Handlers.Global.global_env} :
    (t : Option dtyp) → (e : exp dtyp) → (v : dvalue) → atomValT3 l t e = some v →
      Equiv.Sim.OpdF5.atomVal5 l genv t e = some v
  | t, e, v, h => by
      cases e
      case EXP_Null =>
        rw [atomValT3.eq_1] at h; cases h
        cases t <;> rfl
      case EXP_Struct es =>
        rw [atomValT3.eq_2, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        rw [Equiv.Sim.OpdF5.atomVal5.eq_1, atomVal5L_of_atomValT3L es vs hvs]; rfl
      case EXP_Array es =>
        rw [atomValT3.eq_3, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        rw [Equiv.Sim.OpdF5.atomVal5.eq_2, atomVal5L_of_atomValT3L es vs hvs]; rfl
      case EXP_Vector es =>
        rw [atomValT3.eq_4, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        rw [Equiv.Sim.OpdF5.atomVal5.eq_3, atomVal5L_of_atomValT3L es vs hvs]; rfl
      case EXP_Cstring es =>
        rw [atomValT3.eq_5, Option.map_eq_some_iff] at h
        obtain ⟨vs, hvs, rfl⟩ := h
        rw [Equiv.Sim.OpdF5.atomVal5.eq_4, atomVal5L_of_atomValT3L es vs hvs]; rfl
      all_goals
        rw [atomValT3.eq_6 _ _ _ (by intro h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
          (by intro _ h; cases h) (by intro _ h; cases h)] at h
        exact Equiv.Sim.OpdF5.atomVal5_of_atomVal2 t _ v h
/-- `atomVal5_of_atomValT3` on typed atoms. -/
theorem atomVal5L_of_atomValT3L {l : local_env} {genv : Vellvm.Semantics.Handlers.Global.global_env} :
    (es : List (dtyp × exp dtyp)) → (vs : List dvalue) → atomValT3L l es = some vs →
      Equiv.Sim.OpdF5.atomVal5L l genv es = some vs
  | [], vs, h => by simpa [atomValT3L, Equiv.Sim.OpdF5.atomVal5L] using h
  | (t, e) :: r, vs, h => by
      rw [atomValT3L] at h
      split at h
      · rename_i v vs' hv hvs
        cases h
        rw [Equiv.Sim.OpdF5.atomVal5L, atomVal5_of_atomValT3 (some t) e v hv, atomVal5L_of_atomValT3L r vs' hvs]
      · cases h
end

/-- **`atomValT5` extends `atomValT4`**: where F4's φ evaluator has a value, F5's has the same. -/
theorem atomValT5_of_atomValT4 (l : local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (t : Option dtyp) (e : exp dtyp) (v : dvalue) (h : atomValT4 l genv t e = some v) :
    atomValT5 l genv t e = some v := by
  by_cases hg : ∃ g, e = EXP_Ident (ID_Global g)
  · obtain ⟨g, rfl⟩ := hg
    cases t <;> simpa [atomValT4, atomValT5, Equiv.Sim.OpdF5.atomVal5] using h
  · rw [Equiv.Sim.TermF4.atomValT4_of_ne _ _ _ _ (fun g hge => hg ⟨g, hge⟩)] at h
    exact atomVal5_of_atomValT3 t e v h

/-- **`phiVals5` extends `phiVals4`**: F4's φ values are F5's. -/
theorem phiVals5_of_phiVals4 (l : local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (f : block_id) (ps : List ((local_id × phi dtyp) × List (metadata dtyp)))
    (vs : List (local_id × dvalue)) (h : phiVals4 l genv f ps = some vs) : phiVals5 l genv f ps = some vs := by
  induction ps generalizing vs with
  | nil => simpa [phiVals4, phiVals5] using h
  | cons p ps ih =>
    obtain ⟨⟨id, ⟨fm, dt, args⟩⟩, md⟩ := p
    unfold phiVals4 at h
    unfold phiVals5
    split at h
    · rename_i op hop
      rw [hop]
      split at h
      · rename_i v vs' hv hvs
        cases h
        simp only [atomValT5_of_atomValT4 l genv _ _ v hv, ih vs' hvs]
      · cases h
    · cases h

/-- An F5 φ operand runs to `atomValT5`'s value (`OpdF5.VRun_atom5`). -/
theorem VRun_atomT5 {R O : Type} (r : Runner R O) (t : Option dtyp) (e : exp dtyp)
    (k : dvalue → CFGtop R) (s : FusedS) (v : dvalue)
    (h : atomValT5 (locals s) (globals s) t e = some v) :
    TauTo (r.run (ITree.bind (denote_exp' t e) k) s) (r.run (k v) s) :=
  Equiv.Sim.OpdF5.VRun_atom5 r t e k s v h

theorem VRun_phis_read5 {R O : Type} (r : Runner R O) (f : block_id)
    (ps : List ((local_id × phi dtyp) × List (metadata dtyp))) (k : List (local_id × dvalue) → CFGtop R)
    (s : FusedS) (vs : List (local_id × dvalue)) (h : phiVals5 (locals s) (globals s) f ps = some vs) :
    TauTo (r.run (ITree.bind (map_monad (denote_phi f) ps) k) s) (r.run (k vs) s) := by
  induction ps generalizing vs k with
  | nil => cases h; simp only [map_monad, ITree.pure_eq, bind_ret_l]; exact .refl _
  | cons p ps ih =>
    obtain ⟨⟨id, ⟨fm, dt, args⟩⟩, md⟩ := p
    unfold phiVals5 at h
    split at h
    · rename_i op hop
      split at h
      · rename_i v vs' hv hvs
        cases h
        simp only [map_monad, denote_phi, hop, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
        refine (VRun_atomT5 r _ _ _ s v hv).trans ?_
        exact ih _ vs' hvs
      · cases h
    · cases h

/-- **The φs of a block run to `phiVals5`'s values, written into the locals** (`TermF4.VRun_phis4`
at F5). -/
theorem VRun_phis5 {R O : Type} (r : Runner R O) (f : block_id)
    (ps : List ((local_id × phi dtyp) × List (metadata dtyp))) (k : Unit → CFGtop R)
    (s : FusedS) (vs : List (local_id × dvalue)) (h : phiVals5 (locals s) (globals s) f ps = some vs) :
    TauTo (r.run (ITree.bind (denote_phis f ps) k) s)
      (r.run (k ()) (withLocals s (addAll (locals s) vs))) := by
  simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  refine (VRun_phis_read5 r f ps _ s vs h).trans ?_
  exact VRun_phis_write r vs (k ()) s

/-! ## Rule 6 -/

namespace Examples

/-- `double`. -/
def dblT : dtyp := .DTYPE_Base (.DTYPE_FP .FP_double)
/-- The literal `2.0`. -/
def two : float_syntax := .FS_decimal (Decimal.decimal.Decimal
  (Decimal.signed_int.Pos (Decimal.uint.D2 Decimal.uint.Nil)) (Decimal.uint.D0 Decimal.uint.Nil))
/-- `%x = phi double [2.0, %0]`. -/
def phi2 : List ((local_id × phi dtyp) × List (metadata dtyp)) :=
  [((.Anon 1, Phi [] dblT [(.Anon 0, .EXP_Float two)]), [])]

/-- **Instance**: entering from `%0`, `phiVals5` binds `%1` to `2.0` (bits `0x4000000000000000`). -/
theorem phiVals5_phi2 : phiVals5 Maps.empty Maps.empty (.Anon 0) phi2 =
    some [(.Anon 1, DVALUE_Base (DVALUE_Double (Equiv.Bridge.Float.ofBits64 0x4000000000000000#64)))] := by
  rfl

/-- **Mutation**: F4's `phiVals4` has no value on the same φ, so there is no `AtBlockF4` position
after this edge. This is why `AtBlockF5` uses `phiVals5`. -/
theorem phiVals4_phi2 : phiVals4 Maps.empty Maps.empty (.Anon 0) phi2 = none := by
  decide +kernel

/-- **Mutation**: from another predecessor `%2` the φ has no operand, and `phiVals5` has no value. -/
theorem phiVals5_phi2_other : phiVals5 Maps.empty Maps.empty (.Anon 2) phi2 = none := by
  decide +kernel

/-- `%x = phi i32 [3, %0]`. -/
def phiI32 : List ((local_id × phi dtyp) × List (metadata dtyp)) :=
  [((.Anon 1, Phi [] (.DTYPE_Base (.DTYPE_I 32)) [(.Anon 0, .EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D3 Decimal.uint.Nil))))]), [])]

/-- **Instance of `RelF5.PhisAgreeAt`'s agreement**: on an integer φ, F5's φ values are F4's
(the premise of `AtBlockF5.toF4` is met at a block whose φs are these). -/
theorem phiVals5_phiI32 : phiVals5 Maps.empty Maps.empty (.Anon 0) phiI32 =
    phiVals4 Maps.empty Maps.empty (.Anon 0) phiI32 ∧
    (phiVals4 Maps.empty Maps.empty (.Anon 0) phiI32).isSome = true := by
  exact ⟨rfl, rfl⟩

/-- The φ is an F5 φ-node and not an F4 one. -/
theorem phiOkD5_phi2 : Equiv.Corr.phiOkD5 [] (Phi [] dblT [(.Anon 0, .EXP_Float two)]) = true := by
  decide +kernel

theorem not_phiOkD4_phi2 : Equiv.Corr.phiOkD4 [] (Phi [] dblT [(.Anon 0, .EXP_Float two)]) = false := by
  decide +kernel

end Examples

end Equiv.Sim.TermF5
