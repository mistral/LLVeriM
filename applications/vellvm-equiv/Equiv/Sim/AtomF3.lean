import Equiv.Sim.InstrF2

/-!
# F3 atoms with `null`, at any depth (`atomValT3`, `phiVals3`)

`InstrF2.atomVal2` evaluates F2's atoms (`atomD2`) and returns `none` on `null`, top-level or nested
in an aggregate literal. F3's φ operands are `atomD3` at `tyD3` types (`phiOkD3`), which admit
`ptr` and `null`, so `RelF3.AtBlockF3`'s φ values are read by `phiVals3`, over `atomValT3`:
`atomVal2` with `EXP_Null` ↦ Vellvm's `null` at any depth. `InstrF3.atomVal3` (top-level `null`
only) is kept as it is; on F3 operands the two agree, since `ptrConstOk` excludes nested `null`.

`VRun_atomT3` and `VRun_phis3` are Vellvm's runs of these evaluators (as `VRun_atom2`,
`VRun_phis2`). Instance and mutation: `AtomF3Examples` in `RelF3Examples`.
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
open Equiv.Sim.InstrF2 (atomVal2 atomVal2L)

set_option autoImplicit false

namespace Equiv.Sim.AtomF3

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- Vellvm's `null` pointer value. -/
abbrev vnullT : dvalue := DVALUE_Base (DVALUE_Pointer Vellvm.Semantics.Interfaces.Pointer.null)

mutual
/-- The value of an F3 atom at type `t` in the locals `l`: `InstrF2.atomVal2`, with `null` at any
depth of an aggregate literal. -/
def atomValT3 (l : local_env) : Option dtyp → exp dtyp → Option dvalue
  | _, EXP_Null => some vnullT
  | _, EXP_Struct es => (atomValT3L l es).map
      (fun vs => canonicalize_agg (DTYPE_Struct false (es.map Prod.fst)) vs)
  | _, EXP_Array es => (atomValT3L l es).map (fun vs => canonicalize_agg (array_typ_of_texps false es) vs)
  | _, EXP_Vector es => (atomValT3L l es).map (fun vs => canonicalize_agg (array_typ_of_texps true es) vs)
  | _, EXP_Cstring es => (atomValT3L l es).map (fun vs => DVALUE_Array false vs)
  | t, e => atomVal2 l t e
/-- `atomValT3` on typed atoms, in order. -/
def atomValT3L (l : local_env) : List (dtyp × exp dtyp) → Option (List dvalue)
  | [] => some []
  | (t, e) :: r =>
      match atomValT3 l (some t) e, atomValT3L l r with
      | some v, some vs => some (v :: vs)
      | _, _ => none
end

/-- The φ values entering from block `f`, over `atomValT3` (`InstrF2.phiVals2` with `null`). -/
def phiVals3 (l : local_env) (f : block_id) : List ((local_id × phi dtyp) × List (metadata dtyp)) →
    Option (List (local_id × dvalue))
  | [] => some []
  | ((id, Phi _ dt args), _) :: ps =>
      match Vellvm.Utils.Assoc.assoc f args with
      | some op =>
          match atomValT3 l (some dt) op, phiVals3 l f ps with
          | some v, some vs => some ((id, v) :: vs)
          | _, _ => none
      | none => none

theorem denote_exp'_nullT (t : Option dtyp) : denote_exp' t EXP_Null = Ret vnullT := by
  simp only [denote_exp', denote_exp, withCall, ITree.pure_eq, translate_ret]

mutual
theorem VRun_atomT3 {R O : Type} (r : Runner R O) (t : Option dtyp) (e : exp dtyp) (k : dvalue → CFGtop R)
    (s : FusedS) (v : dvalue) (h : atomValT3 (locals s) t e = some v) :
    TauTo (r.run (ITree.bind (denote_exp' t e) k) s) (r.run (k v) s) := by
  cases e with
  | EXP_Null =>
    rw [atomValT3.eq_1] at h; cases h
    rw [denote_exp'_nullT, bind_ret_l]; exact .refl _
  | EXP_Struct es =>
    rw [atomValT3.eq_2, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    rw [InstrF2.denote_exp'_struct, bind_bind]
    refine (VRun_atomT3L r es _ s vs hvs).trans (.of_eq ?_)
    rw [bind_ret_l]
  | EXP_Array es =>
    rw [atomValT3.eq_3, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    rw [InstrF2.denote_exp'_array, bind_bind]
    refine (VRun_atomT3L r es _ s vs hvs).trans (.of_eq ?_)
    rw [bind_ret_l]
  | EXP_Vector es =>
    rw [atomValT3.eq_4, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    rw [InstrF2.denote_exp'_vector, bind_bind]
    refine (VRun_atomT3L r es _ s vs hvs).trans (.of_eq ?_)
    rw [bind_ret_l]
  | EXP_Cstring es =>
    rw [atomValT3.eq_5, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    rw [InstrF2.denote_exp'_cstring, bind_bind]
    refine (VRun_atomT3L r es _ s vs hvs).trans (.of_eq ?_)
    rw [bind_ret_l]
  | _ =>
    refine InstrF2.VRun_atom2 r t _ k s v ?_
    rwa [atomValT3.eq_6 _ _ _ (by intro h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
      (by intro _ h; cases h) (by intro _ h; cases h)] at h
theorem VRun_atomT3L {R O : Type} (r : Runner R O) (es : List (dtyp × exp dtyp)) (k : List dvalue → CFGtop R)
    (s : FusedS) (vs : List dvalue) (h : atomValT3L (locals s) es = some vs) :
    TauTo (r.run (ITree.bind (map_monad (fun te => denote_exp' (some te.1) te.2) es) k) s) (r.run (k vs) s) := by
  match es, h with
  | [], h =>
    simp only [atomValT3L, Option.some.injEq] at h; subst h
    simp only [map_monad, ITree.pure_eq, bind_ret_l]; exact .refl _
  | (t, e) :: es, h =>
    rw [atomValT3L] at h
    split at h
    · rename_i v vs' hv hvs
      cases h
      simp only [map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind]
      refine (VRun_atomT3 r (some t) e _ s v hv).trans ?_
      refine (VRun_atomT3L r es _ s vs' hvs).trans (.of_eq ?_)
      simp only [bind_ret_l]
    · cases h
end

theorem VRun_phis_read3 {R O : Type} (r : Runner R O) (f : block_id)
    (ps : List ((local_id × phi dtyp) × List (metadata dtyp))) (k : List (local_id × dvalue) → CFGtop R)
    (s : FusedS) (vs : List (local_id × dvalue)) (h : phiVals3 (locals s) f ps = some vs) :
    TauTo (r.run (ITree.bind (map_monad (denote_phi f) ps) k) s) (r.run (k vs) s) := by
  induction ps generalizing vs k with
  | nil => cases h; simp only [map_monad, ITree.pure_eq, bind_ret_l]; exact .refl _
  | cons p ps ih =>
    obtain ⟨⟨id, ⟨fm, dt, args⟩⟩, md⟩ := p
    unfold phiVals3 at h
    split at h
    · rename_i op hop
      split at h
      · rename_i v vs' hv hvs
        cases h
        simp only [map_monad, denote_phi, hop, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
        refine (VRun_atomT3 r _ _ _ s v hv).trans ?_
        exact ih _ vs' hvs
      · cases h
    · cases h

/-- **The φs of a block run to `phiVals3`'s values, written into the locals** (`VRun_phis2` over
`atomValT3`). -/
theorem VRun_phis3 {R O : Type} (r : Runner R O) (f : block_id)
    (ps : List ((local_id × phi dtyp) × List (metadata dtyp))) (k : Unit → CFGtop R)
    (s : FusedS) (vs : List (local_id × dvalue)) (h : phiVals3 (locals s) f ps = some vs) :
    TauTo (r.run (ITree.bind (denote_phis f ps) k) s)
      (r.run (k ()) (withLocals s (addAll (locals s) vs))) := by
  simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  refine (VRun_phis_read3 r f ps _ s vs h).trans ?_
  exact VRun_phis_write r vs (k ()) s

end Equiv.Sim.AtomF3
