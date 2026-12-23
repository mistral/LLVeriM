import Equiv.Sim.Call
import Equiv.Sim.AtomF3

/-!
# F4's φ operands with `@g` (`atomValT4`, `phiVals4`)

F4's φ operands are `Corr.atomD4 gl` (`phiOkD4`): F3's atoms plus a global's address `@g`.
Vellvm reads `@g` from the global environment (`Runner.gread`), which `AtomF3.phiVals3` never
does. `atomValT4 l genv` is `atomValT3 l` with `@g ↦ Maps.lookup g genv` at top level, and
`phiVals4` is `phiVals3` over it. On a φ list without `@g` the two agree (`phiVals4_of_phiVals3`).

`VRun_atomT4`/`VRun_phis4` are Vellvm's runs of these evaluators, as `VRun_atom4`
(InstrF4Mem) and `VRun_phis3` (AtomF3).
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
open Equiv.Sim.AtomF3 (atomValT3 phiVals3 VRun_atomT3)

set_option autoImplicit false

namespace Equiv.Sim.TermF4

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The value of an F4 φ operand at type `t`: a global's address `@g` is read from `genv`, every
other atom is `AtomF3.atomValT3`. -/
def atomValT4 (l : local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (t : Option dtyp) : exp dtyp → Option dvalue
  | EXP_Ident (ID_Global g) => Maps.lookup g genv
  | e => atomValT3 l t e

/-- The φ values entering from block `f`, over `atomValT4` (`AtomF3.phiVals3` with `@g`). -/
def phiVals4 (l : local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env) (f : block_id) :
    List ((local_id × phi dtyp) × List (metadata dtyp)) → Option (List (local_id × dvalue))
  | [] => some []
  | ((id, Phi _ dt args), _) :: ps =>
      match Vellvm.Utils.Assoc.assoc f args with
      | some op =>
          match atomValT4 l genv (some dt) op, phiVals4 l genv f ps with
          | some v, some vs => some ((id, v) :: vs)
          | _, _ => none
      | none => none

/-- Off `@g`, `atomValT4` is `atomValT3`. -/
theorem atomValT4_of_ne (l : local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (t : Option dtyp) (e : exp dtyp) (he : ∀ g, e ≠ EXP_Ident (ID_Global g)) :
    atomValT4 l genv t e = atomValT3 l t e := by
  cases e
  case EXP_Ident i =>
    cases i
    case ID_Global g => exact absurd rfl (he g)
    case ID_Local x => rfl
  all_goals rfl

/-- `atomValT3` never reads a global: a `some` from it is `atomValT4`'s value too. -/
theorem atomValT4_of_atomValT3 (l : local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (t : Option dtyp) (e : exp dtyp) (v : dvalue) (h : atomValT3 l t e = some v) :
    atomValT4 l genv t e = some v := by
  cases e
  case EXP_Ident i =>
    cases i
    case ID_Global g =>
      exfalso
      rw [atomValT3.eq_6 _ _ _ (by intro h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
        (by intro _ h; cases h) (by intro _ h; cases h)] at h
      simp [InstrF2.atomVal2] at h
      cases t <;> simp [atomVal] at h
    case ID_Local x => exact h
  all_goals exact h

/-- **`phiVals4` extends `phiVals3`**: F3's φ values are F4's. -/
theorem phiVals4_of_phiVals3 (l : local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (f : block_id) (ps : List ((local_id × phi dtyp) × List (metadata dtyp)))
    (vs : List (local_id × dvalue)) (h : phiVals3 l f ps = some vs) : phiVals4 l genv f ps = some vs := by
  induction ps generalizing vs with
  | nil => simpa [phiVals3, phiVals4] using h
  | cons p ps ih =>
    obtain ⟨⟨id, ⟨fm, dt, args⟩⟩, md⟩ := p
    unfold phiVals3 at h
    unfold phiVals4
    split at h
    · rename_i op hop
      rw [hop]
      split at h
      · rename_i v vs' hv hvs
        cases h
        simp only [atomValT4_of_atomValT3 l genv _ _ v hv, ih vs' hvs]
      · cases h
    · cases h

/-- An F4 φ operand runs to `atomValT4`'s value: `@g` by `Runner.gread`, every other atom by
`AtomF3.VRun_atomT3`. -/
theorem VRun_atomT4 {R O : Type} (r : Runner R O) (t : Option dtyp) (e : exp dtyp) (k : dvalue → CFGtop R)
    (s : FusedS) (v : dvalue) (h : atomValT4 (locals s) (globals s) t e = some v) :
    TauTo (r.run (ITree.bind (denote_exp' t e) k) s) (r.run (k v) s) := by
  by_cases hg : ∃ g, e = EXP_Ident (ID_Global g)
  · obtain ⟨g, rfl⟩ := hg
    rw [Equiv.Sim.Call.denote_exp'_global, bind_vis]
    simp only [bind_ret_l]
    exact r.gread g k s v h
  · rw [atomValT4_of_ne _ _ _ _ (fun g hge => hg ⟨g, hge⟩)] at h
    exact VRun_atomT3 r t e k s v h

theorem VRun_phis_read4 {R O : Type} (r : Runner R O) (f : block_id)
    (ps : List ((local_id × phi dtyp) × List (metadata dtyp))) (k : List (local_id × dvalue) → CFGtop R)
    (s : FusedS) (vs : List (local_id × dvalue)) (h : phiVals4 (locals s) (globals s) f ps = some vs) :
    TauTo (r.run (ITree.bind (map_monad (denote_phi f) ps) k) s) (r.run (k vs) s) := by
  induction ps generalizing vs k with
  | nil => cases h; simp only [map_monad, ITree.pure_eq, bind_ret_l]; exact .refl _
  | cons p ps ih =>
    obtain ⟨⟨id, ⟨fm, dt, args⟩⟩, md⟩ := p
    unfold phiVals4 at h
    split at h
    · rename_i op hop
      split at h
      · rename_i v vs' hv hvs
        cases h
        simp only [map_monad, denote_phi, hop, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
        refine (VRun_atomT4 r _ _ _ s v hv).trans ?_
        exact ih _ vs' hvs
      · cases h
    · cases h

/-- **The φs of a block run to `phiVals4`'s values, written into the locals** (`AtomF3.VRun_phis3`
with `@g`). -/
theorem VRun_phis4 {R O : Type} (r : Runner R O) (f : block_id)
    (ps : List ((local_id × phi dtyp) × List (metadata dtyp))) (k : Unit → CFGtop R)
    (s : FusedS) (vs : List (local_id × dvalue)) (h : phiVals4 (locals s) (globals s) f ps = some vs) :
    TauTo (r.run (ITree.bind (denote_phis f ps) k) s)
      (r.run (k ()) (withLocals s (addAll (locals s) vs))) := by
  simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  refine (VRun_phis_read4 r f ps _ s vs h).trans ?_
  exact VRun_phis_write r vs (k ()) s

end Equiv.Sim.TermF4
