import Equiv.Sim.AddrOpdF6W
import Equiv.Whole.WildPairsF6

/-!
# F6's address operand from `EnvRel6 wild` (`addr_opd6E`)

`AddrOpdF6W.addr_opd6W` reads the operand's local through `hW : AidOpd ex l e` (the local pointer has
one allocation id). Every `CodeStep6 … wild`
input carries `WildPairsF6.EnvRel6 wild`, whose pairing clause `WildPairs6` at `wild := true` excludes
the one `PtrRel` pair that `addr_opd6W` needs `hW` for: a local `(a, some [])` facing `PtrRel.noprovNil`
(`(a, some [])` has `p.2 ≠ none`, but its partner is `.noprov`, so `WildPair` fails). At
`wild := false` `EnvRel6` is `EnvRel`, and `noprovNil` is refuted as in `AddrOpdF6.addr_opd6` by
`NoNoprov ρ`, which is `LocalsLive6 … false`'s second half (`RelF6.NoprovOk6 false`).

* `addr_opd6E`: `addr_opd6W` with `hW` replaced by `hE : EnvRel6 wild` and
  `hN : wild = false → NoNoprov ρ`. Same conclusion (`AddrCase4`). Unlike `hW`, a local
  `(a, some [])` against the null block's `.val` (`PtrRel.nullBlock`) is admitted: it is
  `AddrCase4`'s null case, as in `addr_opd6`.

Proof: `AddrOpdF6.addr_opd6_nf`'s local arm without the `NoFrag4` conjunct, with `noprovNil` refuted by
`WildPairs6` at `true` and by `hN` at `false`. The constant arm is `addr_opd6W`'s, where `hW` is
vacuous.

Rule 6 is `WildPairsF6`'s: `not_wildPair_noprovNil` is the mutation this file's refutation reads.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 atomD4 isGlobalD LivePtr4)
open Equiv.Sim.InstrF4Mem
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg)
open FVM (Orc)
set_option autoImplicit false

namespace Equiv.Sim.AddrOpdF6E

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

variable [Who]

/-- **The address operand of an F6 access at any `wild`, from `EnvRel6`** (module docstring):
`AddrOpdF6W.addr_opd6W` with `hW` replaced by `hE : EnvRel6 wild` and `hN : wild = false → NoNoprov ρ`. -/
theorem addr_opd6E {wild : Bool} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {e : exp dtyp} {p : LLVM2Lean.IR.Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hN : wild = false → NoNoprov ρ)
    (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    (ha : atomD4 e = true)
    {ex : Option local_id}
    (hLe : ∀ x (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local x) →
      Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) →
      ex ≠ some x → LivePtr4 μ s.mem q)
    (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok ()) :
    ∃ (a : dvalue) (w : LLVM2Lean.IR.PPtr),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some a ∧
      EvalsTo ρ p o s (.ptr w) ∧ AddrCase4 μ s.mem a w := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.toEnvRel.2.2 lvl x hx
    have htt : t' = .ptr 0 := by
      simp only [LLVM2Lean.IR.Opd.check, hΓ] at hc
      have hc' : t' = .ptr 0 ∧ (LLVM2Lean.IR.Ty.ptr 0).sized = true := by
        simpa [LLVM2Lean.IR.req] using hc
      exact hc'.1
    subst htt
    obtain rfl := TyRel.inj ht' .ptr
    have hex : ex ≠ some x := fun h => hxa x h rfl
    have hav : Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer))
        (.EXP_Ident (.ID_Local x)) = some dv := by
      simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, hl]
    have hev : EvalsTo ρ (.loc lvl) o s w := EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ)
    cases hv with
    | ptr q w hq =>
      have hfin : LivePtrB μ s.mem q → ∃ (a : dvalue) (w' : LLVM2Lean.IR.PPtr),
          Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer))
            (.EXP_Ident (.ID_Local x)) = some a ∧
          EvalsTo ρ (.loc lvl) o s (.ptr w') ∧ AddrCase4 μ s.mem a w' := by
        intro hlv
        obtain ⟨addr, aid, b, base, rfl, hb⟩ := hlv.shape
        cases hq with
        | alloc _ _ b' base' hb' =>
          rw [hb] at hb'; cases hb'
          exact ⟨_, _, hav, hev, .inr (.inr ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩)⟩
      rcases hLe x q rfl hl hex with hlive | hlive | hlive | hq0
      · exact hfin (.inl hlive)
      · exact hfin (.inr (.inl hlive))
      · exact hfin (.inr (.inr hlive))
      · obtain ⟨addr, pr⟩ := q
        simp only at hq0; subst hq0
        cases hq with
        | nullBlock => exact ⟨_, _, hav, hev, .inr (.inl ⟨addr, rfl, rfl⟩)⟩
        | noprovNil _ res sole =>
          exfalso
          cases wild with
          | false =>
            have := hN rfl _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hρ))
            simp [Equiv.Whole.RelF3.valNoprov] at this
          | true =>
            have hp := hE.2 lvl x _ _ hx hl hρ
            simp only [Equiv.Whole.WildPairsF6.WildPairV, Equiv.Whole.WildPairsF6.WildPair] at hp
            exact absurd (hp.mpr ⟨_, res, sole, _, rfl⟩) (by simp)
    | poison _ t hty =>
      cases hty
      exact ⟨_, _, hav, EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ), .inl ⟨rfl, rfl⟩⟩
  | const hK =>
    exact Equiv.Sim.AddrOpdF6W.addr_opd6W o hE.toEnvRel (.const hK) ha hLe
      (fun _ _ he => by subst he; cases hK) hxa hG hgo hc

end Equiv.Sim.AddrOpdF6E
