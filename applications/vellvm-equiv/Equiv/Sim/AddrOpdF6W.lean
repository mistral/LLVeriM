import Equiv.Sim.OpdPtrF6

/-!
# F6's address operand at `wild := true` (`addr_opd6W`)

At `wild := true` (full F6, with `inttoptr`), `WalkOkF6.LocalsLive6 … true`'s environment clause is
`True`: a local may hold an LLVM2Lean `noprov` pointer, related by `EnvRel` to a Vellvm pointer with
`VPtr.aid? = none` (`PtrRel.noprovNil` at `(a, some [])`, `PtrRel.noprovWild` at `(a, none)`). So
`AddrOpdF6.addr_opd6`'s `hN : NoNoprov ρ`, which refutes `noprovNil` in its local arm, is not
available. These twins replace it by what an *access* gives instead:

* `AidOpd ex l e` (`hW`): the pointer held by the operand's own local (other than `ex`) has one
  allocation id. At an accessed operand it comes from `¬ F6.BadWild`
  (`RelF6LiveW.aidOpd_access`). It refutes `noprovNil` and `noprovWild` (both have `aid? = none`),
  and also `nullBlock`/`nullBlockWild` at a local, which `BadWild` excludes as accesses too.
* `addr_opd6W`: `addr_opd6` with `hN` replaced by `hW`. Same conclusion (`AddrCase4`).
* `opd_ptr_sim6W`: `OpdPtrF6.opd_ptr_sim6` likewise.
* `opd_ptr_val6W`: `OpdPtrF6.opd_ptr_val6` with no `hN` and no `hW` at all: its local arm reads only
  `EnvRel`, and its constant arm goes through `addr_opd6W`, where `hW` is vacuous.

No existing statement changes: these are new names, so `addr_opd6`/`opd_ptr_sim6`/`opd_ptr_val6`
and their consumers (`InstrF6Mem`, `OpAggF6`, `OpSimF6`, `PtrOpStepF6`) build unchanged.
At `wild := false`, `NoNoprov ρ` and `LivePtr4`'s leaves give
`hW` except at a `null`-block local, which `addr_opd6` still admits.

Proof: `addr_opd6W`'s is `AddrOpdF6.addr_opd6_nf`'s without the `NoFrag4` conjunct, with the
local arm's `p.2 = some []` case refuted by `hW` (`VPtr.aid? (addr, some []) = none`) instead of
splitting `PtrRel` and refuting `noprovNil` by `hN`. The two wrappers are proved from it.

Rule 6 (`RelF6LiveWExamples`): a `noprov` pointer (`PtrRel.noprovNil`) is not an `AddrCase4` value,
so `hW` is needed; an allocation's pointer satisfies `AidOpd`, and a local holding `(a, none)` or
`(a, some [])` does not.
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

namespace Equiv.Sim.AddrOpdF6W

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The operand's local holds a single-allocation pointer** (module docstring): if `e` is a local
`x` other than `ex` holding a pointer `q`, then `q` has one allocation id. Vacuous at a constant.
At an accessed operand it is `¬ F6.BadWild`'s content (`RelF6LiveW.aidOpd_access`). -/
def AidOpd (ex : Option local_id) (l : local_env) (e : exp dtyp) : Prop :=
  ∀ x (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local x) →
    Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some x →
    Equiv.Bridge.VPtr.aid? q ≠ none

variable [Who]

/-- **The address operand of an F6 access at `wild := true`** (module docstring): `addr_opd6` with
`hN : NoNoprov ρ` replaced by `hW : AidOpd ex l e`. -/
theorem addr_opd6W {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {e : exp dtyp} {p : LLVM2Lean.IR.Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    (ha : atomD4 e = true)
    {ex : Option local_id}
    (hLe : ∀ x (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local x) →
      Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) →
      ex ≠ some x → LivePtr4 μ s.mem q)
    (hW : AidOpd ex l e) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok ()) :
    ∃ (a : dvalue) (w : LLVM2Lean.IR.PPtr),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some a ∧
      EvalsTo ρ p o s (.ptr w) ∧ AddrCase4 μ s.mem a w := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hx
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
      · exfalso
        obtain ⟨addr, pr⟩ := q
        simp only at hq0; subst hq0
        exact hW x _ rfl hl hex rfl
    | poison _ t hty =>
      cases hty
      exact ⟨_, _, hav, EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ), .inl ⟨rfl, rfl⟩⟩
  | const hK =>
    cases hK with
    | undef ht =>
      cases ht
      exact ⟨_, _, by simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2,
          atomVal, poison_of_dtyp, dtyp_is_empty],
        EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl), .inl ⟨rfl, rfl⟩⟩
    | poison ht =>
      cases ht
      exact ⟨_, _, by simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2,
          atomVal, poison_of_dtyp, dtyp_is_empty],
        EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl), .inl ⟨rfl, rfl⟩⟩
    | zero ht hz =>
      cases ht
      cases hz with
      | zero =>
        exact ⟨_, _, by
          simp only [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2]
          rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
          simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base]; rfl,
          EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl),
          .inr (.inl ⟨0, rfl, rfl⟩)⟩
      | null =>
        exact ⟨_, _, by
          simp only [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2]
          rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
          simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base]; rfl,
          EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl),
          .inr (.inl ⟨0, rfl, rfl⟩)⟩
    | null =>
      exact ⟨_, _, rfl, EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl),
        .inr (.inl ⟨0, rfl, rfl⟩)⟩
    | func hf hn =>
      obtain ⟨g, hg⟩ := hgo rfl _ (.func hf hn)
      cases hg
    | decl hd hn hi =>
      obtain ⟨g, hg⟩ := hgo rfl _ (.decl hd hn hi)
      cases hg
    | global hg hn =>
      rename_i g gl
      subst hn
      obtain ⟨pv, pl, hlk, hgl, hr, hGP⟩ := hG g gl hg
      have hlv : LivePtrB μ s.mem pv := .inr (.inr hGP)
      obtain ⟨addr, aid, b, base, rfl, hb⟩ := hlv.shape
      cases hr with
      | alloc _ _ b' base' hb' =>
        rw [hb] at hb'; cases hb'
        exact ⟨_, _, hlk, run_eval_global ρ g _ o s hgl,
          .inr (.inr ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩)⟩

/-- **An F6 `ptr` atom operand at `wild := true`**: `OpdPtrF6.opd_ptr_sim6` with `hN` replaced by
`hW : AidOpd ex l e` (through `addr_opd6W`). -/
theorem opd_ptr_sim6W {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {e : exp dtyp} {p : LLVM2Lean.IR.Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    (ha : atomD4 e = true)
    {ex : Option local_id}
    (hLe : ∀ x (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local x) →
      Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) →
      ex ≠ some x → LivePtr4 μ s.mem q)
    (hW : AidOpd ex l e) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok ()) :
    ∃ (a : dvalue) (w : LLVM2Lean.IR.PPtr),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some a ∧
      EvalsTo ρ p o s (.ptr w) ∧ ValRel μ.ι (.DTYPE_Base .DTYPE_Pointer) a (.ptr w) ∧
      AddrCase4 μ s.mem a w := by
  obtain ⟨a, w, h1, h2, h3⟩ := addr_opd6W o hE hO ha hLe hW hxa hG hgo hc
  exact ⟨a, w, h1, h2, Equiv.Sim.OpdPtrF6.valRel_of_addrCase4 h3, h3⟩

/-- **An F6 `ptr` atom operand, value only, at `wild := true`**: `OpdPtrF6.opd_ptr_val6` without
`hN`. The local arm reads only `EnvRel` (a `noprov` local is related, as `ValRel`, by
`PtrRel.noprovNil`/`noprovWild`); the constant arm is `addr_opd6W`'s, with `hLe` and `hW` vacuous. -/
theorem opd_ptr_val6W {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {e : exp dtyp} {p : LLVM2Lean.IR.Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    (ha : atomD4 e = true)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok ()) :
    ∃ (a : dvalue) (w : LLVM2Lean.IR.PPtr),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some a ∧
      EvalsTo ρ p o s (.ptr w) ∧ ValRel μ.ι (.DTYPE_Base .DTYPE_Pointer) a (.ptr w) := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hx
    have htt : t' = .ptr 0 := by
      simp only [LLVM2Lean.IR.Opd.check, hΓ] at hc
      have hc' : t' = .ptr 0 ∧ (LLVM2Lean.IR.Ty.ptr 0).sized = true := by
        simpa [LLVM2Lean.IR.req] using hc
      exact hc'.1
    subst htt
    obtain rfl := TyRel.inj ht' .ptr
    obtain ⟨pp, rfl⟩ := Equiv.Sim.InstrF6Ptr.ValRel.ptr_shape hv
    exact ⟨dv, pp, by simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, hl],
      EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ), hv⟩
  | const hK =>
    obtain ⟨a, w, h1, h2, h3⟩ := addr_opd6W (ex := none) o hE (.const hK) ha
      (fun _ _ he => by subst he; cases hK) (fun _ _ he => by subst he; cases hK)
      (fun _ h => by cases h) hG hgo hc
    exact ⟨a, w, h1, h2, Equiv.Sim.OpdPtrF6.valRel_of_addrCase4 h3⟩

end Equiv.Sim.AddrOpdF6W
