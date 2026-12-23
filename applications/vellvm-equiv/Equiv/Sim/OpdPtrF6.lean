import Equiv.Sim.AddrOpdF6
import Equiv.Sim.InstrF6Ptr

/-!
# F6's `ptr` atom operand as a related value (`opd_ptr_sim6`)

`AddrOpdF6.addr_opd6` with its `AddrCase4` conclusion also read as `ValRel` at `ptr`, the way
`OpdF5.opd_sim5` reads `addr_opd4`'s (`Sim/OpdF5.lean`, the `ptrD` arm). Its premises are
`addr_opd6`'s: `LivePtr4` for the pointer held by the operand's own local (`hLe`) and `NoNoprov ρ`
(`hN`), not F4's frame-wide `LocalsLive4`, which fails at F6.

Consumers: the `ptrtoint`/`icmp ptr` steps of `PtrOpStepF6`, and any other F6
step that reads a `ptr` operand as a value. It is in its own small file,
under a neutral name, so that they can import it without the walk files.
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
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg)
open FVM (Orc)
set_option autoImplicit false


namespace Equiv.Sim.OpdPtrF6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

variable [Who]

omit [Who] in
/-- `AddrCase4` gives `ValRel` at `ptr` (poison, `null`-block, or an allocated block). -/
theorem valRel_of_addrCase4 {μ : MemMap} {m : LLVM2Lean.IR.Mem} {a : dvalue}
    {w : LLVM2Lean.IR.PPtr} (h : AddrCase4 μ m a w) :
    ValRel μ.ι (.DTYPE_Base .DTYPE_Pointer) a (.ptr w) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hb, rfl, -⟩
  · exact ValRel.poison _ (.ptr 0) rfl
  · exact .ptr _ _ (.nullBlock addr)
  · exact .ptr _ _ (.alloc addr aid b base hb)

/-- **An F6 `ptr` atom operand** (module docstring): a non-`argv` F4 atom at `ptr` has a Vellvm value
(`atomVal4`) and an LLVM2Lean value (`EvalsTo`, a `.ptr`) that are related (`ValRel`), and they are
one of the three `AddrCase4` cases (poison, `null`, a live stack, heap or global pointer). -/
theorem opd_ptr_sim6 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {e : exp dtyp} {p : LLVM2Lean.IR.Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    (ha : atomD4 e = true)
    {ex : Option local_id}
    (hLe : ∀ x (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local x) →
      Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) →
      ex ≠ some x → LivePtr4 μ s.mem q)
    (hN : Equiv.Sim.InstrF3.NoNoprov ρ) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok ()) :
    ∃ (a : dvalue) (w : LLVM2Lean.IR.PPtr),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some a ∧
      EvalsTo ρ p o s (.ptr w) ∧ ValRel μ.ι (.DTYPE_Base .DTYPE_Pointer) a (.ptr w) ∧
      AddrCase4 μ s.mem a w := by
  obtain ⟨a, w, h1, h2, h3⟩ := Equiv.Sim.AddrOpdF6.addr_opd6 o hE hO ha hLe hN hxa hG hgo hc
  exact ⟨a, w, h1, h2, valRel_of_addrCase4 h3, h3⟩

/-- **An F6 `ptr` atom operand, value only** (no liveness): `opd_ptr_sim6` without `hLe` and
without `AddrCase4`. A local's value is related by `EnvRel` itself, so no `LivePtr4` is read; this
is the form a `ptrtoint`/`icmp ptr` operand needs, since F6 allows those on a dangling pointer
(`F6.BadDangling` is about accesses only). A constant goes through `addr_opd6`, whose `hLe` is
vacuous on it. -/
theorem opd_ptr_val6 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {e : exp dtyp} {p : LLVM2Lean.IR.Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    (ha : atomD4 e = true) (hN : Equiv.Sim.InstrF3.NoNoprov ρ)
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
    obtain ⟨a, w, h1, h2, h3⟩ := Equiv.Sim.AddrOpdF6.addr_opd6 (ex := none) o hE (.const hK) ha
      (fun _ _ he => by subst he; cases hK) hN (fun _ h => by cases h) hG hgo hc
    exact ⟨a, w, h1, h2, valRel_of_addrCase4 h3⟩

end Equiv.Sim.OpdPtrF6
