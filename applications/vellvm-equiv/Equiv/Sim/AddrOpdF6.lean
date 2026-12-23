import Equiv.Sim.InstrF4Mem

/-!
# F6's address operand (`addr_opd6`)

`InstrF4Mem.addr_opd4` with its locals premise `LocalsLive4 μ s.mem ex l ρ` replaced by what it reads
of it: `LivePtr4` for the pointer held by the operand's own local (`hLe`), and `NoNoprov ρ` (`hN`).
At F6, `LocalsLive4` fails (a local may hold a dangling stack pointer); `hLe` is given at an accessed
operand by `RelF6.livePtr4_access` (`Whole/RelF6Live.lean`) from `¬ F6.BadDangling`. The conclusion
is `addr_opd4`'s without its `NoFrag4` conjunct, which F6 drops (`RelF6`'s module docstring).

The proof is `addr_opd4`'s (`Sim/InstrF4Mem.lean`) with the two reads of `hL` replaced. It is
`addr_opd4` minus `NoFrag4` and `hL`.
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

namespace Equiv.Sim.AddrOpdF6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

variable [Who]

private theorem addr_opd6_nf {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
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
      EvalsTo ρ p o s (.ptr w) ∧ AddrCase4 μ s.mem a w ∧
      ∀ addr aid b base, a = Equiv.Ops.vptr (addr, some [aid]) → μ.ι.blockOf aid = some (b, base) →
        NoFrag4 μ s ex l → ∀ off q j as, s.mem.byteAt b off ≠ .frag q j as := by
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
      have hnf : ∀ addr aid b base, Equiv.Ops.vptr q = Equiv.Ops.vptr (addr, some [aid]) →
          μ.ι.blockOf aid = some (b, base) → NoFrag4 μ s ex l →
          ∀ off q' j as, s.mem.byteAt b off ≠ .frag q' j as := by
        intro addr aid b base hq' hb hN off q' j as hf
        cases hq'
        exact (hN b off q' j as hf).2 x _ hl hex _ .base addr aid base rfl hb
      have hfin : LivePtrB μ s.mem q → ∃ (a : dvalue) (w' : LLVM2Lean.IR.PPtr),
          Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer))
            (.EXP_Ident (.ID_Local x)) = some a ∧
          EvalsTo ρ (.loc lvl) o s (.ptr w') ∧ AddrCase4 μ s.mem a w' ∧
          ∀ addr aid b base, a = Equiv.Ops.vptr (addr, some [aid]) → μ.ι.blockOf aid = some (b, base) →
            NoFrag4 μ s ex l → ∀ off q j as, s.mem.byteAt b off ≠ .frag q j as := by
        intro hlv
        obtain ⟨addr, aid, b, base, rfl, hb⟩ := hlv.shape
        cases hq with
        | alloc _ _ b' base' hb' =>
          rw [hb] at hb'; cases hb'
          exact ⟨_, _, hav, hev, .inr (.inr ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩), hnf⟩
      rcases hLe x q rfl hl hex with hlive | hlive | hlive | hq0
      · exact hfin (.inl hlive)
      · exact hfin (.inr (.inl hlive))
      · exact hfin (.inr (.inr hlive))
      · obtain ⟨addr, pr⟩ := q
        simp only at hq0; subst hq0
        cases hq with
        | nullBlock => exact ⟨_, _, hav, hev, .inr (.inl ⟨addr, rfl, rfl⟩), hnf⟩
        | noprovNil _ res sole _ =>
          exfalso
          have := hN _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hρ))
          simp [Equiv.Whole.RelF3.valNoprov] at this
    | poison _ t hty =>
      cases hty
      exact ⟨_, _, hav, EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ), .inl ⟨rfl, rfl⟩,
        fun _ _ _ _ h => by cases h⟩
  | const hK =>
    cases hK with
    | undef ht =>
      cases ht
      exact ⟨_, _, by simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2,
          atomVal, poison_of_dtyp, dtyp_is_empty],
        EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl), .inl ⟨rfl, rfl⟩,
        fun _ _ _ _ h => by cases h⟩
    | poison ht =>
      cases ht
      exact ⟨_, _, by simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2,
          atomVal, poison_of_dtyp, dtyp_is_empty],
        EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl), .inl ⟨rfl, rfl⟩,
        fun _ _ _ _ h => by cases h⟩
    | zero ht hz =>
      cases ht
      cases hz with
      | zero =>
        exact ⟨_, _, by
          simp only [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2]
          rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
          simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base]; rfl,
          EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl),
          .inr (.inl ⟨0, rfl, rfl⟩), fun _ _ _ _ h => by cases h⟩
      | null =>
        exact ⟨_, _, by
          simp only [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2]
          rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
          simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base]; rfl,
          EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl),
          .inr (.inl ⟨0, rfl, rfl⟩), fun _ _ _ _ h => by cases h⟩
    | null =>
      exact ⟨_, _, rfl, EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl),
        .inr (.inl ⟨0, rfl, rfl⟩), fun _ _ _ _ h => by cases h⟩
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
        refine ⟨_, _, hlk, run_eval_global ρ g _ o s hgl,
          .inr (.inr ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩), ?_⟩
        intro addr' aid' b' base' heq hb' hN off q j as hf
        cases heq
        rw [hb] at hb'; cases hb'
        exact (hN b off q j as hf).1 g _ hgl rfl

/-- **The address operand of an F6 access** (module docstring): an F4 atom at `ptr` that is not
`argv` evaluates to poison, to `null`, or to a live stack, heap or global pointer, given `LivePtr4`
for the pointer its local holds (`hLe`) and `NoNoprov ρ`. `hLe` is about the operand's own local
only, not F4's `LocalsLive4` over the whole frame: F6 has no frame-wide liveness, and
`RelF6.livePtr4_access` supplies `hLe` from `¬ BadDangling` at the access. -/
theorem addr_opd6 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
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
      EvalsTo ρ p o s (.ptr w) ∧ AddrCase4 μ s.mem a w := by
  obtain ⟨a, w, h1, h2, h3, -⟩ := addr_opd6_nf o hE hO ha hLe hN hxa hG hgo hc
  exact ⟨a, w, h1, h2, h3⟩

end Equiv.Sim.AddrOpdF6
