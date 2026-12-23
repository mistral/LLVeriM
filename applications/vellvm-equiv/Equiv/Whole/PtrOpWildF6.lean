import Equiv.Whole.PtrOpStepF6

/-!
# `wild := true` helpers of the address-operation steps

Shared by the `ptrtoint` arm, the `icmp ptr` arm, and `I2PSim6` of
`PtrOpI2PF6.PtrOpSimNIW6`/`I2PSim6`. Each is the
`PtrOpStepF6`/`OpdPtrF6`/`GepFactsF6` lemma of the same name without the `W`, with `NoNoprov ρ`
dropped (it is `RelF6.NoprovOk6 true ρ = True` at `wild := true`) or with `wild` threaded:

| name | from | change |
|------|------|--------|
| `localsLive6_of_liveF6W` | `GepFactsF6.localsLive6_of_liveF6W` at `true` | `LiveF6 … true → LocalsLive6 … true`; the (L0) wildcard leaf `p.2 = none` is `NullOrWild6 true`'s second disjunct |
| `opd_ptr_val6W` | `OpdPtrF6.opd_ptr_val6` | no `hN : NoNoprov ρ` (neither branch reads it: a local is related by `EnvRel` alone, a constant does not read `ρ`) |
| `ptrtoint_step6W`, `icmpPtr_step6W` | `PtrOpStepF6.ptrtoint_step6`/`icmpPtr_step6` | no `hNp`; `ptrtoint_exec`/`icmpPtr_exec` already take a `noprov` operand (`PtrRel.noprovNil`/`noprovWild`) |
| `LivePtr6.escapeW`, `LocalsLive6.escapeW`, `LocalsLive6.addIntW` | `PtrOpStepF6`'s versions | at any `wild` |
| `intRes_sim6W` | `PtrOpStepF6.intRes_sim6` | `EnvRel6 wild`/`LocalsLive6 … wild` in, `CodeSim6A … wild` out (an integer result meets `WildPairV`, `OpWildF6.wildPairV_of_noPtr`) |
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Whole.PtrOpWildF6

/-! ## A `ptr` atom operand without `NoNoprov` -/

section Opd
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 atomD4 isGlobalD LivePtr4)
open Equiv.Sim.InstrF4Mem
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg)
open FVM (Orc)
variable [Who]

/-- **A constant `ptr` atom** (`AddrOpdF6.addr_opd6`'s `const` branch, which reads neither `ρ`'s
`NoNoprov` nor `EnvRel`): poison, `null`, or a live global pointer. -/
theorem addr_const6 {μ : MemMap} {m : Module} {l : local_env}
    {ρ : Env} {s : St} {e : exp dtyp} {k : LLVM2Lean.IR.Const} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hK : Equiv.Corr.ConstRel m (.DTYPE_Base .DTYPE_Pointer) e k)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e) :
    ∃ (a : dvalue) (w : LLVM2Lean.IR.PPtr),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some a ∧
      EvalsTo ρ (.const k) o s (.ptr w) ∧ AddrCase4 μ s.mem a w := by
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

/-- **An F6 `ptr` atom operand, value only, on full F6** (`OpdPtrF6.opd_ptr_val6` without
`hN : NoNoprov ρ`): a local is related by `EnvRel` (its `noprov` leaf, if any, by
`PtrRel.noprovNil`/`noprovWild`), a constant by `addr_const6`. -/
theorem opd_ptr_val6W {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {e : exp dtyp} {p : LLVM2Lean.IR.Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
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
    obtain ⟨a, w, h1, h2, h3⟩ := addr_const6 (l := l) (ρ := ρ) o hK hG hgo
    exact ⟨a, w, h1, h2, Equiv.Sim.OpdPtrF6.valRel_of_addrCase4 h3⟩

end Opd

/-! ## The `ptrtoint` / `icmp ptr` steps without `NoNoprov` -/

section Steps
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Whole.RunHypF3 (VPos SegAt EvalTo)
open Equiv.Whole.PtrOpStepF6 (UnnamedVal ptrtoint_exec_err icmpPtr_exec_err)
open Vellvm.Semantics.Handlers.Local (local_env)
open Vellvm.Syntax.LLVMAst (global_id local_id)
open Equiv.Sim.OpdF5 (atomVal5)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
open Equiv.Sim.InstrF4Mem (GlobalOpd)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Bridge (VState ValRel)
open Equiv.Sim.InstrF6Ptr (NotArgvVal addrAt_of_noArgv keep_expose ptrtoint_exec icmpPtr_exec)
variable [Who]

/-- **Full F6's `ptrtoint` step, outcome split**: `PtrOpStepF6.ptrtoint_step6` without
`hNp : NoNoprov ρ` (`opd_ptr_val6W`). A `noprov` operand (an `inttoptr` result) gives an integer:
`ptrtoint_exec` covers `PtrRel.noprovNil`/`noprovWild`. -/
theorem ptrtoint_step6W {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {σ : VState} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {e : exp dtyp} {a : Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (sz : positive) (fl : CastFlags) (fp : FpCfg) (sl : I2PSlice)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ)
    (hO : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e a)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.cast .ptrtoint fl .ptr (.int sz.toNat) a) = .ok ())
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e) {wild : Bool}
    (hM : MemF6 μ σ s.mem wild Ad) (hN : NullBlk s.mem)
    (hlab : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → s.mem.labelAt b = false)
    (hna : ∀ v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v → Equiv.Sim.InstrF6Ptr.NotExemptVal E v)
    (hr : ∀ v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v →
      sz.toNat ≤ 64 ∨ ∀ p, v = DVALUE_Base (DVALUE_Pointer p) → Equiv.Bridge.InRange64 p) :
    ∃ v vres, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v ∧
      convert_impure Ptrtoint (DTYPE_Base DTYPE_Pointer) v (DTYPE_Base (DTYPE_I sz)) = pure vres ∧
      ((∃ w s', (Inst.exec ρ (.cast .ptrtoint fl .ptr (.int sz.toNat) a) [] fp sl : M Val).run o s =
          .ret [] (.ok w, s') ∧ ValRel μ.ι (DTYPE_Base (DTYPE_I sz)) vres w ∧
          (s' = s ∨ ∃ q, s' = s.expose q) ∧
          MemF6 μ σ s'.mem wild Ad ∧ GlobalsLive4 μ m genv s') ∨
        UnnamedVal μ.ι s.mem v) := by
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc : Opd.check m Γ a (.ptr 0) = .ok () := hops (a, .ptr 0) (by simp [Inst.opdTys])
  obtain ⟨v, pp, hv4, hev, hrel⟩ := opd_ptr_val6W o hE hO hG hgo hc
  have hv := Equiv.Sim.OpdF5.atomVal5_of_atomVal4 hv4
  obtain ⟨vres, hcv, x, s', hrun, hok, hs'⟩ := ptrtoint_exec sz fl ρ a fp sl o s
    (Equiv.Sim.InstrF6Ptr.addrAt_of_except (Equiv.Whole.RelF6.AdCarry.read hM.addr) (hna v hv)) hN hM.inv.rel.mapped hev hrel (hr v hv)
  refine ⟨v, vres, hv, hcv, ?_⟩
  cases x with
  | ok w =>
    have hs2 : s' = s ∨ ∃ q, s' = s.expose q := by
      rcases hs' with h | ⟨q, -, h⟩
      · exact .inl h
      · exact .inr ⟨q, h⟩
    refine .inl ⟨w, s', hrun, hok, hs2, ?_⟩
    rcases hs' with rfl | ⟨q, -, rfl⟩
    · exact ⟨hM, hG⟩
    · rw [St.mem_expose]
      exact ⟨Equiv.Sim.MemEscapeF6.MemF6.escape hM q.blk, Equiv.Sim.MemEscapeF6.GlobalsLive4.expose hG q⟩
  | error e' => exact .inr (ptrtoint_exec_err sz fl ρ a fp sl o s hN hlab hev hrel hrun)

/-- **Full F6's pointer `icmp` step, outcome split**: `PtrOpStepF6.icmpPtr_step6` without
`hNp : NoNoprov ρ` (`opd_ptr_val6W`). `icmpPtr_exec` compares a `noprov` operand by address. -/
theorem icmpPtr_step6W {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {σ : VState} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {e₁ e₂ : exp dtyp} {a b : Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (c : icmp) (ss : Bool) (fp : FpCfg) (sl : I2PSlice)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ)
    (hO₁ : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e₁ a)
    (hO₂ : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e₂ b)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) = .ok ())
    (hG : GlobalsLive4 μ m genv s) (hgo₁ : GlobalOpd m e₁) (hgo₂ : GlobalOpd m e₂) {wild : Bool}
    (hM : MemF6 μ σ s.mem wild Ad) (hN : NullBlk s.mem)
    (hna₁ : ∀ v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₁ = some v →
      Equiv.Sim.InstrF6Ptr.NotExemptVal E v)
    (hna₂ : ∀ v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₂ = some v →
      Equiv.Sim.InstrF6Ptr.NotExemptVal E v)
    (hlab : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → s.mem.labelAt b = false) :
    ∃ v₁ v₂ vres, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₁ = some v₁ ∧
      atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₂ = some v₂ ∧
      Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer) v₁ v₂ =
        pure vres ∧
      ((∃ w, (Inst.exec ρ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) [] fp sl : M Val).run o s =
          .ret [] (.ok w, s) ∧ ValRel μ.ι (DTYPE_Base (DTYPE_I 1)) vres w) ∨
        UnnamedVal μ.ι s.mem v₁ ∨ UnnamedVal μ.ι s.mem v₂) := by
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc₁ : Opd.check m Γ a (.ptr 0) = .ok () := hops (a, .ptr 0) (by simp [Inst.opdTys])
  have hc₂ : Opd.check m Γ b (.ptr 0) = .ok () := hops (b, .ptr 0) (by simp [Inst.opdTys])
  obtain ⟨v₁, pa, hv₁', hev₁, hrel₁⟩ := opd_ptr_val6W o hE hO₁ hG hgo₁ hc₁
  obtain ⟨v₂, pb, hv₂', hev₂, hrel₂⟩ := opd_ptr_val6W o hE hO₂ hG hgo₂ hc₂
  have hv₁ := Equiv.Sim.OpdF5.atomVal5_of_atomVal4 hv₁'
  have hv₂ := Equiv.Sim.OpdF5.atomVal5_of_atomVal4 hv₂'
  obtain ⟨vres, hcv, x, hrun, hok⟩ := icmpPtr_exec c ss ρ a b fp sl o s
    (Equiv.Sim.InstrF6Ptr.addrAt_of_except (Equiv.Whole.RelF6.AdCarry.read hM.addr) (hna₁ v₁ hv₁))
    (Equiv.Sim.InstrF6Ptr.addrAt_of_except (Equiv.Whole.RelF6.AdCarry.read hM.addr) (hna₂ v₂ hv₂)) hN
    hM.inv.rel.mapped hlab hev₁ hev₂ hrel₁ hrel₂
  refine ⟨v₁, v₂, vres, hv₁, hv₂, hcv, ?_⟩
  cases x with
  | ok w => exact .inl ⟨w, hrun, hok⟩
  | error e' => exact .inr (icmpPtr_exec_err c ss ρ a b fp sl o s hN hlab hev₁ hev₂ hrel₁ hrel₂ hrun)

/-- **Full F6's pointer `icmp e, e` step** (`PtrOpStepF6.icmpPtr_step6_self` through
`opd_ptr_val6W`): no address premise. -/
theorem icmpPtr_step6W_self {Ad} {μ : MemMap} {σ : VState} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {e : exp dtyp} {a b : Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (c : icmp) (ss : Bool) (fp : FpCfg) (sl : I2PSlice)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ)
    (hO₁ : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e a)
    (hO₂ : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e b)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) = .ok ())
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e) {wild : Bool}
    (hM : MemF6 μ σ s.mem wild Ad) (hN : NullBlk s.mem)
    (hlab : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → s.mem.labelAt b = false) :
    ∃ v vres, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v ∧
      Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer) v v =
        pure vres ∧
      ((∃ w, (Inst.exec ρ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) [] fp sl : M Val).run o s =
          .ret [] (.ok w, s) ∧ ValRel μ.ι (DTYPE_Base (DTYPE_I 1)) vres w) ∨
        UnnamedVal μ.ι s.mem v) := by
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc₁ : Opd.check m Γ a (.ptr 0) = .ok () := hops (a, .ptr 0) (by simp [Inst.opdTys])
  have hc₂ : Opd.check m Γ b (.ptr 0) = .ok () := hops (b, .ptr 0) (by simp [Inst.opdTys])
  obtain ⟨v₁, pa, hv₁', hev₁, hrel₁⟩ := opd_ptr_val6W o hE hO₁ hG hgo hc₁
  obtain ⟨v₂, pb, hv₂', hev₂, hrel₂⟩ := opd_ptr_val6W o hE hO₂ hG hgo hc₂
  have hv₁ := Equiv.Sim.OpdF5.atomVal5_of_atomVal4 hv₁'
  have hv₂ := Equiv.Sim.OpdF5.atomVal5_of_atomVal4 hv₂'
  rw [hv₁] at hv₂
  cases hv₂
  obtain ⟨vres, hcv, hr⟩ := Equiv.Whole.PtrOpStepF6.icmpPtr_self_exec c ss ρ a b fp sl o s hN
    hM.inv.rel.mapped hlab hev₁ hev₂ hrel₁ hrel₂
  exact ⟨v₁, vres, hv₁, hcv, hr⟩

/-- **Full F6's pointer `icmp` step at the head form**: `icmpPtr_step6W` with `NotExemptVal` only
when `e₁ ≠ e₂`; `icmp e, e` goes through `icmpPtr_step6W_self` (`PtrOpStepF6.icmpPtr_step6_hd`). -/
theorem icmpPtr_step6W_hd {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {σ : VState} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {e₁ e₂ : exp dtyp} {a b : Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (c : icmp) (ss : Bool) (fp : FpCfg) (sl : I2PSlice)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ)
    (hO₁ : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e₁ a)
    (hO₂ : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e₂ b)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) = .ok ())
    (hG : GlobalsLive4 μ m genv s) (hgo₁ : GlobalOpd m e₁) (hgo₂ : GlobalOpd m e₂) {wild : Bool}
    (hM : MemF6 μ σ s.mem wild Ad) (hN : NullBlk s.mem)
    (hna : e₁ ≠ e₂ → ∀ e v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v →
      e ∈ [e₁, e₂] → Equiv.Sim.InstrF6Ptr.NotExemptVal E v)
    (hlab : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → s.mem.labelAt b = false) :
    ∃ v₁ v₂ vres, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₁ = some v₁ ∧
      atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₂ = some v₂ ∧
      Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer) v₁ v₂ =
        pure vres ∧
      ((∃ w, (Inst.exec ρ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) [] fp sl : M Val).run o s =
          .ret [] (.ok w, s) ∧ ValRel μ.ι (DTYPE_Base (DTYPE_I 1)) vres w) ∨
        UnnamedVal μ.ι s.mem v₁ ∨ UnnamedVal μ.ι s.mem v₂) := by
  by_cases hab : e₁ = e₂
  · subst hab
    obtain ⟨v, vres, hv, hcv, hr⟩ := icmpPtr_step6W_self o c ss fp sl hE hO₁ hO₂ hw hG hgo₁ hM hN hlab
    exact ⟨v, v, vres, hv, hv, hcv, hr.imp_right .inl⟩
  · exact icmpPtr_step6W o c ss fp sl hE hO₁ hO₂ hw hG hgo₁ hgo₂ hM hN
      (fun v h => hna hab e₁ v h (by simp)) (fun v h => hna hab e₂ v h (by simp)) hlab

end Steps

/-! ## The locals invariant at `wild` -/

section Locals
open Equiv.Whole.LiveBridgeF3 (mem_dvPtrs_of_ptrIn mem_dvAids_of_mem_dvPtrs)
open Equiv.Whole.WalkOkF6 (LocalsLive6 LivePtr6)
open LLVM2Lean.IR (Env Mem BlockId)
open Vellvm.Syntax.LLVMAst (local_id)

/-- **`RelF6.LiveF6` gives `WalkOkF6.LocalsLive6`**: `GepFactsF6.localsLive6_of_liveF6W` at `wild := true`
(one proof, kept under this name for its callers). -/
theorem localsLive6_of_liveF6W {μ : Equiv.Bridge.MemMap} {ex : Option local_id}
    {x : Equiv.Whole.RunHypF3.VPos} {ρ : Env} {mem : Mem}
    (h : Equiv.Whole.RelF6.LiveF6 μ ex x ρ mem true) :
    LocalsLive6 μ mem ex (Equiv.Sim.VInstr.locals x.st) ρ true :=
  Equiv.Whole.GepFactsF6.localsLive6_of_liveF6W h

/-- `PtrOpStepF6.LivePtr6.escape` at any `wild` (the 4th disjunct does not read the memory). -/
theorem LivePtr6.escapeW {μ : Equiv.Bridge.MemMap} {m : Mem} {p : Equiv.Bridge.VPtr} {wild : Bool}
    (h : LivePtr6 μ m p wild) (b' : BlockId) : LivePtr6 μ (m.escape b') p wild := by
  cases wild
  · exact Equiv.Whole.PtrOpStepF6.LivePtr6.escape h b'
  · rcases h with h | h | h | h
    · exact (Equiv.Whole.PtrOpStepF6.LivePtr6.escape (p := p) (.inl h) b').weaken
    · exact (Equiv.Whole.PtrOpStepF6.LivePtr6.escape (p := p) (.inr (.inl h)) b').weaken
    · exact (Equiv.Whole.PtrOpStepF6.LivePtr6.escape (p := p) (.inr (.inr (.inl h))) b').weaken
    · exact .inr (.inr (.inr h))

/-- `PtrOpStepF6.LocalsLive6.escape` at any `wild`. -/
theorem LocalsLive6.escapeW {μ : Equiv.Bridge.MemMap} {m : Mem} {ex l ρ} {wild : Bool}
    (h : LocalsLive6 μ m ex l ρ wild) (b' : BlockId) : LocalsLive6 μ (m.escape b') ex l ρ wild :=
  ⟨fun x v hx hex p hp => LivePtr6.escapeW (h.1 x v hx hex p hp) b', h.2⟩

/-- `PtrOpStepF6.LocalsLive6.addInt` at any `wild`: a new integer local keeps `LocalsLive6 … wild`. -/
theorem LocalsLive6.addIntW {μ : Equiv.Bridge.MemMap} {m : Mem} {ex : Option local_id}
    {l : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env} {x : local_id}
    {v : Vellvm.Semantics.DynamicValues.dvalue} {w : LLVM2Lean.IR.Val} {wild : Bool}
    (h : LocalsLive6 μ m ex l ρ wild) (hv : ∀ p, ¬ Equiv.Sim.InstrF3.PtrIn p v)
    (hw : Equiv.Whole.RelF3.valNoprov w = false) :
    LocalsLive6 μ m ex (Maps.add x v l) (ρ.push w) wild := by
  refine ⟨fun y u hy hey p hp => ?_, ?_⟩
  · rw [Equiv.Sim.RMLaw.lookup_add] at hy
    by_cases hxy : x = y
    · subst hxy; simp only [ite_true, Option.some.injEq] at hy; subst hy; exact absurd hp (hv p)
    · simp only [hxy, ite_false] at hy; exact h.1 y u hy hey p hp
  · cases wild
    · intro u hu
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact h.2 u hu
      · exact hw
    · trivial

end Locals

/-! ## An integer-result step at `wild` -/

section IntRes
open Vellvm.Syntax.CFG Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Vellvm.Semantics.LLVMEvents Equiv.Sim.InstrF3
open Equiv.Bridge (VState ValRel TyRel MemMap)
open Equiv.Whole.WalkOkF6 (LocalsLive6 LivePtr6 CodeSim6A CodeLeaf6)
open Equiv.Whole.RelF6 (MemF6)
variable [Who]

/-- **An integer-result step at `wild`** (`PtrOpStepF6.intRes_sim6` with `EnvRel6 wild` and
`LocalsLive6 … wild` in and `CodeSim6A … wild` out; `LocalsLive6.addIntW`/`escapeW`; the written
local meets `WildPairV` by `OpWildF6.wildPairV_of_noPtr`). -/
theorem intRes_sim6W {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env} {σ : VState} {s s' : St}
    {x : Vellvm.Syntax.LLVMAst.local_id} {ins : Vellvm.Syntax.LLVMAst.instr Vellvm.Syntax.DynamicTypes.dtyp}
    {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    {Side : MemMap → Vellvm.Semantics.Handlers.Local.local_env → Env → VState → St → Prop}
    {ex : Option Vellvm.Syntax.LLVMAst.local_id} {sz : positive}
    {vres : Vellvm.Semantics.DynamicValues.dvalue} {w : Val} {wild : Bool}
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hx : x ∉ sc.filterMap id)
    (hty : TyRel (.DTYPE_Base (.DTYPE_I sz)) i.resultTy)
    (hok : ValRel μ.ι (.DTYPE_Base (.DTYPE_I sz)) vres w)
    (hL : LocalsLive6 μ s.mem ex l ρ wild) (hfr : s.mem.frames ≠ [])
    (hna : ∀ t anns, ins ≠ Vellvm.Syntax.LLVMAst.INSTR_Alloca t anns)
    (hs : s' = s ∨ ∃ q, s' = s.expose q) (hM : MemF6 μ σ s'.mem wild Ad)
    (hV : ∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
      st.1 = σ → locals st = l → globals st = genv →
      TauTo (r.run (ITree.bind (denote_code [((Vellvm.Syntax.LLVMAst.IId x, ins), md)] va) kv) st)
        (r.run (kv ()) (withLocals st (Maps.add x vres l))))
    (hstep : ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (FVM.blockStep (instsB cfg m call f fn lb t ρ ([i] ++ rest))).run o s =
        (FVM.blockStep (instsB cfg m call f fn lb t (ρ.push w) rest)).run o s')
    (hpost : Side μ (Maps.add x vres l) (ρ.push w) σ s') :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((Vellvm.Syntax.LLVMAst.IId x, ins), md)] [i] wild Ad := by
  obtain ⟨hnp, hnw⟩ := Equiv.Whole.PtrOpStepF6.intVal_facts hok
  have hE2 := Equiv.Whole.WildPairsF6.EnvRel6.push hE hx hty hok
    (fun _ => Equiv.Whole.OpWildF6.wildPairV_of_noPtr hok hnp hnw)
  have hl : ∀ y, some y ∉ Equiv.Corr.codeSlots [((Vellvm.Syntax.LLVMAst.IId x, ins), md)] →
      Maps.lookup y (Maps.add x vres l) = Maps.lookup y l := by
    intro y hy
    refine Equiv.Sim.RMLaw.lookup_add_ne _ _ fun h => hy ?_
    subst h; simp [Equiv.Corr.codeSlots, Equiv.Corr.slotOf]
  refine .inl ⟨μ, Maps.add x vres l, ρ.push w, σ, s',
    ⟨MemMap.Le.refl _, ?_, hM, ?_, AllocaNew.refl _ _ _ _, AllocaFresh.single hna, ?_,
      fun fs fr h => ⟨fr, h⟩, ?_, ?_, hstep, Equiv.Whole.PtrOpStepF6.CodeLeaf6.addInt hnp⟩, ?_, hpost⟩
  · simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf] using hE2
  · rcases hs with rfl | ⟨q, rfl⟩
    · exact LocalsLive6.addIntW hL hnp hnw
    · rw [St.mem_expose]; exact LocalsLive6.escapeW (LocalsLive6.addIntW hL hnp hnw) q.blk
  · rcases hs with rfl | ⟨q, rfl⟩
    · exact Equiv.Whole.GlueF6Step.CodeKeep6.of4 (Equiv.Sim.CodeSim4.CodeKeep4.of3
        (CodeKeep.add (fun _ _ h => h) (fun fr h b hb => ⟨fr, h, hb⟩)
          (fun _ fr h b hb => ⟨fr, h, hb⟩)))
    · rw [St.mem_expose]; exact Equiv.Whole.GlueF6Step.CodeKeep6.escape q.blk hl
  · rcases hs with rfl | ⟨q, rfl⟩
    · exact LFrameStep.refl hfr
    · have h := LFrameStep.refl hfr
      exact ⟨by simpa [St.mem_expose] using h.1, rfl, rfl, rfl, rfl, rfl⟩
  · intro T O r va kv st h1 h2 h3
    have := hV r va kv st h1 h2 h3
    subst h1
    exact this
  · rcases hs with rfl | ⟨q, rfl⟩ <;> rfl

end IntRes

end Equiv.Whole.PtrOpWildF6
