import Equiv.Whole.RelF6AddrExceptSites
import Equiv.Whole.RelF6AdCarry

/-!
# A reader end to end at the route's `Ad`

`RelF6.MemF6` has an address parameter `Ad` (default `AddrAgreeNoArgv`). The
relocation route runs at `RelF6.AdAA R K = AddrAgreeExcept (ArgvAid ∨ R) ∧ RelocAgree R K`
(`R` the relocated allocations, `K` the constant
`relocK`). This file takes one address reader, `ptrtoint`, from a `MemF6` at `AdAA R K` to a
`MemF6` at `AdAA R K`:

* The only carry the readers' post-states need is `AdCarry.of_addr` (`Mem.escape` for `ptrtoint`;
  `icmp`, `load`, `puts` and `free` at address `0` leave the memory unchanged).
* The escape post-state uses `MemEscapeF6.MemF6.escape`, generic over `[AdCarry Ad E New]`,
  at `adCarry_AA R K`; `InstrF6Ptr.keep_expose` is inlined.
* `MemF6.toAA`: F6's current `MemF6` is one at `AdAA R K` when nothing mapped is relocated.
* `ptrtoint_step_AA`: `InstrF6Ptr.ptrtoint_step` at `Ad := AdAA R K`. `hA` is `hM.addr.1`, the
  operand premise is `NotExemptVal (ArgvAid ∨ R)` (NoRelocObs's `ptrtoint` arm), without
  `NotRelocVal`, and the post-state's `MemF6` is at `AdAA R K` again.
* `addr?_zero_AA`: `free` at address `0` at `AdAA R K`. The other readers need no copy:
  `InstrF6Ptr.icmpPtr_step_except` and `InstrF6Mem.load_core6_except` take `hM` at any `Ad` and the
  exemption separately, so at `AdAA R K` they apply with `hA := hM.addr.1`; `puts`'s copies take
  `MemRel` and `hA` directly.

* `icmp p, p` (the same operand on both sides is exempt from the head arm):
  `evalBits_self`, `icmp_ptr_self_agree` and `icmpPtr_step_self` at any `Ad`, with no address premise
  and no `NotExemptVal`.

Rule 6 is in `RelF6ReadersAAExamples`.

**Status:** proved. All declarations use only `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelF6.ReadersAA

open Equiv.Bridge Equiv.Ops Equiv.Ops.PtrIntAgree
open LLVM2Lean.IR FVM
open Equiv.Whole.RelF6 (MemF6 AddrAgreeExcept RelocAgree ArgvAid AddrAgreeNoArgv AdCarry)
open Equiv.Sim.MemEscapeF6
open Equiv.Whole.RelF6 (AdAA adCarry_AA adAA_of_noArgv)

/-- **F6's current `MemF6` is one at the route's `Ad`** when no mapped allocation is relocated
(`adAA_of_noArgv`, in the `addr` field), given the placement regions `RegionsR`. -/
theorem MemF6.toAA {R : N → Prop} {K : Int} {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool}
    (hR : ∀ aid e, μ.ι.blockOf aid = some e → ¬ R aid) (h : MemF6 μ σ m wild)
    (hg : Equiv.Whole.RelF6.Reloc.RegionsR R μ.ι m) :
    MemF6 μ σ m wild (AdAA R K) :=
  { h with addr := adAA_of_noArgv hR h.addr hg }

section
variable [Who]
open Vellvm.Semantics.Handlers.Local (local_env)
open Vellvm.Syntax.LLVMAst (global_id local_id exp icmp Ptrtoint)
open Equiv.Sim.OpdF5 (atomVal5)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 LivePtr4)
open Equiv.Sim.InstrF4Mem (GlobalOpd EvalsTo)
open Equiv.Sim.InstrF6Ptr (NotExemptVal addrAt_of_except ptrtoint_exec ValRel.ptr_shape)

/-- **F6a's `ptrtoint` step at the route's `Ad`** (`InstrF6Ptr.ptrtoint_step` with
`hM : MemF6 … (AdAA R K)`): `AddrAgreeExcept (ArgvAid ∨ R)` is `hM.addr.1`, the operand is outside
`ArgvAid ∨ R` (`hna`, NoRelocObs's `ptrtoint` arm), and the post-state's `MemF6` is at `AdAA R K`. -/
theorem ptrtoint_step_AA {R : N → Prop} {K : Int} {μ : MemMap} {σ : VState} {m : Module}
    {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {e : exp dtyp} {a : Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (sz : positive) (fl : CastFlags) (fp : FpCfg) (sl : I2PSlice)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ)
    (hO : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e a)
    (ha : Equiv.Corr.tatomD5 gl (DTYPE_Base DTYPE_Pointer, e) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.cast .ptrtoint fl .ptr (.int sz.toNat) a) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ) (hxa : Equiv.Sim.InstrF3.NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF6 μ σ s.mem false (AdAA R K)) (hN : NullBlk s.mem)
    (hna : ∀ v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v →
      NotExemptVal (fun a => ArgvAid a ∨ R a) v)
    (hr : ∀ v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v →
      sz.toNat ≤ 64 ∨ ∀ p, v = DVALUE_Base (DVALUE_Pointer p) → InRange64 p) :
    ∃ v vres, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v ∧
      convert_impure Ptrtoint (DTYPE_Base DTYPE_Pointer) v (DTYPE_Base (DTYPE_I sz)) = pure vres ∧
      ∃ x s', (Inst.exec ρ (.cast .ptrtoint fl .ptr (.int sz.toNat) a) [] fp sl : M Val).run o s =
          .ret [] (x, s') ∧ OkOrNoClaim μ.ι (DTYPE_Base (DTYPE_I sz)) vres x ∧
        MemF6 μ σ s'.mem false (AdAA R K) ∧ LocalsLive4 μ s'.mem ex l ρ ∧ GlobalsLive4 μ m genv s' := by
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc : Opd.check m Γ a (.ptr 0) = .ok () := hops (a, .ptr 0) (by simp [Inst.opdTys])
  obtain ⟨v, w, hv, hev, hrel, -, -⟩ := Equiv.Sim.OpdF5.opd_sim5 o hE hO ha (by rfl) .ptr hc hL hxa hG hgo
  obtain ⟨pp, rfl⟩ := ValRel.ptr_shape hrel
  obtain ⟨vres, hcv, x, s', hrun, hok, hs'⟩ := ptrtoint_exec sz fl ρ a fp sl o s
    (addrAt_of_except hM.addr.1 (hna v hv)) hN hM.inv.rel.mapped hev hrel (hr v hv)
  refine ⟨v, vres, hv, hcv, x, s', hrun, hok, ?_⟩
  rcases hs' with rfl | ⟨q, -, rfl⟩
  · exact ⟨hM, hL, hG⟩
  · rw [St.mem_expose]
    letI := adCarry_AA R K
    exact ⟨MemF6.escape hM q.blk, LocalsLive4.escape hL q.blk, GlobalsLive4.expose hG q⟩

end

/-- **`free` at address `0` at the route's `Ad`** (`FreeZeroAddrF6.addr?_zero_except` at
`hA := hM.addr.1`, `hmap := hM.inv.rel.mapped`). -/
theorem addr?_zero_AA {R : N → Prop} {K : Int} {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool}
    (hM : MemF6 μ σ m wild (AdAA R K))
    {addr : Z} {aid : N} {q : Ptr} (hp : PtrRel μ.ι (addr, some [aid]) (.val q))
    (hna : ¬ (ArgvAid aid ∨ R aid)) (hz : addr.toInt = 0) :
    (PPtr.val q).addr? m = some 0 :=
  Equiv.Whole.FreeZeroAddrF6.addr?_zero_except hM.addr.1 hM.inv.rel.mapped hp hna hz

/-! ## Pointer `icmp p, p` (the same operand on both sides)

`icmp` of an operand with itself is exempt from NoRelocObs's head arm, because its result does not
depend on the address. The lemmas below need no address premise at all
(no `AddrAgreeAt`, no `NotExemptVal`): both sides compare one address with itself. -/

/-- **Reflexivity of `evalBits`**: comparing a value with itself gives the same result at every
value (`samesign` never poisons, since the signs agree). -/
theorem evalBits_self {w : Nat} (p : ICmpPred) (ss : Bool) (x y : BitVec w) :
    p.evalBits ss x x = p.evalBits ss y y := by
  cases p <;> simp [ICmpPred.evalBits, ICmpPred.bits, BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle]

/-- A related pointer has an LLVM2Lean address, whatever it is: a mapped block (`hmap`), the null block
(`NullBlk`) or no provenance. No `AddrAgree` premise (`PtrIntAgree.addr?_of_ptrRel` without the
value). -/
theorem addr?_some_of_ptrRel {ι : PtrMap} {m : Mem} {p : VPtr} (hN : NullBlk m)
    (hmap : ∀ aid b base, ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    {pp : PPtr} (hp : PtrRel ι p pp) : ∃ x, pp.addr? m = some x := by
  obtain ⟨k0, hk0, -, -, -⟩ := hN
  cases hp with
  | alloc a aid b base hι =>
    obtain ⟨k, hk⟩ := hmap aid b base hι
    exact ⟨_, by simp only [PPtr.addr?_val, Mem.addrOf, hk, Option.map_some]; rfl⟩
  | nullBlock a => exact ⟨_, by simp only [PPtr.addr?_val, Mem.addrOf, hk0, Option.map_some]; rfl⟩
  | nullBlockWild a =>
    exact ⟨_, by simp only [PPtr.addr?_val, Mem.addrOf, hk0, Option.map_some]; rfl⟩
  | noprovNil a => exact ⟨_, rfl⟩
  | noprovWild a => exact ⟨_, rfl⟩

section
variable [Who]

/-- **Pointer `icmp p, p` agrees** with no address premise (`PtrIntAgree.icmp_ptr_agree` at
`v₁ = v₂`, `a = b`, without `hA₁`/`hA₂`): Vellvm's `icmp` returns `vres`, and LLVM2Lean either
refuses (`unnamed_addr`) or returns a value related to `vres`, leaving the state. -/
theorem icmp_ptr_self_agree {ι : PtrMap} (c : icmp) (ss : Bool) {v : dvalue} {a : PPtr}
    (o : Orc) (s : St) (hN : NullBlk s.mem)
    (hmap : ∀ aid b base, ι.blockOf aid = some (b, base) → ∃ k, s.mem.meta? b = some k)
    (hlab : ∀ aid b base, ι.blockOf aid = some (b, base) → s.mem.labelAt b = false)
    (h : ValRel ι (DTYPE_Base DTYPE_Pointer) v (.ptr a)) :
    ∃ vres, Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer) v v =
        pure vres ∧
      ∃ x, (icmpVal (icmpPred c) ss .ptr (.ptr a) (.ptr a) : M Val).run o s = .ret [] (x, s) ∧
        OkOrNoClaim ι (DTYPE_Base (DTYPE_I 1)) vres x := by
  have hpl : PlainP a ∧ a.labelOff? s.mem = none := by
    rcases ptrVal_cases h with ⟨p, -, hp⟩ | ⟨-, rfl⟩
    · exact ⟨plainP_of_ptrRel hp, labelOff?_of_ptrRel hN hlab hp⟩
    · exact ⟨trivial, rfl⟩
  obtain ⟨hpa, hla⟩ := hpl
  have hres : ∃ vres, Vellvm.Semantics.Operations.Compare.eval_icmp ss c
      (DTYPE_Base DTYPE_Pointer) v v = pure vres ∧
      ValRel ι (DTYPE_Base (DTYPE_I 1)) vres (.int 1 (match a.addr? s.mem, a.addr? s.mem with
        | some x, some y => (icmpPred c).eval ss (.val x) (.val y)
        | _, _ => .poison)) := by
    rcases ptrVal_cases h with ⟨p1, rfl, hp1⟩ | ⟨rfl, rfl⟩
    · refine ⟨_, eval_icmp_ptr ss c p1 p1, ?_⟩
      obtain ⟨x, hx⟩ := addr?_some_of_ptrRel hN hmap hp1
      rw [hx]
      simp only [ICmpPred.eval_val_val]
      rw [evalBits_self (icmpPred c) ss x (BitVec.ofInt 64 p1.1.toInt)]
      exact toDvb_rel ι 1 _
    · exact ⟨_, eval_icmp_ptr_poisonLR ss c, .poison _ (.int 1) rfl⟩
  obtain ⟨vres, hv, hrel⟩ := hres
  refine ⟨vres, hv, ?_⟩
  have hP := ptrIcmp_run_plain (icmpPred c) ss a a o s hpa hpa hla hla
  have hpu : ∀ (x : PPtr) (s : St), (pure x : M PPtr).run o s = .ret [] (.ok x, s) := fun _ _ => rfl
  have hpv : ∀ (x : Val) (s : St), (pure x : M Val).run o s = .ret [] (.ok x, s) := fun _ _ => rfl
  split at hP
  · refine ⟨.error (.unsupported "icmp on the address of an unnamed_addr constant or function"),
      ?_, trivial⟩
    simp only [icmpVal, Val.asPtr, SemM.run_bind, hpu, hpv, T.ret_bind, hP]
    rfl
  · refine ⟨.ok (.int 1 _), ?_, hrel⟩
    simp only [icmpVal, Val.asPtr, SemM.run_bind, hpu, hpv, T.ret_bind, hP]
    rfl

open Vellvm.Semantics.Handlers.Local (local_env)
open Vellvm.Syntax.LLVMAst (global_id local_id exp)
open Equiv.Sim.OpdF5 (atomVal5)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
open Equiv.Sim.InstrF4Mem (GlobalOpd EvalsTo)
open Equiv.Sim.InstrF6Ptr (ValRel.ptr_shape icmpTr_eq)

/-- **F6a's pointer `icmp e, e` step at any `Ad`** (`InstrF6Ptr.icmpPtr_step` at `e₁ = e₂`, `a = b`,
without `hna₁`/`hna₂` and without any address invariant): the operand may be relocated (or `argv`'s).
Only `hM.inv.rel.mapped` is read. The state is unchanged. -/
theorem icmpPtr_step_self {Ad : PtrMap → Mem → Prop} {μ : MemMap} {σ : VState} {m : Module}
    {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {e : exp dtyp} {a : Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (c : icmp) (ss : Bool) (fp : FpCfg) (sl : I2PSlice)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ)
    (hO : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e a)
    (ha : Equiv.Corr.tatomD5 gl (DTYPE_Base DTYPE_Pointer, e) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a a) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : Equiv.Sim.InstrF3.NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF6 μ σ s.mem false Ad) (hN : NullBlk s.mem)
    (hlab : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → s.mem.labelAt b = false) :
    ∃ v vres, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v ∧
      Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer) v v =
        pure vres ∧
      ∃ x, (Inst.exec ρ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a a) [] fp sl : M Val).run o s =
          .ret [] (x, s) ∧ OkOrNoClaim μ.ι (DTYPE_Base (DTYPE_I 1)) vres x := by
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc : Opd.check m Γ a (.ptr 0) = .ok () := hops (a, .ptr 0) (by simp [Inst.opdTys])
  obtain ⟨v, w, hv, hev, hrel, -, -⟩ := Equiv.Sim.OpdF5.opd_sim5 o hE hO ha (by rfl) .ptr hc hL hxa hG hgo
  obtain ⟨pa, rfl⟩ := ValRel.ptr_shape hrel
  obtain ⟨vres, hcv, x, hrun, hok⟩ :=
    icmp_ptr_self_agree c ss o s hN hM.inv.rel.mapped hlab hrel
  refine ⟨v, vres, hv, hcv, x, ?_, hok⟩
  simp only [LLVM2Lean.IR.Inst.exec, icmpTr_eq]
  rw [hev, hev]
  exact hrun

end

end Equiv.Whole.RelF6.ReadersAA
