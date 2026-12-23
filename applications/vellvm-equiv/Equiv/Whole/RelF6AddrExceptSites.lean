import Equiv.Whole.RelF6AddrExcept
import Equiv.Sim.InstrF6Mem
import Equiv.Whole.PutsStrF6
import Equiv.Whole.FreeZeroAddrF6

/-!
# The address readers with a parameter exemption

The relocation route exempts the relocated allocations `R` from `MemF6.addr`'s `AddrAgreeNoArgv`
(`RelF6AddrExcept`: `AddrAgreeExcept (ArgvAid ∨ R)` and `RelocAgree R K`). The four sites that read
`MemF6.addr` at an operand, a byte or a pointer are copied here generic in the exemption `E`, each
taking `AddrAgreeExcept E` instead of `MemF6.addr` and its "outside `argv`" premise as "outside `E`".
The originals are untouched; at `E := ArgvAid` each copy is its original (`addrAgreeNoArgv_iff`).
The "outside `E`" premises are what NoRelocObs supplies for `E := ArgvAid ∨ R`:

1. `ptrtoint`/pointer `icmp` (`InstrF6Ptr`): `NotExemptVal`, `addrAt_of_except`,
   `ptrtoint_step_except`, `icmpPtr_step_except`. NoRelocObs: no `ptrtoint` or `icmp` of a relocated
   pointer.
2. `load` (`InstrF6Mem.load_core6`): `load_core6_except`, whose `hfrag` asks a fragment's block to be
   outside `E` for a non-`ptr` load. NoRelocObs: no int/float load of a relocated pointer's bytes.
3. `puts` (`PutsStrF6`): `GlobBytesExcept6`, `puts_byte_case6_except`, `puts_string_cases6_except`,
   `puts_global_arg6_except`. NoRelocObs: no `puts` of a relocated pointer's bytes.
4. `free` at address `0` (`FreeZeroAddrF6.addr?_zero`): `addr?_zero_except`, at `aid` outside `E`.
   NoRelocObs: no `free` of a relocated-provenance pointer at a Vellvm address other than the base
   (whose `aid ∈ R` case then never reaches this lemma).

`store_core6`'s argv premise is unused (its docstring), so it needs no copy.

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

open Equiv.Whole.RelF6 (AddrAgreeExcept)

/-! ## 1. `ptrtoint` and pointer `icmp` -/

namespace Equiv.Sim.InstrF6Ptr

open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.DynamicTypes
open Vellvm.Syntax.LLVMAst (icmp Ptrtoint)
open Vellvm.Numeric
open Equiv.Bridge Equiv.Ops Equiv.Ops.PtrIntAgree
open LLVM2Lean.IR FVM
open Equiv.Sim.InstrF4Mem (EvalsTo)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

section
variable [Who]
section Combined
open Vellvm.Semantics.Handlers.Local (local_env)
open Vellvm.Syntax.LLVMAst (global_id local_id exp)
open Equiv.Sim.OpdF5 (atomVal5)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 LivePtr4)
open Equiv.Sim.MemEscapeF6
open Equiv.Sim.InstrF4Mem (GlobalOpd)
open Equiv.Whole.RelF6 (MemF6)

/- `NotExemptVal` and `addrAt_of_except` are `InstrF6Ptr`'s own. -/

/-- **F6a's `ptrtoint` step, exemption `E`** (`InstrF6Ptr.ptrtoint_step` with `hA : AddrAgreeExcept E`
in place of `MemF6.addr`, and `hna` outside `E`; `MemF6`'s other fields are still read). From F5's operand relation and
F6's memory invariant: Vellvm's atom value `v` and result `vres` (`VRun_instr_ptrtoint`'s premises),
LLVM2Lean's run to `x` related to `vres` or carrying no claim, at `s` or `s.expose q`, and the
memory, locals and globals invariants at that state. -/
theorem ptrtoint_step_except {E : N → Prop} {μ : MemMap} {σ : VState} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {e : exp dtyp} {a : Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (sz : positive) (fl : CastFlags) (fp : FpCfg) (sl : I2PSlice)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ)
    (hO : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e a)
    (ha : Equiv.Corr.tatomD5 gl (DTYPE_Base DTYPE_Pointer, e) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.cast .ptrtoint fl .ptr (.int sz.toNat) a) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ) (hxa : Equiv.Sim.InstrF3.NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF6 μ σ s.mem) (hA : AddrAgreeExcept E μ.ι s.mem) (hN : NullBlk s.mem)
    (hna : ∀ v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v → NotExemptVal E v)
    (hr : ∀ v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v →
      sz.toNat ≤ 64 ∨ ∀ p, v = DVALUE_Base (DVALUE_Pointer p) → InRange64 p) :
    ∃ v vres, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v ∧
      convert_impure Ptrtoint (DTYPE_Base DTYPE_Pointer) v (DTYPE_Base (DTYPE_I sz)) = pure vres ∧
      ∃ x s', (Inst.exec ρ (.cast .ptrtoint fl .ptr (.int sz.toNat) a) [] fp sl : M Val).run o s =
          .ret [] (x, s') ∧ OkOrNoClaim μ.ι (DTYPE_Base (DTYPE_I sz)) vres x ∧
        MemF6 μ σ s'.mem ∧ LocalsLive4 μ s'.mem ex l ρ ∧ GlobalsLive4 μ m genv s' := by
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc : Opd.check m Γ a (.ptr 0) = .ok () := hops (a, .ptr 0) (by simp [Inst.opdTys])
  obtain ⟨v, w, hv, hev, hrel, -, -⟩ := Equiv.Sim.OpdF5.opd_sim5 o hE hO ha (by rfl) .ptr hc hL hxa hG hgo
  obtain ⟨pp, rfl⟩ := ValRel.ptr_shape hrel
  obtain ⟨vres, hcv, x, s', hrun, hok, hs'⟩ := ptrtoint_exec sz fl ρ a fp sl o s
    (addrAt_of_except hA (hna v hv)) hN hM.inv.rel.mapped hev hrel (hr v hv)
  exact ⟨v, vres, hv, hcv, x, s', hrun, hok, InstrF6Ptr.keep_expose hM hL hG hs'⟩

/-- **F6a's pointer `icmp` step, exemption `E`** (`InstrF6Ptr.icmpPtr_step` with `hA`, and `hna₁`,
`hna₂` outside `E`). The state is
unchanged, so the invariants stay. -/
theorem icmpPtr_step_except {E : N → Prop} {μ : MemMap} {σ : VState} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {e₁ e₂ : exp dtyp} {a b : Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (c : icmp) (ss : Bool) (fp : FpCfg) (sl : I2PSlice)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ)
    (hO₁ : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e₁ a)
    (hO₂ : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e₂ b)
    (ha₁ : Equiv.Corr.tatomD5 gl (DTYPE_Base DTYPE_Pointer, e₁) = true)
    (ha₂ : Equiv.Corr.tatomD5 gl (DTYPE_Base DTYPE_Pointer, e₂) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa₁ : Equiv.Sim.InstrF3.NotArgv ex e₁) (hxa₂ : Equiv.Sim.InstrF3.NotArgv ex e₂)
    (hG : GlobalsLive4 μ m genv s) (hgo₁ : GlobalOpd m e₁) (hgo₂ : GlobalOpd m e₂)
    {Ad : PtrMap → Mem → Prop} (hM : MemF6 μ σ s.mem false Ad) (hA : AddrAgreeExcept E μ.ι s.mem)
    (hN : NullBlk s.mem)
    (hna₁ : ∀ v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₁ = some v → NotExemptVal E v)
    (hna₂ : ∀ v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₂ = some v → NotExemptVal E v)
    (hlab : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → s.mem.labelAt b = false) :
    ∃ v₁ v₂ vres, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₁ = some v₁ ∧
      atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₂ = some v₂ ∧
      Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer) v₁ v₂ =
        pure vres ∧
      ∃ x, (Inst.exec ρ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) [] fp sl : M Val).run o s =
          .ret [] (x, s) ∧ OkOrNoClaim μ.ι (DTYPE_Base (DTYPE_I 1)) vres x := by
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc₁ : Opd.check m Γ a (.ptr 0) = .ok () := hops (a, .ptr 0) (by simp [Inst.opdTys])
  have hc₂ : Opd.check m Γ b (.ptr 0) = .ok () := hops (b, .ptr 0) (by simp [Inst.opdTys])
  obtain ⟨v₁, w₁, hv₁, hev₁, hrel₁, -, -⟩ :=
    Equiv.Sim.OpdF5.opd_sim5 o hE hO₁ ha₁ (by rfl) .ptr hc₁ hL hxa₁ hG hgo₁
  obtain ⟨v₂, w₂, hv₂, hev₂, hrel₂, -, -⟩ :=
    Equiv.Sim.OpdF5.opd_sim5 o hE hO₂ ha₂ (by rfl) .ptr hc₂ hL hxa₂ hG hgo₂
  obtain ⟨pa, rfl⟩ := ValRel.ptr_shape hrel₁
  obtain ⟨pb, rfl⟩ := ValRel.ptr_shape hrel₂
  obtain ⟨vres, hcv, x, hrun, hok⟩ := icmpPtr_exec c ss ρ a b fp sl o s
    (addrAt_of_except hA (hna₁ v₁ hv₁)) (addrAt_of_except hA (hna₂ v₂ hv₂)) hN
    hM.inv.rel.mapped hlab hev₁ hev₂ hrel₁ hrel₂
  exact ⟨v₁, v₂, vres, hv₁, hv₂, hcv, x, hrun, hok⟩

end Combined
end
end Equiv.Sim.InstrF6Ptr

/-! ## 2. `load` -/

namespace Equiv.Sim.InstrF6Mem
open Vellvm.Semantics.Handlers.Memory
open Equiv.Bridge (MemMap VState TyRel ValRel)
open Equiv.Whole.RelF6 (MemF6)

section Block
variable [LLVM2Lean.IR.Who]

omit [LLVM2Lean.IR.Who] in
/-- **The core of F6's `load`, exemption `E`** (`InstrF6Mem.load_core6` with `hAE : AddrAgreeExcept E`
in place of `MemF6.addr`, and `hfrag`'s fragment blocks outside `E`; the proof is `load_core6`'s). -/
theorem load_core6_except {E : N → Prop} {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem} {dt : dtyp} {t : LLVM2Lean.IR.Ty}
    {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} {k : LLVM2Lean.IR.BlockMeta} {al : Nat}
    {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} (hM : MemF6 μ σ m wild Ad)
    (hAE : AddrAgreeExcept E μ.ι m) (ht : TyRel dt t) (hd : memTyD6 dt = true) (hs : t.sized = true)
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k)
    (hpad : ∀ o, μ.pad b o = false)
    (hx : ¬ Equiv.Sim.InstrF3.BlockExcused μ aid k (addr.toInt - base.toInt)
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat al false)
    (hone : PtrLeavesOne σ dt addr)
    (hN : LLVM2Lean.IR.NullBlk m)
    (hlab : ∀ aid' b' base', μ.ι.blockOf aid' = some (b', base') → m.labelAt b' = false)
    (hfrag : dt ≠ .DTYPE_Base .DTYPE_Pointer → ∀ i < t.storeSize, ∀ q j as,
      m.byteAt b ((Equiv.Ops.blockPtr b addr base).off.toNat + i) = .frag q j as →
      m.unnamedAt q.blk = false ∧
      ∀ aid' base', μ.ι.blockOf aid' = some (q.blk, base') → ¬ E aid') :
    Equiv.Ops.MemResultRel.Strict (fun (s', v) (w, m') => s' = σ ∧ m' = m ∧ ValRel μ.ι dt v w)
      (Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) σ)
      ((LLVM2Lean.IR.Mem.loadU m t (.val (Equiv.Ops.blockPtr b addr base)) al).map (·, m)) ∨
    (∀ dtb, dt = .DTYPE_Base dtb → dtb = .DTYPE_Pointer) ∧
    LLVM2Lean.IR.Fixed.loadRefusal m.fixedOf t
      (m.readBytes b (Equiv.Ops.blockPtr b addr base).off.toNat t.storeSize) ≠ none ∧
    Equiv.Ops.MemResultRel (fun (s', v) (w, m') => s' = σ ∧ m' = m ∧ ValRel μ.ι dt v w)
      (Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) σ)
      ((LLVM2Lean.IR.Mem.loadU m t (.val (Equiv.Ops.blockPtr b addr base)) al).map (·, m)) := by
  classical
  have ht0 := ht
  obtain ⟨-, hlay, -, -, hst⟩ := good6_of ht hd
  rw [hlay.1] at hx
  obtain ⟨hoff, hpos, hacc⟩ := Equiv.Sim.InstrF3.accessOk_of_not_blockExcused hk hx
  have hnopad : ∀ i < t.storeSize, μ.pad b ((Equiv.Ops.blockPtr b addr base).off.toNat + i) = false :=
    fun _ _ => hpad _
  -- The allocations outside `E`: there `hAE` is `AddrAgree`.
  let ι' : Equiv.Bridge.PtrMap :=
    ⟨fun a => if E a then none else μ.ι.blockOf a⟩
  have hA : Equiv.Bridge.AddrAgree ι' m := by
    intro a b' base' k' hb hk'
    simp only [ι'] at hb
    split at hb
    · cases hb
    · exact hAE a b' base' k' (by assumption) hb hk'
  -- An integer or floating-point leaf: `load_scalar_frag`, or LLVM2Lean refuses. The fragments'
  -- blocks are outside `E` (`hfrag`), so in `ι'`.
  have hsub : dt ≠ .DTYPE_Base .DTYPE_Pointer → ∀ i < t.storeSize, ∀ q j as,
      m.byteAt b ((Equiv.Ops.blockPtr b addr base).off.toNat + i) = .frag q j as →
      ∀ a' base', μ.ι.blockOf a' = some (q.blk, base') → ι'.blockOf a' = some (q.blk, base') := by
    intro hnp i hi q j as he a' base' hb
    have hna := (hfrag hnp i hi q j as he).2 a' base' hb
    simp only [ι', hna, ↓reduceIte, hb]
  have hun : dt ≠ .DTYPE_Base .DTYPE_Pointer → ∀ i < t.storeSize, ∀ q j as,
      m.byteAt b ((Equiv.Ops.blockPtr b addr base).off.toNat + i) = .frag q j as →
      m.unnamedAt q.blk = false :=
    fun hnp i hi q j as he => (hfrag hnp i hi q j as he).1
  have hnull : ∀ k', m.meta? 0 = some k' → k'.addr = 0 := by
    obtain ⟨k0, hk0, ha0, -⟩ := hN
    intro k' hk'
    rw [hk0] at hk'; cases hk'; exact ha0
  -- An aggregate: `InstrF6LoadAgg.load_decR` on `ι'` (`decR6`; `ptrs_of_one` from `hone`), or
  -- LLVM2Lean refuses.
  have hty : Equiv.Bridge.toTy? dt = some t := (good6_of ht0 hd).1
  have hle : Equiv.Bridge.PtrLe ι' μ.ι := by
    intro a e h
    simp only [ι'] at h
    split at h
    · cases h
    · exact h
  have agg : (∀ bs, m.loadBytes t bs =
        LLVM2Lean.IR.resolveMask m.resolveByte (LLVM2Lean.IR.Ty.intMask t) bs) →
      dt ≠ .DTYPE_Base .DTYPE_Pointer →
      Equiv.Ops.MemResultRel.Strict (fun (s', v) (w, m') => s' = σ ∧ m' = m ∧ ValRel μ.ι dt v w)
        (Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) σ)
        ((LLVM2Lean.IR.Mem.loadU m t (.val (Equiv.Ops.blockPtr b addr base)) al).map (·, m)) ∨
      LLVM2Lean.IR.Fixed.loadRefusal m.fixedOf t
        (m.readBytes b (Equiv.Ops.blockPtr b addr base).off.toNat t.storeSize) ≠ none ∧
      Equiv.Ops.MemResultRel (fun (s', v) (w, m') => s' = σ ∧ m' = m ∧ ValRel μ.ι dt v w)
        (Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) σ)
        ((LLVM2Lean.IR.Mem.loadU m t (.val (Equiv.Ops.blockPtr b addr base)) al).map (·, m)) := by
    intro hlb hnp
    by_cases href : LLVM2Lean.IR.Fixed.loadRefusal m.fixedOf t
        (m.readBytes b (Equiv.Ops.blockPtr b addr base).off.toNat t.storeSize) = none
    · exact .inl (Equiv.Sim.InstrF6LoadAgg.load_decR μ σ m hM.inv.rel hle dt t
        (decR6 hA hnull dt t hty hd) hlb hst hlay.1 hpos
        (Equiv.Sim.InstrF6LoadAgg.toTy_ne_ptr hty hnp) addr aid b base hι hoff al hacc hnopad
        (hsub hnp) (ptrs_of_one hty hd hone) href)
    · exact .inr ⟨href, Equiv.Sim.InstrF6Load.load_refused μ σ m hM.inv.rel _ _ t hst hlay.1 hpos
        addr aid b base hι hoff al hacc hnopad href⟩
  cases ht with
  | ptr =>
    by_cases hall : ∀ j : Nat, j < 8 → ∃ y, read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (addr.toInt + j)) = some y
    · obtain ⟨pp, hrun⟩ := ptrRun_of_one hone hall
      exact (Equiv.Ops.load_agree_ptr_core μ σ m hM.inv.rel hnull hlay.1 addr aid b base hι hoff al hacc
        hnopad pp hrun).imp_right fun h => ⟨fun _ e => by cases e; rfl, h⟩
    · obtain ⟨j, hj, hn⟩ : ∃ j : Nat, j < 8 ∧
          read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (addr.toInt + j)) = none := by
        apply Classical.byContradiction; intro hc; apply hall; intro j hj
        apply Option.ne_none_iff_exists'.mp; intro hn; exact hc ⟨j, hj, hn⟩
      exact .inl (Equiv.Sim.InstrF6Load.load_unread μ σ m hM.inv.rel _ _ _ hst hlay.1 hpos addr aid b base hι
        hoff al hacc hnopad ⟨j, by simpa using hj, hn⟩)
  | int sz =>
    have hw := Equiv.Ops.LayoutMemTy.bw_cases (by simpa [memTyD6] using hd)
    exact .inl (Equiv.Sim.InstrF6Load.load_scalar_frag_strict μ σ m hM.inv.rel hA hN hlab _ _ ht0
      (.inl ⟨sz, rfl, by omega⟩) hst hlay.1 hpos addr aid b base hι hk hoff al hacc hpad
      (hsub (by intro e; cases e)) (hun (by intro e; cases e)))
  | fp v f hf =>
    cases v with
    | FP_float =>
      exact .inl (Equiv.Sim.InstrF6Load.load_scalar_frag_strict μ σ m hM.inv.rel hA hN hlab _ _ ht0
        (.inr (.inl rfl)) hst hlay.1 hpos addr aid b base hι hk hoff al hacc hpad
        (hsub (by intro e; cases e)) (hun (by intro e; cases e)))
    | FP_double =>
      exact .inl (Equiv.Sim.InstrF6Load.load_scalar_frag_strict μ σ m hM.inv.rel hA hN hlab _ _ ht0
        (.inr (.inr rfl)) hst hlay.1 hpos addr aid b base hι hk hoff al hacc hpad
        (hsub (by intro e; cases e)) (hun (by intro e; cases e)))
    | _ => simp [memTyD6] at hd
  | byte _ | void => simp [memTyD6] at hd
  | struct pk dts ts hts =>
    exact (agg (fun _ => rfl) (by intro e; cases e)).imp_right fun h => ⟨fun _ e => (by cases e), h⟩
  | arr n e te hte =>
    exact (agg (fun _ => rfl) (by intro e; cases e)).imp_right fun h => ⟨fun _ e => (by cases e), h⟩
  | vec n e te hte =>
    exact (agg (fun _ => rfl) (by intro e; cases e)).imp_right fun h => ⟨fun _ e => (by cases e), h⟩
end Block
end Equiv.Sim.InstrF6Mem

/-! ## 3. `puts` -/

namespace Equiv.Whole.PutsStrF6
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Ops Equiv.Bridge LLVM2Lean.IR

/-- **One byte of `puts`' string, exemption `E`** (`PutsStrF6.puts_byte_case6` with
`hA : AddrAgreeExcept E` and the byte's ids outside `E`; the proof is `puts_byte_case6`'s). -/
theorem puts_byte_case6_except {E : N → Prop} (μ : MemMap) (s : VState) (m : Mem) (h : MemRel μ s m)
    (hA : AddrAgreeExcept E μ.ι m) (hN : NullBlk m)
    (hlab : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → m.labelAt b = false)
    (addr : Z) (aid : N) (b : BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hacc : AccessOk m (blockPtr b addr base) 1 1 (μ.size aid) false)
    (hnopad : μ.pad b (blockPtr b addr base).off.toNat = false)
    (hva : ∀ mb aid', read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) addr =
      some (mb, aid') → ∀ k ∈ Equiv.Whole.GlueF4.mbAids mb, ¬ E k)
    (k : BlockMeta) (hck : m.check (blockPtr b addr base) 1 1 .read = .ok k) :
    (∃ w : BitVec 8, m.loadU (.int 8) (.val (blockPtr b addr base)) 1 = .ok (.int 8 (.val w)) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s =
        Ret (s, DVALUE_Base (DVALUE_I 8 (Int.ofBV 8 w)))) ∨
    (∃ d, Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s = Ret (s, d) ∧
      Equiv.Whole.GlueF4.isI8 d = false) ∨
    (Fixed.loadRefusal m.fixedOf (.int 8) (m.readBytes b (blockPtr b addr base).off.toNat 1) ≠ none ∧
      ∃ (pp : Vellvm.Semantics.Interfaces.Pointer.ptr) (idx : N) (aid' : Option N) (c : Z) (aidU : N)
        (bU : BlockId) (baseU : Z),
        read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) addr =
          some (BYTE_Pointer pp idx, aid') ∧
        Equiv.Whole.RunHypF3.ptrOf (DVALUE_Base (DVALUE_Pointer pp)) = some (c, aidU) ∧
        μ.ι.blockOf aidU = some (bU, baseU) ∧ m.unnamedAt bU = true) := by
  have h1 : (Ty.int 8).storeSize = 1 := rfl
  have hnopad1 : ∀ i < 1, μ.pad b ((blockPtr b addr base).off.toNat + i) = false :=
    fun i hi => by have : i = 0 := by omega
                   subst this; simpa using hnopad
  -- Vellvm's byte at `addr` and its relation to LLVM2Lean's byte.
  have hbo := bytesOf_of_check' hck hacc.notDead
  have hrb : m.readBytes b (blockPtr b addr base).off.toNat 1 =
      [m.byteAt b (blockPtr b addr base).off.toNat] := by
    simp [Mem.readBytes]
  have hZ : Z.ofInt (addr.toInt + ((0 : Nat) : Int)) = addr := by
    simp [Equiv.Bridge.Num.Z_ofInt_toInt]
  have hvb : ∃ vb, read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) addr =
      some (vb, some aid) ∧ ByteRel μ.ι vb (m.byteAt b (blockPtr b addr base).off.toNat) := by
    have hr := read_core μ s m h addr aid b base hι (by omega) hoff.2 1 1 (by omega) hacc hnopad1
    rw [hck] at hr
    revert hr
    generalize runMemE (read_bytes (addr, some [aid]) (N.ofNat 1)) s = r
    intro hr
    cases hr with
    | val a _ hh =>
      obtain ⟨s', vbs⟩ := a
      obtain ⟨-, -, hlv, hll, hrel, hrd⟩ := hh
      have hl : (m.bytesOf k (blockPtr b addr base) 1).length = 1 := hll
      refine ⟨vbs[0]'(by omega), ?_, ?_⟩
      · have := hrd 0 (by omega); rw [hZ] at this; exact this
      · have := hrel 0 (by omega) (by omega)
        have e : (m.bytesOf k (blockPtr b addr base) 1)[0]'(by omega) =
            m.byteAt b (blockPtr b addr base).off.toNat := by
          simp only [hbo, hrb]; rfl
        rw [e] at this; exact this
  obtain ⟨vb, hrd, hbr⟩ := hvb
  have hnull : ∀ k', m.meta? 0 = some k' → k'.addr = 0 := by
    obtain ⟨k0, hk0, ha0, -⟩ := hN
    intro k' hk'; rw [hk0] at hk'; cases hk'; exact ha0
  by_cases href : Fixed.loadRefusal m.fixedOf (.int 8)
      (m.readBytes b (blockPtr b addr base).off.toNat 1) = none
  · -- No refusal: `load_scalar_frag` on the allocations outside `argv`.
    classical
    let ι' : PtrMap := ⟨fun a => if E a then none else μ.ι.blockOf a⟩
    have hA' : AddrAgree ι' m := by
      intro a b' base' k' hb hk'
      simp only [ι'] at hb
      split at hb
      · cases hb
      · exact hA a b' base' k' (by assumption) hb hk'
    have hsub : ∀ i < (Ty.int 8).storeSize, ∀ q j as,
        m.byteAt b ((blockPtr b addr base).off.toNat + i) = .frag q j as →
        ∀ aid' base', μ.ι.blockOf aid' = some (q.blk, base') →
          ι'.blockOf aid' = some (q.blk, base') := by
      intro i hi q j as he a' base' hb
      rw [h1] at hi
      have : i = 0 := by omega
      subst this
      obtain ⟨p, i, rfl, hp, -⟩ := byteRel_frag hbr (by simpa using he)
      have hna : ¬ E a' := by
        cases hp with
        | alloc a0 aid0 b0 base0 hb0 =>
          have e := h.inj.2 _ _ _ _ _ hb hb0
          subst e
          exact hva _ _ hrd a' (by simp [Equiv.Whole.GlueF4.mbAids, VPtr.aid?])
        | nullBlock a0 => exact absurd rfl (h.inj.1 _ _ _ hb)
        | nullBlockWild a0 => exact absurd rfl (h.inj.1 _ _ _ hb)
      simp [ι', hna, hb]
    have H := Equiv.Sim.InstrF6Load.load_scalar_frag μ s m h hA' hnull (.DTYPE_I 8) (.int 8)
      (TyRel.int 8) (Or.inl ⟨8, rfl, by decide⟩) rfl (storeSizeAgree_int 8) (by rw [h1]; decide)
      addr aid b base hι hoff 1 (by rw [h1]; exact hacc) (by rw [h1]; exact hnopad1) hsub
      (by rw [h1]; exact href)
    rw [memM_interp_eq_runMemE]
    have hok : ∃ v, m.loadU (.int 8) (.val (blockPtr b addr base)) 1 = .ok v := by
      rw [loadU_val _ _ _ _ rfl, h1, hck]
      simp only [Except.bind]
      rw [hbo, href]
      exact ⟨_, rfl⟩
    obtain ⟨v, hv⟩ := hok
    rw [hv] at H
    revert H
    generalize runMemE (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s = r
    intro H
    cases H with
    | val a _ hv' =>
      obtain ⟨σ, d⟩ := a
      obtain ⟨rfl, -, hvr⟩ := hv'
      cases hvr with
      | int _ x =>
        refine .inl ⟨Int.toBV 8 x, hv, ?_⟩
        rw [Int.ofBV_toBV]; rfl
      | poison _ t ht =>
        exact .inr (.inl ⟨_, rfl, rfl⟩)
  · -- Refused: the byte is a fragment LLVM2Lean resolves to poison, so its block is `unnamed`.
    refine .inr (.inr ⟨href, ?_⟩)
    rw [hrb] at href
    rcases refusal_one m _ href with he | ⟨q, j, as, he, hpo⟩
    · exact absurd he (byteRel_ne_unspec hbr)
    obtain ⟨p, i, rfl, hp, rfl⟩ := byteRel_frag hbr he
    rw [he, Mem.resolveByte_frag] at hpo
    have hof : ∀ a : BitVec 8, Byte.ofBits a ≠ Byte.poison := by
      intro a e; cases e
    cases hp with
    | alloc a0 aid0 b0 base0 hb0 =>
      obtain ⟨k0, hk0⟩ := h.mapped _ _ _ hb0
      have hl0 := hlab _ _ _ hb0
      refine ⟨_, i, some aid, a0, aid0, b0, base0, hrd, rfl, hb0, ?_⟩
      revert hpo
      simp only [hl0, Mem.addrOf, hk0, Ptr.inrFree]
      cases m.unnamedAt b0
      · simp; exact hof _
      · intro; rfl
    | nullBlock a0 =>
      exfalso
      obtain ⟨k0, hk0, -, hu, hl⟩ := hN
      revert hpo
      simp [Mem.unnamedAt, Mem.labelAt, Mem.addrOf, hk0, hu, hl, Ptr.inrFree]
      exact hof _
    | nullBlockWild a0 =>
      exfalso
      obtain ⟨k0, hk0, -, hu, hl⟩ := hN
      revert hpo
      simp [Mem.unnamedAt, Mem.labelAt, Mem.addrOf, hk0, hu, hl, Ptr.inrFree]
      exact hof _

/-! ## The string -/

/-- **`puts`' string, case by case, exemption `E`** (`PutsStrF6.puts_string_cases6` over
`puts_byte_case6_except`). -/
theorem puts_string_cases6_except {E : N → Prop} (F : Equiv.Whole.RunHypF3.FTab) (μ : MemMap) (s : FusedS) (m : Mem)
    (h : MemRel μ s.1 m) (hA : AddrAgreeExcept E μ.ι m) (hN : NullBlk m)
    (hlab : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → m.labelAt b = false)
    (addr : Z) (aid : N) (bk : BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (bk, base))
    (kk : BlockMeta) (n : Nat)
    (hbyte : ∀ i < n,
      (0 ≤ addr.toInt + i - base.toInt ∧ addr.toInt + i - base.toInt < 2 ^ 64) ∧
      AccessOk m ((blockPtr bk addr base).add i) 1 1 (μ.size aid) false ∧
      μ.pad bk ((blockPtr bk addr base).add i).off.toNat = false ∧
      m.check ((blockPtr bk addr base).add i) 1 1 .read = .ok kk)
    (hva : ∀ i < n, ∀ mb aid', read_byte_raw_mem (Memory_stack_memory (state_memory_stack s.1))
      (Z.ofInt (addr.toInt + i)) = some (mb, aid') → ∀ k ∈ Equiv.Whole.GlueF4.mbAids mb, ¬ E k) :
    (∃ xs : List (BitVec 8), xs.length < n ∧ (∀ y ∈ xs, y ≠ 0#8) ∧
      Equiv.Whole.LibIOF4.Puts.Loads s.1 addr (some [aid]) 0
        (xs.map (fun y : BitVec 8 => Equiv.Bridge.Int.ofBV 8 y) ++
          [Vellvm.Numeric.Integers.zero 8]) ∧
      ∀ i ≤ xs.length, m.loadU (.int 8) (.val ((blockPtr bk addr base).add i)) 1 =
          .ok (.int 8 (.val ((xs ++ [0#8]).getD i 0#8)))) ∨
    (∃ k < n, (∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
        Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat j))
          s (DVALUE_Base (DVALUE_I 8 b)) s ∧
        Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false) ∧
      ∃ d, Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat k))
          s d s ∧ Equiv.Whole.GlueF4.isI8 d = false) ∨
    (∃ k < n, (∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
        Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat j))
          s (DVALUE_Base (DVALUE_I 8 b)) s ∧
        Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false) ∧
      ∃ (pp : Vellvm.Semantics.Interfaces.Pointer.ptr) (idx : N) (aid' : Option N) (c : Z) (aidU : N)
        (bU : BlockId) (baseU : Z),
        read_byte_raw_mem (Memory_stack_memory (state_memory_stack s.1)) (Z.ofInt (addr.toInt + k)) =
          some (BYTE_Pointer pp idx, aid') ∧
        Equiv.Whole.RunHypF3.ptrOf (DVALUE_Base (DVALUE_Pointer pp)) = some (c, aidU) ∧
        μ.ι.blockOf aidU = some (bU, baseU) ∧ m.unnamedAt bU = true) ∨
    (∃ xs : List (BitVec 8), xs.length = n ∧ (∀ y ∈ xs, y ≠ 0#8) ∧
      Equiv.Whole.LibIOF4.Puts.Loads s.1 addr (some [aid]) 0
        (xs.map (fun y : BitVec 8 => Equiv.Bridge.Int.ofBV 8 y)) ∧
      ∀ i < n, m.loadU (.int 8) (.val ((blockPtr bk addr base).add i)) 1 =
        .ok (.int 8 (.val (xs.getD i 0#8)))) := by
  -- the Vellvm load of byte `i`
  let VL : Nat → dvalue → Prop := fun i d =>
    Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8))
        (vptr (Z.ofInt (addr.toInt + (i : Int)), some [aid])))) s.1 = Ret (s.1, d)
  let P : Nat → BitVec 8 → Prop := fun i y =>
    m.loadU (.int 8) (.val ((blockPtr bk addr base).add i)) 1 = .ok (.int 8 (.val y)) ∧
      VL i (DVALUE_Base (DVALUE_I 8 (Int.ofBV 8 y)))
  let BadV : Nat → Prop := fun i => ∃ d, VL i d ∧ Equiv.Whole.GlueF4.isI8 d = false
  let BadU : Nat → Prop := fun i =>
      ∃ (pp : Vellvm.Semantics.Interfaces.Pointer.ptr) (idx : N) (aid' : Option N) (c : Z) (aidU : N)
        (bU : BlockId) (baseU : Z),
        read_byte_raw_mem (Memory_stack_memory (state_memory_stack s.1)) (Z.ofInt (addr.toInt + i)) =
          some (BYTE_Pointer pp idx, aid') ∧
        Equiv.Whole.RunHypF3.ptrOf (DVALUE_Base (DVALUE_Pointer pp)) = some (c, aidU) ∧
        μ.ι.blockOf aidU = some (bU, baseU) ∧ m.unnamedAt bU = true
  have hcase : ∀ i < n, (∃ y, P i y) ∨ (BadV i ∨ BadU i) := by
    intro i hi
    obtain ⟨hoff, hacc, hpad, hck⟩ := hbyte i hi
    have hoff' : 0 ≤ (Z.ofInt (addr.toInt + i)).toInt - base.toInt ∧
        (Z.ofInt (addr.toInt + i)).toInt - base.toInt < 2 ^ 64 := by
      rw [Z.toInt_ofInt]; exact hoff
    rw [← Equiv.Whole.LibIOF4.Puts.blockPtr_add] at hacc hpad hck
    rcases puts_byte_case6_except μ s.1 m h hA hN hlab _ aid bk base hι hoff' hacc hpad (hva i hi) kk hck with
      ⟨w, hl, hv⟩ | ⟨d, hv, hd⟩ | ⟨-, hu⟩
    · refine .inl ⟨w, ?_, hv⟩
      rw [← Equiv.Whole.LibIOF4.Puts.blockPtr_add]; exact hl
    · exact .inr (.inl ⟨d, hv, hd⟩)
    · exact .inr (.inr hu)
  have hpre : ∀ k, (∀ j < k, ∃ y, y ≠ 0#8 ∧ P j y) → ∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
      Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat j))
        s (DVALUE_Base (DVALUE_I 8 b)) s ∧
      Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false := by
    intro k hj j hjk
    obtain ⟨y, hy0, -, hv⟩ := hj j hjk
    exact ⟨_, Equiv.Whole.PutsStrF4.strByteLoad_runsTo F addr _ j s _ hv, Equiv.Whole.LibIOF4.Puts.ne_zero_eq y hy0⟩
  have e0 : ∀ i : Nat, addr.toInt + ((0 : Z).toInt + (i : Int)) = addr.toInt + (i : Int) := by
    intro i; rw [show (0 : Z).toInt = 0 from rfl, Int.zero_add]
  rcases Equiv.Whole.PutsStrF4.puts_scan P (fun i => BadV i ∨ BadU i) n hcase with ⟨xs, hl, hnz, hP⟩ |
      ⟨k, hk, hj, hB⟩ | ⟨xs, hl, hnz, hP⟩
  · refine .inl ⟨xs, hl, hnz, ?_, fun i hi => (hP i hi).1⟩
    refine Equiv.Whole.LibIOF4.Puts.loads_of s.1 addr _ _ 0 fun i hi => ?_
    simp only [List.length_append, List.length_map, List.length_singleton] at hi
    rw [e0]
    have := (hP i (by omega)).2
    have hz : Equiv.Bridge.Int.ofBV 8 (0#8 : BitVec 8) = Vellvm.Numeric.Integers.zero 8 := by
      have := Int.ofBV_toBV 8 (Vellvm.Numeric.Integers.zero 8)
      rw [Equiv.Bridge.Int.toBV_zero] at this
      exact this
    rcases Nat.lt_or_ge i xs.length with hlt | hge
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
        Option.getD_some] at this
      rw [List.getElem_append_left (by simpa using hlt), List.getElem_map]; exact this
    · have hi' : i = xs.length := by omega
      subst hi'
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at this
      simp only [List.getElem?_cons_zero, Option.getD_some, hz] at this
      rw [List.getElem_append_right (by simp)]
      simpa using this
  · rcases hB with ⟨d, hv, hd⟩ | hu
    · exact .inr (.inl ⟨k, hk, hpre k hj, d, Equiv.Whole.PutsStrF4.strByteLoad_runsTo F addr _ k s d hv, hd⟩)
    · exact .inr (.inr (.inl ⟨k, hk, hpre k hj, hu⟩))
  · refine .inr (.inr (.inr ⟨xs, hl, hnz, ?_, fun i hi => (hP i hi).1⟩))
    refine Equiv.Whole.LibIOF4.Puts.loads_of s.1 addr _ _ 0 fun i hi => ?_
    simp only [List.length_map] at hi
    rw [e0]
    have := (hP i (by omega)).2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
    rw [List.getElem_map]; exact this

/-- **`puts(@g)`'s argument, exemption `E`** (`PutsStrF6.puts_global_arg6` with `hNA` and the
conclusion's byte clause outside `E`). -/
theorem puts_global_arg6_except {E : N → Prop} {q : Vellvm.Syntax.CFG.mcfg dtyp}
    {μ : MemMap} {genv : rmap dvalue} {s0 s : St} {st : FusedS} {l : Vellvm.Semantics.Handlers.local_env}
    {ρ : Env}
    (hsz : ∀ g ∈ q.m_globals,
      0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp g.g_typ).toNat)
    (hG : Equiv.Whole.GlueF4.GlobalsInv μ q genv s0)
    (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv s0.mem)
    (hFK : Equiv.Whole.GlueF3.FixedKept s0.mem s.mem)
    (hinv : Equiv.Ops.MemInv μ st.1 s.mem) (hBS : Equiv.Sim.BlockSane4.BlockSane4 μ s.mem)
    (hA : s.accessFree = true) (hgv : globals st = genv)
    (hNA : GlobBytesExcept6 E st)
    {g : raw_id} (hgn : g ∈ Equiv.Corr.globNamesD q) {dt : dtyp} {dv0 : dvalue} {w0 : Val}
    (hat : Equiv.Sim.OpdF5.atomVal5 l genv (some dt) (EXP_Ident (ID_Global g)) = some dv0)
    (hsrc : Equiv.Sim.CallF5.ArgSrc5 μ s.mem l ρ dt (EXP_Ident (ID_Global g)) dv0 w0) :
    ∃ (addr : Z) (aid : N) (bk : BlockId) (base : Z) (aa : BitVec 64) (kk : BlockMeta) (n : Nat),
        dv0 = DVALUE_Base (DVALUE_Pointer (addr, some [aid])) ∧
        w0 = .ptr (.val (blockPtr bk addr base)) ∧ μ.ι.blockOf aid = some (bk, base) ∧
        0 < n ∧ addr.toInt - base.toInt + n = (μ.size aid : Int) ∧
        (blockPtr bk addr base).off.toNat + n = kk.size ∧
        (∀ i < n,
          (0 ≤ addr.toInt + i - base.toInt ∧ addr.toInt + i - base.toInt < 2 ^ 64) ∧
          AccessOk s.mem ((blockPtr bk addr base).add i) 1 1 (μ.size aid) false ∧
          μ.pad bk ((blockPtr bk addr base).add i).off.toNat = false ∧
          s.mem.check ((blockPtr bk addr base).add i) 1 1 .read = .ok kk) ∧
        (∀ i < n, ∀ mb aid', read_byte_raw_mem (Memory_stack_memory (state_memory_stack st.1))
          (Z.ofInt (addr.toInt + i)) = some (mb, aid') →
          ∀ k ∈ Equiv.Whole.GlueF4.mbAids mb, ¬ E k) ∧
        (PPtr.val (blockPtr bk addr base)).addr? s.mem = some aa ∧
        s.mem.meta? bk = some kk ∧ s.mem.hiddenAt bk = false ∧ kk.live ≠ .dead ∧
        s.accessFree = true := by
  simp only [Equiv.Corr.globNamesD, List.mem_map] at hgn
  obtain ⟨vg, hvg, rfl⟩ := hgn
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hvg
  obtain ⟨pv, pl, hpv, hpl, hr⟩ := hG i vg hi
  have hlk : Maps.lookup vg.g_ident genv = some dv0 := by
    simpa [Equiv.Sim.OpdF5.atomVal5] using hat
  have hdv : dv0 = DVALUE_Base (DVALUE_Pointer pv) := by
    rw [show Maps.lookup vg.g_ident genv = RM.find vg.g_ident genv from rfl, hpv] at hlk
    cases hlk; rfl
  subst hdv
  obtain ⟨aid, b, k, haid, hb, hk, hst, -, hks⟩ :=
    (Equiv.Whole.RelF4.globalsLogInv_of_fixedKept hFK hGLog).1 vg hvg pv hpv
  obtain ⟨addr, pr⟩ := pv
  have hpr : pr = some [aid] := by
    simp only [Equiv.Bridge.VPtr.aid?] at haid; split at haid <;> simp_all
  subst hpr
  simp only at hb
  rcases hsrc with ⟨_, he, -⟩ | ⟨q', rfl, hac, hgp⟩ | ⟨-, ht, -⟩
  · cases he
  rotate_left
  · simp [Equiv.Whole.RelF3.dvPtrs] at ht
  rcases hac with ⟨h, -⟩ | ⟨a', h, -⟩ | ⟨a', aid', b', base', h, hb', rfl, -⟩
  · cases h
  · cases h
  cases h
  rw [hb] at hb'; cases hb'
  obtain ⟨a2, aid2, b2, base2, k2, he2, hb2, hk2, hkind, hlive, hhid, hpad⟩ := hgp _ _ rfl
  cases he2
  rw [hb] at hb2; cases hb2
  rw [hk] at hk2; cases hk2
  have hpos : 0 < k.size := by
    have := hsz vg hvg
    omega
  obtain ⟨aa, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := PutsStrF6.global_str_facts6 (μ := μ) (s := s) (addr := addr)
    (hinv.rel.inj.1 _ _ _ hb) hk hlive hhid hkind hpad hks hpos (hBS.align_pos hb hk)
    (hinv.wf.fits hk) hA
  refine ⟨addr, aid, b, addr, aa, k, k.size, rfl, rfl, hb, h1, h2, h3, h4, ?_, h5, h6, h7, h8, h9⟩
  -- the bytes of `@g`'s object belong to `aid`, which `@g`'s value carries: no `argv` pointer
  intro j hj mb aid' hrd
  obtain ⟨mb', hrd'⟩ := hinv.rel.bytesL aid b addr k j hb hk hlive (by omega)
  rw [hrd'] at hrd
  cases hrd
  refine hNA _ mb aid hrd' ⟨vg.g_ident, DVALUE_Base (DVALUE_Pointer (addr, some [aid])), ?_, ?_⟩
  · rw [hgv]; exact hlk
  · simp [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?]

end Equiv.Whole.PutsStrF6

/-! ## 4. `free` at address `0` -/

namespace Equiv.Whole.FreeZeroAddrF6
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Bridge (MemMap PtrRel VState)

/-- **LLVM2Lean's address of a zero-address pointer, exemption `E`** (`FreeZeroAddrF6.addr?_zero`
with `hA : AddrAgreeExcept E` and `hmap` (`MemF6.inv.rel.mapped`) in place of `MemF6`, and `aid`
outside `E`). -/
theorem addr?_zero_except {E : N → Prop} {μ : MemMap} {m : Mem} (hA : AddrAgreeExcept E μ.ι m)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    {addr : Z} {aid : N} {q : Ptr} (hp : PtrRel μ.ι (addr, some [aid]) (.val q))
    (hna : ¬ E aid) (hz : addr.toInt = 0) :
    (PPtr.val q).addr? m = some 0 := by
  cases hp with
  | alloc a aid b base hι =>
    obtain ⟨k, hk⟩ := hmap aid b base hι
    have := hA aid b base k hna hι hk
    simp only [PPtr.addr?_val, Mem.addrOf, hk, Option.map_some, this, ← BitVec.ofInt_add]
    rw [show base.toInt + (addr.toInt - base.toInt) = 0 by omega]; rfl

end Equiv.Whole.FreeZeroAddrF6
