import Equiv.Sim.CallF5

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3
open Equiv.Sim.CallF3 (PlainVS PtrShape)
open Equiv.Sim.InstrF4Mem (EvalsTo AddrCase4 LivePtrB GlobalOpd)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
open Equiv.Sim.OpdF5 (atomVal5)
open Equiv.Sim.CallF4 (CallF4)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L Equiv.Sim.Call
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Sim.CallF5 (ArgSrc5 checkAttrs_empty_tyD5)
set_option autoImplicit false

/-! # The arguments of a call of a definition, F6 (`call_sim6`)

CallDef6's part (b) (`.args`): `CallF5.call_sim5` at F6. F5's call reads its locals' liveness
`LocalsLive4 μ s.mem ex l ρ` for one purpose, the pointer argument held in a local (through
`InstrF4Mem.addr_opd4`): there it concludes `AddrCase4`, a *live* pointer. At F6 a local may hold a
dangling stack pointer (`RelF6.LocalsLiveF6`: the stack disjunct no longer asks `k.live = .alive` or
frame membership; `dangle_stack.ll`), and passing it to a call is legal: only an access through it is
excluded (`NoDanglingObs`). So `call_sim6` takes, in place of `LocalsLive4`,

* `hN : NoNoprov ρ`: no LLVM2Lean value of the caller is a provenance-free pointer (`LocalsLiveF6`'s
  second conjunct, (L4));
* `hmap : BlocksMapped μ s.mem`: every block `μ` maps an allocation to has a record in `s.mem`
  (`MemRel.mapped`, so `MemF6.inv.rel.mapped`). It gives `PtrShape` and `PlainVS` for a dangling
  stack pointer, whose block is kept (LLVM2Lean never deletes a block record, it marks it dead).

Its conclusion is `call_sim5`'s, word for word. A pointer argument held in a local is `ArgSrc5`'s
first case (a caller's local), as at F5; it is not claimed live. `ArgsLiveF6` (`Whole/CallArgsF6`)
reads the per-argument facts, with `LocalsLiveF6`'s stack disjunct.

The `argv` premise `hxa` of `call_sim5` is not needed: it only served `addr_opd4`'s liveness read.

Duplication: `arg_sim6` is `CallF5.arg_sim5` with its `ptr` case split by hand (a local through
`EnvRel` and `PtrRel`; a constant by `ptr_const6`, which is `InstrF4Mem.addr_opd4`'s constant arm,
which never reads `LocalsLive4`). `args_sim6` and `call_sim6` are `args_sim5`/`call_sim5` with the two
premises substituted. `AddrOpdF6.addr_opd6` has the same constant arm.
-/

namespace Equiv.Sim.CallF6

/-- **Every mapped allocation's block has a record** (`Bridge.MemRel.mapped`). -/
def BlocksMapped (μ : MemMap) (mem : LLVM2Lean.IR.Mem) : Prop :=
  ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, mem.meta? b = some k

section Args
variable [Who] {o : Orc}

omit [Who] in
/-- `MemRel` gives `BlocksMapped`. -/
theorem BlocksMapped.of_memRel {μ : MemMap} {σ : VState} {mem : LLVM2Lean.IR.Mem}
    (h : Equiv.Bridge.MemRel μ σ mem) : BlocksMapped μ mem := h.mapped

/-- **A pointer constant, F6** (`InstrF4Mem.addr_opd4`'s constant arm, which reads no locals): an
F4 pointer constant that is `@g` only for a global variable evaluates to poison, `null`, or a
global's live pointer. -/
theorem ptr_const6 {μ : MemMap} {m : Module} {l : local_env} {ρ : Env} {s : St} {e : exp dtyp}
    {c : LLVM2Lean.IR.Const} (o : Orc) {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hK : Equiv.Corr.ConstRel m (.DTYPE_Base .DTYPE_Pointer) e c)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e) :
    ∃ (a : dvalue) (w : LLVM2Lean.IR.PPtr),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some a ∧
      EvalsTo ρ (.const c) o s (.ptr w) ∧ AddrCase4 μ s.mem a w := by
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
      exact ⟨_, _, hlk, Equiv.Sim.InstrF4Mem.run_eval_global ρ g _ o s hgl,
        .inr (.inr ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩)⟩

/-- **One argument of an F6 call, `NoNoprov` read at a local only** (`arg_sim6` with `hN` asked only
when the operand is a local): at `wild := true` (`RelF6.NoprovOk6 true =
True`) a caller has no `NoNoprov ρ`, but a constant operand (`puts`' `@g`) never reads `ρ`. The
conclusion is `arg_sim6`'s. -/
theorem arg_sim6L {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hmap : BlocksMapped μ s.mem)
    (hG : GlobalsLive4 μ m genv s) (hwf : 0 < s.mem.blocks.size)
    {dt : dtyp} {e : exp dtyp} {a : LLVM2Lean.IR.Arg}
    (hty : TyRel dt a.ty) (hO : Equiv.Corr.OpdRel m sc dt e a.val)
    (hF : Equiv.Corr.tatomD5 gl (dt, e) = true) (hpo : Equiv.Corr.opdPtrOkD (dt, e) = true)
    (hgo : GlobalOpd m e) (hN : ∀ x, e = .EXP_Ident (.ID_Local x) → NoNoprov ρ)
    (hc : Opd.check m Γ a.val a.ty = .ok ()) :
    ∃ (dv : dvalue) (w : Val), atomVal5 l genv (some dt) e = some dv ∧
      EvalsTo ρ a.val o s w ∧ ValRel μ.ι dt dv w ∧ PlainVS (o := o) s w ∧
      PtrShape s dt w ∧ ArgSrc5 μ s.mem l ρ dt e dv w := by
  obtain ⟨aty, av, aat⟩ := a
  simp only at hty hO hc ⊢
  have hF' := hF
  simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at hF'
  by_cases hp : dt = .DTYPE_Base .DTYPE_Pointer
  · subst hp
    cases hty
    have hk0 : ∀ addr : Z,
        s.mem.meta? (⟨0, BitVec.ofInt 64 addr.toInt, []⟩ : Ptr).blk = some s.mem.blocks[0] := by
      intro addr; simp [LLVM2Lean.IR.Mem.meta?, hwf]
    cases hO with
    | loc hx =>
      -- a local: `EnvRel`'s value, which may be a dangling stack pointer
      rename_i x lvl
      obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hx
      have htt : t' = .ptr 0 := by
        simp only [LLVM2Lean.IR.Opd.check, hΓ] at hc
        have hc' : t' = .ptr 0 ∧ (LLVM2Lean.IR.Ty.ptr 0).sized = true := by
          simpa [LLVM2Lean.IR.req] using hc
        exact hc'.1
      subst htt
      obtain rfl := TyRel.inj ht' .ptr
      have hav : atomVal5 l genv (some (.DTYPE_Base .DTYPE_Pointer)) (.EXP_Ident (.ID_Local x)) =
          some dv := by
        simp [atomVal5, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, hl]
      have hev : EvalsTo ρ (.loc lvl) o s w := EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ)
      have hmem : w ∈ ρ.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hρ)
      have hsrc : ArgSrc5 μ s.mem l ρ (.DTYPE_Base .DTYPE_Pointer) (.EXP_Ident (.ID_Local x)) dv w :=
        .inl ⟨x, rfl, hl, hmem⟩
      refine ⟨dv, w, hav, hev, hv, ?_⟩
      cases hv with
      | ptr q w hq =>
        cases hq with
        | alloc a aid b base hb =>
          obtain ⟨k, hk⟩ := hmap aid b base hb
          exact ⟨Equiv.Sim.CallF3.plainVS_ptr hk, fun _ => .inr ⟨_, _, rfl, hk⟩, hsrc⟩
        | nullBlock a =>
          exact ⟨Equiv.Sim.CallF3.plainVS_ptr (hk0 a), fun _ => .inr ⟨_, _, rfl, hk0 a⟩, hsrc⟩
        | nullBlockWild a =>
          exact ⟨Equiv.Sim.CallF3.plainVS_ptr (hk0 a), fun _ => .inr ⟨_, _, rfl, hk0 a⟩, hsrc⟩
        | noprovNil a res sole =>
          have := hN x rfl _ hmem
          simp [Equiv.Whole.RelF3.valNoprov] at this
        | noprovWild a res sole =>
          have := hN x rfl _ hmem
          simp [Equiv.Whole.RelF3.valNoprov] at this
      | poison _ t hty =>
        cases hty
        exact ⟨Equiv.Sim.CallF3.plainVS_poison, fun _ => .inl rfl, hsrc⟩
    | const hK =>
      obtain ⟨dv, w, hv, he, hcase⟩ := ptr_const6 (l := l) (ρ := ρ) o hK hG hgo
      have hsrc : ArgSrc5 μ s.mem l ρ (.DTYPE_Base .DTYPE_Pointer) e dv (.ptr w) := by
        refine .inr (.inl ⟨w, rfl, hcase, fun addr aid hdv => ?_⟩)
        subst hdv
        cases hK with
        | global hg hn =>
          rename_i g gl
          subst hn
          obtain ⟨pv, pl, hlk, -, -, hGP⟩ := hG g gl hg
          simp only [Equiv.Sim.LocalsLive4.atomVal4] at hv
          rw [hlk] at hv; cases hv
          exact hGP
        | func hf hn => obtain ⟨g, hg⟩ := hgo rfl _ (.func hf hn); cases hg
        | decl hd hn hi => obtain ⟨g, hg⟩ := hgo rfl _ (.decl hd hn hi); cases hg
        | null =>
          have h1 : (Vellvm.Semantics.Interfaces.Pointer.null : Equiv.Bridge.VPtr) = (addr, some [aid]) := by
            simpa [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2, Equiv.Ops.vptr] using hv
          have h2 := congrArg Prod.snd h1
          cases h2
        | zero ht hz =>
          cases ht
          have h0 : Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer))
              EXP_Zero_initializer = some (Equiv.Ops.vptr Vellvm.Semantics.Interfaces.Pointer.null) := by
            simp only [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2]
            rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
            simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base]; rfl
          rw [h0] at hv
          have h1 : (Vellvm.Semantics.Interfaces.Pointer.null : Equiv.Bridge.VPtr) = (addr, some [aid]) := by
            simpa [Equiv.Ops.vptr] using hv
          have h2 := congrArg Prod.snd h1
          cases h2
        | _ =>
          simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal,
            poison_of_dtyp, dtyp_is_empty, Equiv.Ops.vptr] at hv
      refine ⟨dv, .ptr w, Equiv.Sim.OpdF5.atomVal5_of_atomVal4 hv, he, ?_⟩
      rcases hcase with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩
      · exact ⟨.poison (.DTYPE_Base .DTYPE_Pointer) (.ptr 0) rfl, Equiv.Sim.CallF3.plainVS_poison,
          fun _ => .inl rfl, hsrc⟩
      · have hk0 : s.mem.meta? (⟨0, BitVec.ofInt 64 addr.toInt, []⟩ : Ptr).blk = some s.mem.blocks[0] := by
          simp [LLVM2Lean.IR.Mem.meta?, hwf]
        exact ⟨.ptr _ _ (.nullBlock addr), Equiv.Sim.CallF3.plainVS_ptr hk0,
          fun _ => .inr ⟨_, _, rfl, hk0⟩, hsrc⟩
      · obtain ⟨k, hk, -⟩ := hlv.meta hb
        exact ⟨.ptr _ _ (.alloc _ _ _ _ hb), Equiv.Sim.CallF3.plainVS_ptr hk,
          fun _ => .inr ⟨_, _, rfl, hk⟩, hsrc⟩
  · cases hO with
    | loc hx =>
      rename_i x lvl
      obtain ⟨dv, w, h1, h2, h3⟩ := Equiv.Sim.Instr.opd_sim (H := LLVM2Lean.IR.Mem) hE (.loc hx)
        (by simp [Equiv.Corr.atomD]) hty hc
      obtain ⟨dv', w', t', hl, hρ, -⟩ := hE.2.2 lvl x hx
      have hw : w' = w := Equiv.Sim.CallF4.evalsTo_inj (o := o) (s := s)
        (EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ)) (EvalsTo.of_pure h2)
      subst hw
      have hlk : Maps.lookup x l = some dv := by
        simpa [atomVal] using h1
      refine ⟨dv, w', ?_, EvalsTo.of_pure h2, h3,
        Equiv.Sim.CallF3.plainVS_of_checkAttrs w' (checkAttrs_empty_tyD5 h3 hF'.1 hp ""),
        fun h => absurd h hp,
        .inl ⟨x, rfl, hlk, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hρ)⟩⟩
      simp [atomVal5, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, hlk]
    | const hK =>
      simp only [Equiv.Corr.opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hpo
      rcases hpo with (hpd | hloc) | ⟨hpf, -⟩
      · exfalso; apply hp; revert hpd; unfold Equiv.Corr.ptrD; split <;> simp_all
      · exfalso; cases hK <;> simp [Equiv.Corr.isLocalD] at hloc
      · obtain ⟨dv, w, h1, he, h3⟩ := Equiv.Sim.OpdF5.const_sim5 (H := LLVM2Lean.IR.Mem)
          (ι := μ.ι) (l := l) (genv := genv) hK hF'.2 hF'.1 hpf
        obtain ⟨t0, ht0, -⟩ := Equiv.Bridge.ValRel.hasTy h3
        obtain ⟨hnp, hnv⟩ := Equiv.Sim.InstrF3.noPtr_of_valRel h3 ht0
          (Equiv.Sim.InstrF3.tyNoPtr_of_ptrFree ht0 hpf)
        have hdp : Equiv.Whole.RelF3.dvPtrs dv = [] := by
          rcases hq : Equiv.Whole.RelF3.dvPtrs dv with _ | ⟨q, qs⟩
          · rfl
          · exact absurd (Equiv.Whole.LiveBridgeF3.ptrIn_of_mem_dvPtrs (hq ▸ List.mem_cons_self))
              (hnp q)
        exact ⟨dv, w, h1, EvalsTo.of_pure (by simpa [Opd.eval] using he), h3,
          Equiv.Sim.CallF3.plainVS_of_checkAttrs w (checkAttrs_empty_tyD5 h3 hF'.1 hp ""),
          fun h => absurd h hp, .inr (.inr ⟨hpf, hdp, hnv⟩)⟩

/-- **One argument of an F6 call** (`CallF5.arg_sim5` without `LocalsLive4`): the values are
related, LLVM2Lean's evaluates and its empty checks pass at `s`, with the argument's source. A
pointer held in a local may dangle. -/
theorem arg_sim6 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hN : NoNoprov ρ) (hmap : BlocksMapped μ s.mem)
    (hG : GlobalsLive4 μ m genv s) (hwf : 0 < s.mem.blocks.size)
    {dt : dtyp} {e : exp dtyp} {a : LLVM2Lean.IR.Arg}
    (hty : TyRel dt a.ty) (hO : Equiv.Corr.OpdRel m sc dt e a.val)
    (hF : Equiv.Corr.tatomD5 gl (dt, e) = true) (hpo : Equiv.Corr.opdPtrOkD (dt, e) = true)
    (hgo : GlobalOpd m e)
    (hc : Opd.check m Γ a.val a.ty = .ok ()) :
    ∃ (dv : dvalue) (w : Val), atomVal5 l genv (some dt) e = some dv ∧
      EvalsTo ρ a.val o s w ∧ ValRel μ.ι dt dv w ∧ PlainVS (o := o) s w ∧
      PtrShape s dt w ∧ ArgSrc5 μ s.mem l ρ dt e dv w :=
  arg_sim6L hE hmap hG hwf hty hO hF hpo hgo (fun _ _ => hN) hc

/-- **Call arguments, F6, `NoNoprov` read at locals only** (`args_sim6` with `arg_sim6L`'s `hN`). -/
theorem args_sim6L {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hmap : BlocksMapped μ s.mem)
    (hG : GlobalsLive4 μ m genv s)
    (hwf : 0 < s.mem.blocks.size) :
    ∀ {cps : List LLVM2Lean.IR.ParamAttrs} {args : List ((dtyp × exp dtyp) × List param_attr)}
      {as : List LLVM2Lean.IR.Arg},
    Equiv.Corr.ArgsRel m sc cps args as →
    args.all (fun p => Equiv.Corr.tatomD5 gl p.1 && Equiv.Corr.opdPtrOkD p.1) = true →
    (∀ p ∈ args, GlobalOpd m p.1.2) →
    (∀ p ∈ args, ∀ x, p.1.2 = .EXP_Ident (.ID_Local x) → NoNoprov ρ) →
    (∀ a ∈ as, Opd.check m Γ a.val a.ty = .ok ()) →
    ∃ (dvs : List dvalue) (ws : List Val),
      args.mapM (fun p => atomVal5 l genv (some p.1.1) p.1.2) = some dvs ∧
      dvs.length = args.length ∧ ws.length = as.length ∧
      ∀ (j : Nat) (p : (dtyp × exp dtyp) × List param_attr) (a : LLVM2Lean.IR.Arg) (dv : dvalue) (w : Val),
        args[j]? = some p → as[j]? = some a → dvs[j]? = some dv → ws[j]? = some w →
        EvalsTo ρ a.val o s w ∧ TyRel p.1.1 a.ty ∧ ValRel μ.ι p.1.1 dv w ∧
        PlainVS (o := o) s w ∧ Equiv.Corr.OpdRel m sc p.1.1 p.1.2 a.val ∧
        atomVal5 l genv (some p.1.1) p.1.2 = some dv ∧ PtrShape s p.1.1 w ∧
        ArgSrc5 μ s.mem l ρ p.1.1 p.1.2 dv w
  | _, _, _, .nil, _, _, _, _ => ⟨[], [], rfl, rfl, rfl, fun j _ _ _ _ h => by simp at h⟩
  | _, _, _, @Equiv.Corr.ArgsRel.cons _ _ _ dt e pas a rest as _ _ hty ho hr, hF, hgo, hN, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at hF
    obtain ⟨⟨hd, hk⟩, hF'⟩ := hF
    obtain ⟨dv, w, hv, he, hrel, hpl, hsh, hsrc⟩ := arg_sim6L (o := o) hE hmap hG hwf hty ho hd hk
      (hgo _ List.mem_cons_self) (hN _ List.mem_cons_self) (hc a (by simp))
    obtain ⟨dvs, ws, hvs, hl1, hl2, hp⟩ :=
      args_sim6L hE hmap hG hwf hr (by simpa using hF') (fun p h => hgo p (List.mem_cons_of_mem _ h))
        (fun p h => hN p (List.mem_cons_of_mem _ h)) (fun a' h => hc a' (by simp [h]))
    refine ⟨dv :: dvs, w :: ws, by simp [hv, hvs], by simp [hl1], by simp [hl2], ?_⟩
    intro j p a' dv' w' h1 h2 h3 h4
    cases j with
    | zero =>
      simp at h1 h2 h3 h4; subst h1 h2 h3 h4; exact ⟨he, hty, hrel, hpl, ho, hv, hsh, hsrc⟩
    | succ j => simp at h1 h2 h3 h4; exact hp j p a' dv' w' h1 h2 h3 h4

/-- **Call arguments, F6** (`CallF5.args_sim5` without `LocalsLive4`). -/
theorem args_sim6 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hN : NoNoprov ρ) (hmap : BlocksMapped μ s.mem)
    (hG : GlobalsLive4 μ m genv s)
    (hwf : 0 < s.mem.blocks.size) :
    ∀ {cps : List LLVM2Lean.IR.ParamAttrs} {args : List ((dtyp × exp dtyp) × List param_attr)}
      {as : List LLVM2Lean.IR.Arg},
    Equiv.Corr.ArgsRel m sc cps args as →
    args.all (fun p => Equiv.Corr.tatomD5 gl p.1 && Equiv.Corr.opdPtrOkD p.1) = true →
    (∀ p ∈ args, GlobalOpd m p.1.2) →
    (∀ a ∈ as, Opd.check m Γ a.val a.ty = .ok ()) →
    ∃ (dvs : List dvalue) (ws : List Val),
      args.mapM (fun p => atomVal5 l genv (some p.1.1) p.1.2) = some dvs ∧
      dvs.length = args.length ∧ ws.length = as.length ∧
      ∀ (j : Nat) (p : (dtyp × exp dtyp) × List param_attr) (a : LLVM2Lean.IR.Arg) (dv : dvalue) (w : Val),
        args[j]? = some p → as[j]? = some a → dvs[j]? = some dv → ws[j]? = some w →
        EvalsTo ρ a.val o s w ∧ TyRel p.1.1 a.ty ∧ ValRel μ.ι p.1.1 dv w ∧
        PlainVS (o := o) s w ∧ Equiv.Corr.OpdRel m sc p.1.1 p.1.2 a.val ∧
        atomVal5 l genv (some p.1.1) p.1.2 = some dv ∧ PtrShape s p.1.1 w ∧
        ArgSrc5 μ s.mem l ρ p.1.1 p.1.2 dv w
  | _, _, _, hA, hF, hgo, hc => args_sim6L (o := o) hE hmap hG hwf hA hF hgo (fun _ _ _ _ => hN) hc

end Args

section CallL
variable [Who] {o : Orc} {cfg : SemCfg} {m : Module}

/-- **A direct call of a defined function, F6** (CallDef6 part (b), `.args`): `CallF5.call_sim5`
with `NoNoprov ρ` and `BlocksMapped μ s₀.mem` in place of `LocalsLive4 μ s₀.mem ex l ρ`, and without
the `argv` premise. The conclusion is `call_sim5`'s. A pointer argument held in a local is
`ArgSrc5`'s first case and may dangle. -/
theorem call_sim6 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {id : instr_id} {dt : dtyp} {fe : exp dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call}
    {names libs : List function_id} {gl : List global_id} {ha : Bool} {s₀ : St}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hE : EnvRel μ.ι sc Γ l ρ) (hN : NoNoprov ρ) (hmap : BlocksMapped μ s₀.mem)
    (hG : GlobalsLive4 μ m genv s₀)
    (hwf : 0 < s₀.mem.blocks.size)
    (hI : Equiv.Corr.InstRel m sc id (.INSTR_Call (dt, fe) args anns obs) md (.call c))
    (hF : Equiv.Corr.callOkD5 names libs gl ha id (.INSTR_Call (dt, fe) args anns obs) = true)
    (hpo : ∀ p ∈ args, Equiv.Corr.opdPtrOkD p.1 = true) (hgo : ∀ p ∈ args, GlobalOpd m p.1.2)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    (hM : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
      fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {})
    (hnd : ∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
      fe ≠ .EXP_Ident (.ID_Global (.Name (string.ofString dc.name))))
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp fe = none) :
    ∃ (s : string) (g : FnId) (fn : Func) (dvs : List dvalue) (ws : List Val)
      (post : exc ⊕ dvalue → CFGtop Unit),
      fe = .EXP_Ident (.ID_Global (.Name s)) ∧ obs = [] ∧
      c.callee = .defined g ∧ m.funcs[g]? = some fn ∧ string.ofString fn.name = s ∧
      TyRel dt c.fty.ret ∧ c.tail ≠ .musttail ∧ (c.tail = .tail → ha = false) ∧
      args.mapM (fun p => atomVal5 l genv (some p.1.1) p.1.2) = some dvs ∧
      dvs.length = args.length ∧ ws.length = c.args.length ∧
      fn.ty = c.fty ∧ c.fty.params = c.args.map (·.ty) ∧ c.fty.varargs = false ∧
      (∀ (j : Nat) (p : (dtyp × exp dtyp) × List param_attr) (a : LLVM2Lean.IR.Arg) (dv : dvalue)
          (w : Val),
        args[j]? = some p → c.args[j]? = some a → dvs[j]? = some dv → ws[j]? = some w →
        TyRel p.1.1 a.ty ∧ ValRel μ.ι p.1.1 dv w ∧ Equiv.Corr.OpdRel m sc p.1.1 p.1.2 a.val ∧
        atomVal5 l genv (some p.1.1) p.1.2 = some dv ∧ EvalsTo ρ a.val o s₀ w ∧
        PtrShape s₀ p.1.1 w ∧ ArgSrc5 μ s₀.mem l ρ p.1.1 p.1.2 dv w) ∧
      CallF4 (o := o) m ρ c g fn ws s₀ ∧
      -- Vellvm: up to the call event, and back
      (∀ {R O : Type} (r : Runner R O) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
          (k : Unit → CFGtop R) (st : FusedS) (fv : dvalue),
        locals st = l → globals st = genv → Maps.lookup (Name s) (globals st) = some fv →
        TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, fe) args anns obs), md) va) k) st)
          (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv (Equiv.Sim.Call.callArgs args dvs)))
            (fun y => ITree.bind (post y) k)) st)) ∧
      (∀ {R O : Type} (r : Runner R O) (k : Unit → CFGtop R) (st : FusedS) (v : dvalue),
        TauTo (r.run (ITree.bind (post (.inr v)) k) st) (r.run (k ()) (Equiv.Sim.Call.callWrite id v st))) ∧
      -- LLVM2Lean: around the callee's run, not `tail`
      (c.tail ≠ .tail → ∀ (cfg : SemCfg) (call : CallTarget → M Ret) (f : FnId) (caller : Func)
          (lb : Label) (k : Val → LLVM2Lean.IR.BMl Ret),
        ∃ kL : Ret → St → FVM.T LLVM2Lean.IR.Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
          (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k (.call c))).run o s₀ =
            Equiv.Sim.Call.thenK ((call ⟨.fn g, ws, c.args.map (·.ty), {}⟩).run o s₀) kL ∧
          ∀ (w : Val) (s₂ : St), PlainVS (o := o) s₂ w →
            kL (.ret w) s₂ = (blockStep (k w)).run o s₂) ∧
      -- LLVM2Lean: `tail`
      (c.tail = .tail → ∀ (cfg : SemCfg) (call : CallTarget → M Ret) (f : FnId) (caller : Func)
          (lb : Label) (k : Val → LLVM2Lean.IR.BMl Ret),
        caller.paramAttrs.all (·.byval.isNone) = true →
        ∃ kL : Ret → St → FVM.T LLVM2Lean.IR.Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
          (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k (.call c))).run o s₀ =
            Equiv.Sim.Call.thenK ((call ⟨.fn g, ws, c.args.map (·.ty), {}⟩).run o
              (s₀.setMem (s₀.hideMem true))) kL ∧
          ∀ (w : Val) (s₂ : St), PlainVS (o := o) (s₂.setMem (s₂.hideMem false)) w →
            kL (.ret w) s₂ = (blockStep (k w)).run o (s₂.setMem (s₂.hideMem false))) ∧
      -- the continuation is `denote_instr`'s own (`RunHypF3.CallPin`)
      post = Equiv.Sim.Call.callPost id dt anns md := by
  have hI' := hI
  cases hI' with
  | call hC =>
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  obtain ⟨s, hfe, hint, hcal, hty, hA, hobs, -, hcc, hfaR, hrs, hmdv, hmd, htail⟩ := hC
  subst hfe hobs
  simp only [Equiv.Corr.callOkD5, Bool.and_eq_true] at hF
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hFa⟩, hann⟩, -⟩, -⟩, -⟩, -⟩ := hF
  obtain ⟨g, fn, hcg, hg, hnm⟩ : ∃ g fn, c.callee = .defined g ∧ m.funcs[g]? = some fn ∧
      string.ofString fn.name = s := by
    clear hA hrs hty hsh
    generalize c.callee = ce at hcal ⊢
    cases hcal with
    | defined hg hnm => exact ⟨_, _, rfl, hg, hnm⟩
    | external hd hn => exact absurd (by rw [hn]) (hnd _ _ hd)
    | intrinsic hi =>
      exfalso
      unfold Equiv.Corr.memIntr? at hi
      simp only [Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at hni
      split at hi <;> simp_all
  obtain ⟨hva, hret, hpar⟩ := Equiv.Sim.Call.callTyRel_defined hty hcg
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = none := by
    rw [hcg] at hint; exact Equiv.Corr.callNameOk_defined hint
  have hann' := Equiv.Sim.CallF3.anns_tail_of_D3 anns hann
  rw [hcg] at hA hrs
  have hpa0 : args.all (fun p => p.2.isEmpty) = true := by
    refine Equiv.Sim.CallF4.args_immarg_nil hA ?_
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this
    exact this.2
  have hFt : args.all (fun p => Equiv.Corr.tatomD5 gl p.1 && Equiv.Corr.opdPtrOkD p.1) = true := by
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this ⊢
    exact ⟨this.1, hpo p hp'⟩
  have hc : ∀ a ∈ c.args, Opd.check m Γ a.val a.ty = .ok () := fun a ha =>
    hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
  obtain ⟨dvs, ws, hvs, hl1, hl2, hp⟩ := args_sim6 (o := o) hE hN hmap hG hwf hA hFt hgo hc
  obtain ⟨hpa, hat, hlen⟩ := Equiv.Sim.Call.ArgsRel.attrs hA hpa0
  have hra0 : ann_ret_attributes anns = [] := Equiv.Sim.Call.ann_ret_attributes_tail anns hann'
  have hfa : ann_fun_attributes anns = [] := Equiv.Sim.Call.ann_fun_attributes_tail anns hann'
  have hattrs : c.attrs = {} := by
    rw [hfa] at hfaR; exact Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  have hra : (ann_ret_attributes anns).isEmpty = true := by simp [hra0]
  rw [hra0] at hrs
  have hrattrs : c.retAttrs = {} := hrs.nil_eq.1
  have hmt : c.tail ≠ .musttail := htail ▸ Equiv.Sim.Call.tailTr_ne_musttail anns hann'
  have htha : c.tail = .tail → ha = false := by
    intro ht
    rcases Equiv.Corr.tail_ok3 hann with h | ⟨_, h⟩ | h
    · first | (rw [← htail, h] at ht; cases ht) | (rw [htail, h] at ht; cases ht)
    · exact h
    · first | (rw [← htail, h] at ht; cases ht) | (rw [htail, h] at ht; cases ht)
  have hfty : fn.ty = c.fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hcg, hg, FVM.FrontendKit.req] at hsh
    cases hne : (fn.ty == c.fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  obtain ⟨hfp, hfr⟩ := hM g fn hg
  have hplain : ∀ w ∈ ws, PlainVS (o := o) s₀ w := by
    intro w hw'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hw'
    have hja : j < args.length := by omega
    have hjc : j < c.args.length := by omega
    have hjd : j < dvs.length := by omega
    exact (hp j _ _ _ _ (List.getElem?_eq_getElem hja) (List.getElem?_eq_getElem hjc)
      (List.getElem?_eq_getElem hjd) (List.getElem?_eq_getElem hj)).2.2.2.1
  have hCF : CallF4 (o := o) m ρ c g fn ws s₀ :=
    { callee := hcg, func := hg, fty := hfty, varargs := hva, argAttrs := hat, attrs := hattrs,
      retAttrs := hrattrs, md := hmd, cc := hcc, fnParams := hfp, fnRet := hfr, len := hl2,
      eval := fun j a w ha hw' => by
        have hja : j < c.args.length := (List.getElem?_eq_some_iff.1 ha).1
        have hjd : j < dvs.length := by omega
        have hjv : j < args.length := by omega
        intro β k
        exact (hp j _ a _ w (List.getElem?_eq_getElem hjv) ha (List.getElem?_eq_getElem hjd) hw').1 k,
      plain := hplain }
  refine ⟨s, g, fn, dvs, ws, Equiv.Sim.Call.callPost id dt anns md, rfl, rfl, hcg, hg, hnm, hret, hmt,
    htha, hvs, hl1, hl2, hfty, hpar, hva, fun j p a dv w h1 h2 h3 h4 => ?_, hCF, ?_, ?_, ?_, ?_, rfl⟩
  · obtain ⟨e1, e2, e3, -, e5, e6, e7, e8⟩ := hp j p a dv w h1 h2 h3 h4
    exact ⟨e2, e3, e5, e6, e1, e7, e8⟩
  · intro R O r va k st fv hl hgv hfv
    subst hl hgv
    exact Equiv.Sim.CallF5.VRun_call_to_event5 r id dt s args anns md va hint hpa hfa k st dvs fv hvs hfv
  · intro R O r k st v
    exact Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv k st v
  · intro htl cfg call f caller lb k
    exact Equiv.Sim.CallF4.blockStep_call4 (cfg := cfg) (call := call) (f := f) (caller := caller) (lb := lb) (k := k)
      hCF htl hmt
  · intro htl cfg call f caller lb k hcb
    exact Equiv.Sim.CallF4.blockStep_call4_tail (cfg := cfg) (call := call) (f := f) (caller := caller) (lb := lb)
      (k := k) hCF htl hcb

end CallL

end Equiv.Sim.CallF6
