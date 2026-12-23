import Equiv.Whole.CallRetWildF6
import Equiv.Whole.WildPairsF6Push
import Equiv.Whole.WildPairsF6Callee

/-!
# `callDef6W`'s pieces at `wild := true`

The call of a definition at `wild := true` (`CallStepWildF6.callDef6W`) is `CallDefF6.callDef6`'s
proof with the locals invariant at `true`. This file proves its call-side pieces at `true`:

* `arg_sim6W`, `args_sim6W`, `call_sim6W`: `CallF6.arg_sim6L`/`args_sim6L`/`call_sim6` with no
  `NoNoprov ρ` premise. A local may hold a `noprov` pointer (`PtrRel.noprovNil`/`noprovWild`, the
  cases `arg_sim6` refutes from `NoNoprov`); it is passed as is, has `PtrShapeW true` and passes
  `checkAttrsAll` under `{}` unchanged (`plainVS_noprovW`). They inhabit `ArgSim6W o true`,
  `ArgsSim6W o true` and `CallSim6W o true` (`argSim6W_true`, `argsSim6W_true`, `callSim6W_true`).

* `argsLiveW_of_call`: `ArgsLiveW true` of the call's arguments (`CallArgsF6.argsLive6_of_call` at
  `LocalsLive6 … true`).
* `R_F6_callee_entry6W`: the callee's entry is `R_F6 … true` (part (a)).
* `argShape6W`, `argsOKrP6_aggPW`: `StepF6G` alternative 4's entry check at `ArgsOKrP6 · · true`.
* `callDef6W_of`: `CallStepF6.CallDef6 … true` from `CorrWith`, `InF6` and part (c)
  `hRes : CallRetWildF6.CallDef6ResumeW true`. The proof is `CallDefF6.callDef6`'s with
  the pieces above in place of `call_sim6`/`argsLive6_of_call`/`CalleeEntry6`/`argsOKrP_aggP`.

With wild threading, `Mid6`/`R_F6`'s memory slot is `MemF6 … wild`, so
the callee's entry is stated at `MemF6 … true` (`memF6_setUsedW`, `lockF6_callStW`:
`RelF6EntryProof` lemmas at every `wild`) and the callee-return arm hands back `StepF6`'s `MemF6 … true`.

Duplication: the three proofs are `CallF6`'s with the two `noprov` cases filled and each
`PtrShape` result weakened (`PtrShapeW.weaken`).
`callDef6W_of` duplicates `CallDefF6.callDef6`.
-/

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
open Equiv.Sim.CallF5 (ArgSrc5 checkAttrs_empty_tyD5)
open Equiv.Sim.CallF6 (BlocksMapped ptr_const6)
open Equiv.Whole.CallRetWildF6 (PtrShapeW ArgSim6W ArgsSim6W CallSim6W)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.CallDefWildF6

section Args
variable [Who] {o : Orc}

/-- A pointer without provenance passes `checkAttrsAll` under `{}` unchanged (`checkDeref` needs no
byte): the `PlainVS` of `arg_sim6W`'s `noprov` cases. -/
theorem plainVS_noprovW (s : St) (a : BitVec 64) (r : Option Ptr) (sl : Bool) (st : Option I2PStamp) :
    PlainVS (o := o) s (.ptr (.noprov a r sl st)) := by
  intro what pend
  unfold checkAttrsAll
  simp [show ({} : ParamAttrs).unchecked = none from rfl, ValMd.applyPoison, Val.noFPClass,
    ValMd.applyLeaf_ptr_mem, SemM.run_bind, Equiv.Ops.HeapSite.run_getMem', checkDeref,
    show ({} : ParamAttrs).derefBytes = 0 from rfl]
  all_goals rfl

/-- **One argument of a call at `wild := true`** (`CallF6.arg_sim6L` without `hN`): a local may hold a
`noprov` pointer, passed as is. -/
theorem arg_sim6W {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hmap : BlocksMapped μ s.mem)
    (hG : GlobalsLive4 μ m genv s) (hwf : 0 < s.mem.blocks.size)
    {dt : dtyp} {e : exp dtyp} {a : LLVM2Lean.IR.Arg}
    (hty : TyRel dt a.ty) (hO : Equiv.Corr.OpdRel m sc dt e a.val)
    (hF : Equiv.Corr.tatomD5 gl (dt, e) = true) (hpo : Equiv.Corr.opdPtrOkD (dt, e) = true)
    (hgo : GlobalOpd m e)
    (hc : Opd.check m Γ a.val a.ty = .ok ()) :
    ∃ (dv : dvalue) (w : Val), atomVal5 l genv (some dt) e = some dv ∧
      EvalsTo ρ a.val o s w ∧ ValRel μ.ι dt dv w ∧ PlainVS (o := o) s w ∧
      PtrShapeW true s dt w ∧ ArgSrc5 μ s.mem l ρ dt e dv w := by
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
          exact ⟨Equiv.Sim.CallF3.plainVS_ptr hk, PtrShapeW.weaken (fun _ => .inr ⟨_, _, rfl, hk⟩), hsrc⟩
        | nullBlock a =>
          exact ⟨Equiv.Sim.CallF3.plainVS_ptr (hk0 a), PtrShapeW.weaken (fun _ => .inr ⟨_, _, rfl, hk0 a⟩), hsrc⟩
        | nullBlockWild a =>
          exact ⟨Equiv.Sim.CallF3.plainVS_ptr (hk0 a), PtrShapeW.weaken (fun _ => .inr ⟨_, _, rfl, hk0 a⟩), hsrc⟩
        | noprovNil a res sole =>
          exact ⟨plainVS_noprovW _ _ _ _ _, fun _ => .inr (.inr ⟨_, _, _, _, rfl⟩), hsrc⟩
        | noprovWild a res sole =>
          exact ⟨plainVS_noprovW _ _ _ _ _, fun _ => .inr (.inr ⟨_, _, _, _, rfl⟩), hsrc⟩
      | poison _ t hty =>
        cases hty
        exact ⟨Equiv.Sim.CallF3.plainVS_poison, PtrShapeW.weaken (fun _ => .inl rfl), hsrc⟩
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
          PtrShapeW.weaken (fun _ => .inl rfl), hsrc⟩
      · have hk0 : s.mem.meta? (⟨0, BitVec.ofInt 64 addr.toInt, []⟩ : Ptr).blk = some s.mem.blocks[0] := by
          simp [LLVM2Lean.IR.Mem.meta?, hwf]
        exact ⟨.ptr _ _ (.nullBlock addr), Equiv.Sim.CallF3.plainVS_ptr hk0,
          PtrShapeW.weaken (fun _ => .inr ⟨_, _, rfl, hk0⟩), hsrc⟩
      · obtain ⟨k, hk, -⟩ := hlv.meta hb
        exact ⟨.ptr _ _ (.alloc _ _ _ _ hb), Equiv.Sim.CallF3.plainVS_ptr hk,
          PtrShapeW.weaken (fun _ => .inr ⟨_, _, rfl, hk⟩), hsrc⟩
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
        PtrShapeW.weaken (fun h => absurd h hp),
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
          PtrShapeW.weaken (fun h => absurd h hp), .inr (.inr ⟨hpf, hdp, hnv⟩)⟩

/-- `ArgSim6W o true` (G8's statement) holds. -/
theorem argSim6W_true (o : Orc) : ArgSim6W o true :=
  fun hE _ hmap hG hwf _ _ _ hty hO hF hpo hgo hc => arg_sim6W (o := o) hE hmap hG hwf hty hO hF hpo hgo hc

/-- **Call arguments at `wild := true`** (`CallF6.args_sim6L` without `hN`). -/
theorem args_sim6W {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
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
    (∀ a ∈ as, Opd.check m Γ a.val a.ty = .ok ()) →
    ∃ (dvs : List dvalue) (ws : List Val),
      args.mapM (fun p => atomVal5 l genv (some p.1.1) p.1.2) = some dvs ∧
      dvs.length = args.length ∧ ws.length = as.length ∧
      ∀ (j : Nat) (p : (dtyp × exp dtyp) × List param_attr) (a : LLVM2Lean.IR.Arg) (dv : dvalue) (w : Val),
        args[j]? = some p → as[j]? = some a → dvs[j]? = some dv → ws[j]? = some w →
        EvalsTo ρ a.val o s w ∧ TyRel p.1.1 a.ty ∧ ValRel μ.ι p.1.1 dv w ∧
        PlainVS (o := o) s w ∧ Equiv.Corr.OpdRel m sc p.1.1 p.1.2 a.val ∧
        atomVal5 l genv (some p.1.1) p.1.2 = some dv ∧ PtrShapeW true s p.1.1 w ∧
        ArgSrc5 μ s.mem l ρ p.1.1 p.1.2 dv w
  | _, _, _, .nil, _, _, _ => ⟨[], [], rfl, rfl, rfl, fun j _ _ _ _ h => by simp at h⟩
  | _, _, _, @Equiv.Corr.ArgsRel.cons _ _ _ dt e pas a rest as _ _ hty ho hr, hF, hgo, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at hF
    obtain ⟨⟨hd, hk⟩, hF'⟩ := hF
    obtain ⟨dv, w, hv, he, hrel, hpl, hsh, hsrc⟩ := arg_sim6W (o := o) hE hmap hG hwf hty ho hd hk
      (hgo _ List.mem_cons_self) (hc a (by simp))
    obtain ⟨dvs, ws, hvs, hl1, hl2, hp⟩ :=
      args_sim6W hE hmap hG hwf hr (by simpa using hF') (fun p h => hgo p (List.mem_cons_of_mem _ h))
        (fun a' h => hc a' (by simp [h]))
    refine ⟨dv :: dvs, w :: ws, by simp [hv, hvs], by simp [hl1], by simp [hl2], ?_⟩
    intro j p a' dv' w' h1 h2 h3 h4
    cases j with
    | zero =>
      simp at h1 h2 h3 h4; subst h1 h2 h3 h4; exact ⟨he, hty, hrel, hpl, ho, hv, hsh, hsrc⟩
    | succ j => simp at h1 h2 h3 h4; exact hp j p a' dv' w' h1 h2 h3 h4

/-- `ArgsSim6W o true` (G8's statement) holds. -/
theorem argsSim6W_true (o : Orc) : ArgsSim6W o true :=
  fun hE _ hmap hG hwf _ _ _ hA hF hgo hc => args_sim6W (o := o) hE hmap hG hwf hA hF hgo hc

end Args

section CallL
variable [Who] {o : Orc}

/-- **A direct call of a defined function at `wild := true`** (`CallF6.call_sim6` without
`NoNoprov ρ`; the per-argument shape is `PtrShapeW true`). -/
theorem call_sim6W {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {id : instr_id} {dt : dtyp} {fe : exp dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call}
    {names libs : List function_id} {gl : List global_id} {ha : Bool} {s₀ : St}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hE : EnvRel μ.ι sc Γ l ρ) (hmap : BlocksMapped μ s₀.mem)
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
        PtrShapeW true s₀ p.1.1 w ∧ ArgSrc5 μ s₀.mem l ρ p.1.1 p.1.2 dv w) ∧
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
  obtain ⟨dvs, ws, hvs, hl1, hl2, hp⟩ := args_sim6W (o := o) hE hmap hG hwf hA hFt hgo hc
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

/-- `CallSim6W o true` (G8's statement) holds. -/
theorem callSim6W_true (o : Orc) : CallSim6W o true :=
  fun hE _ hmap hG hwf hI hF hpo hgo hw hM hnd hni =>
    call_sim6W (o := o) hE hmap hG hwf hI hF hpo hgo hw hM hnd hni

/-- **An argument's pointer leaves are paired at `wild := true`** (`WildPairsF6.WildPairV`), from the
caller's `EnvRel6 true` and `ArgSrc5`: a local argument is the level of its slot, which the caller's
pairing clause covers; a pointer constant is poison, `null` or an allocation's pointer against a
`.val`; a pointer-free argument has no pointer leaf and no `noprov`.
-/
theorem wildPairV_of_arg {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {dt : dtyp} {e : exp dtyp} {a : Opd} {dv : dvalue} {w : Val}
    (hE : WildPairsF6.EnvRel6 true μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc dt e a)
    (hev : EvalsTo ρ a o s w) (hv : ValRel μ.ι dt dv w) (hsrc : ArgSrc5 μ s.mem l ρ dt e dv w) :
    WildPairsF6.WildPairV dv w := by
  rcases hsrc with ⟨i, rfl, hl, -⟩ | ⟨q, rfl, hq, -⟩ | ⟨-, hdp, hnv⟩
  · cases hO with
    | loc hx =>
      rename_i lvl
      obtain ⟨dv', w', t', -, hρ, -⟩ := hE.1.2.2 lvl i hx
      have hw : w' = w := Equiv.Sim.CallF4.evalsTo_inj (o := o) (s := s)
        (EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ)) hev
      subst hw
      exact hE.2 lvl i dv w' hx hl hρ
    | const hK => cases hK
  · rcases hq with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, -, rfl, -⟩ <;>
      simp [WildPairsF6.WildPairV, WildPairsF6.WildPair]
  · exact Equiv.Whole.RelF6.wildPairV_of_rel hv (by simp [hdp]) hnv

end CallL

section ArgsLive
open Equiv.Whole.CallRetWildF6 (ArgLiveW ArgsLiveW)
open Equiv.Whole.RelF6 (LiveF6)

/-- **One argument's liveness from its source at `wild := true`** (`CallArgsF6.argLive6_of_src` at
`LiveF6 … true`): `ArgLiveW true` reads (L0) at `LeafProv6 true` and no (L4). -/
theorem argLiveW_of_src {μ : MemMap} {ex : Option local_id} {x : Equiv.Whole.RunHypF3.VPos} {ρ : Env}
    {mem : Mem} (hLv : LiveF6 μ ex x ρ mem true) {l : Vellvm.Semantics.Handlers.local_env}
    (hl : locals x.st = l) {dt : dtyp} {e : exp dtyp} {dv : dvalue} {w : Val}
    (hS : ArgSrc5 μ mem l ρ dt e dv w) (hxa : Equiv.Sim.InstrF3.NotArgv ex e) :
    ArgLiveW true μ x mem dv w := by
  subst hl
  obtain ⟨⟨h0, -, h1, -⟩, -, -, hAO, -, -⟩ := hLv
  rcases hS with ⟨i, he, hi, -⟩ | hc | ⟨-, hp, -⟩
  · have hex : ex ≠ some i := fun h => hxa i h he
    exact ⟨h0 i dv hi, fun aid ha => ⟨hAO i dv hi hex aid ha, h1 i dv hi aid ha⟩⟩
  · obtain ⟨q, rfl, hc, hgp⟩ := hc
    unfold Equiv.Sim.InstrF4Mem.AddrCase4 at hc
    rcases hc with ⟨hd, hq⟩ | ⟨addr, hd, hq⟩ | ⟨addr, aid, b, base, hd, hb, hq, -⟩
    · subst_vars
      exact ⟨by simp [Equiv.Whole.RelF3.dvPtrs, Equiv.Whole.RelF6.LeafProv6], by simp [Equiv.Whole.RelF3.dvAids]⟩
    · subst_vars
      exact ⟨by simp [Equiv.Whole.RelF3.dvPtrs, Equiv.Whole.RelF6.LeafProv6],
        by simp [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?]⟩
    · subst_vars
      refine ⟨by simp [Equiv.Whole.RelF3.dvPtrs, Equiv.Whole.RelF6.LeafProv6], fun aid' ha => ?_⟩
      have : aid' = aid := by
        simpa [Equiv.Whole.RelF3.dvAids, Equiv.Ops.vptr, Equiv.Bridge.VPtr.aid?] using ha
      subst this
      obtain ⟨a0, aid0, b0, base0, k, heq, hb0, hk, hgc, hlive, hhid, hpad⟩ := hgp addr aid' rfl
      simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨fun _ => ⟨b0, base0, k, hb0, hk, hlive, hhid, hpad⟩, .inl ⟨b0, base0, k, hb0, hk, hgc⟩⟩
  · refine ⟨by simp [hp], fun aid ha => ?_⟩
    rw [Equiv.Whole.RelF3.dvAids_nil_of_dvPtrs (by simp [hp])] at ha
    cases ha

/-- **A call's argument liveness at `wild := true`** (`CallArgsF6.argsLive6_of_call` at
`LiveF6 … true`): `ArgsLiveW true` of `callArgs args dvs` and `ws`. -/
theorem argsLiveW_of_call {μ : MemMap} {ex : Option local_id} {x : Equiv.Whole.RunHypF3.VPos}
    {ρ : Env} {mem : Mem} (hLv : LiveF6 μ ex x ρ mem true) {l : Vellvm.Semantics.Handlers.local_env}
    (hl : locals x.st = l)
    {α : Type} {args : List ((dtyp × exp dtyp) × List param_attr)} {dvs : List dvalue}
    {cas : List α} {ws : List Val}
    (hl1 : dvs.length = args.length) (hl2 : ws.length = cas.length) (hl3 : cas.length = args.length)
    (hxa : ∀ p ∈ args, Equiv.Sim.InstrF3.NotArgv ex p.1.2)
    (hp : ∀ (j : Nat) p a dv w, args[j]? = some p → cas[j]? = some a → dvs[j]? = some dv →
      ws[j]? = some w → ArgSrc5 μ mem l ρ p.1.1 p.1.2 dv w) :
    ArgsLiveW true μ x mem (Equiv.Sim.Call.callArgs args dvs) ws := by
  have hsrc := Equiv.Whole.RelF3.callArgs_index (cas := cas) (ws := ws)
    (fun p dv w => ArgLiveW true μ x mem dv w) hl1 hl2 hl3
    (fun j p a dv w h1 h2 h3 h4 =>
      argLiveW_of_src hLv hl (hp j p a dv w h1 h2 h3 h4) (hxa p (List.mem_of_getElem? h1)))
  refine ⟨fun a ha => ?_, trivial, fun a ha => ?_⟩
  · obtain ⟨p, -, w, h, -⟩ := hsrc.1 a ha; exact h
  · obtain ⟨p, -, w, -, h⟩ := hsrc.1 a ha; exact h

end ArgsLive

section Entry

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel VState)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock)
open Equiv.Ops (MemInv MemF3 PtrBytesOk FragsIn)
open Equiv.Ops.LiveBound (SizeBound)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)
open Equiv.Whole.RelF4 (RootsF4 ActsF4 LocalsInLogG ArgsLiveF4 ArgvOnly4 HeapLogged)
open Equiv.Whole.RelF6
open Equiv.Whole.F6 (OracleFrom6 VStep6 Rq6)

open Equiv.Whole.RelF6EntryProof (memF6_setUsed lockF6_callSt liveAid_callSt stackOwned_pushFrame
  vFrameCover_callSt)
open Equiv.Whole.CallArgsF6 (ArgsLiveF6)

open Equiv.Whole.CallRetWildF6 (ArgsLiveW)

/-- `RelF6EntryProof.memF6_setUsed` at every `wild`: `MemF6` ignores `used`/`peak`. -/
theorem memF6_setUsedW {μ : MemMap} {σ : VState} {mem : Mem} {wild : Bool}
    {Ad : PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New] (u p : Nat)
    (h : MemF6 μ σ mem wild Ad) : MemF6 μ σ {mem with used := u, peak := p} wild Ad where
  inv := RelF3.memInv_setUsed u p h.inv
  sb := h.sb
  nc := h.nc
  lock := h.lock
  vab := ⟨h.vab.base, h.vab.zero⟩
  padG := h.padG
  addr := Equiv.Whole.RelF6.AdCarry.of_addr h.addr fun _ k' hk' => ⟨k', hk', rfl, rfl⟩
  live := h.live
  owned := h.owned
  vcover := h.vcover
  place := h.place
  glue := h.glue
  heap := h.heap
  stackSz := h.stackSz

/-- `RelF6EntryProof.lockF6_callSt` at every `wild`: `callSt` keeps Vellvm's byte map and
`pushFrame` keeps LLVM2Lean's block records and contents. -/
theorem lockF6_callStW {μ : MemMap} {st1 : FusedS} {m : Mem} {dfg : VDef} {args : List (dtyp × dvalue)}
    {wild : Bool} (h : LockF6 μ st1.1 m wild) : LockF6 μ (callSt st1 dfg args).1 m.pushFrame wild := by
  cases wild
  · exact lockF6_callSt h
  · exact ⟨h.1, fun b k o q j as hk hb => h.2.1 b k o q j as (by simpa [Mem.pushFrame, Mem.meta?] using hk)
      (by simpa [Mem.pushFrame, Mem.byteAt] using hb),
      fun x p i aid b base k hr hb hk hl => by
        simpa [Mem.pushFrame, Mem.byteAt] using
          h.2.2 x p i aid b base k hr hb (by simpa [Mem.pushFrame, Mem.meta?] using hk) hl⟩

/-- **The callee's entries are related at `wild := true`** (CallDef6 part (a) at `true`):
`CalleeEntryF6.R_F6_callee_entry6` with the arguments' liveness `ArgsLiveW true` (a pointer leaf may be
Vellvm's wildcard `(a, none)`, an LLVM2Lean value may be `noprov`) and `MemPtrsLive6 … true`; the
conclusion is `R_F6 … true`. The callee's (L0) is `LeafProv6 true` and its (L4) is `NoprovOk6 true =
True`. The memory part is `R_F6_callee_entry6`'s word for word. -/
theorem R_F6_callee_entry6W {Ad : PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [AdCarry Ad E New] (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (hC : CorrWith ws q m) (hT : FunTable q F genv)
    {g : FnId} {fng : Func} {dfg : VDef} {b0 : VBlock}
    (hg : m.funcs[g]? = some fng) (hd : q.m_definitions[g]? = some dfg)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (dt : dtyp) (hty : TyRel dt fng.ty.ret)
    (args : List (dtyp × dvalue)) (vs : List Val) (hA : ArgsRel μ.ι args fng.ty.params vs)
    (hWP : ∀ (j : Nat) (a : dtyp × dvalue) (w : Val), args[j]? = some a → vs[j]? = some w →
      WildPairsF6.WildPairV a.2 w)
    (st1 : FusedS) (hgl : globals st1 = genv) (s1 : St) (ha : activeOK m s1)
    (hMF : MemF6 μ st1.1 s1.mem true Ad)
    (hfa : Equiv.Corr.inertAttrsL fng.attrs = true) (hAF : s1.accessFree = true)
    (hG : GlobalsInv μ q genv s1) (hGLog : GlueF4.GlobalsLogInv μ q genv s1.mem)
    (hLib : LibTable q F genv)
    (x : VPos) (hx : x.top = Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st1)))
    (hxs : x.st = callSt st1 dfg args)
    (hLM : RelF3.LogMatch μ x s1.mem) (hAL : ArgsLiveW true μ x s1.mem args vs)
    (hSL : RelF3.StackLogged μ x s1.mem) (hHL : HeapLogged μ x s1.mem)
    (hAO : ArgvOnly4 μ (Equiv.Corr.argvOf dfg) x s1.mem) (hPG : PadG μ s1.mem)
    (hAI : RelF3.AlignInv μ x s1.mem) (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s1)
    (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf dfg)) (hMLG : GlueF4.MemInLogG q x)
    (hCG : GlueF4.ConstGlobals μ q genv s1.mem) (hUO : UnnamedOk6 q μ st1 s1.mem)
    (hAc : ActsF6 m s1) (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ s1.mem)
    (hMP : Equiv.Whole.MemPtrsF6Defs.MemPtrsLive6 μ x s1.mem true)
    {Rq : VPos → List Equiv.Whole.F6.Req6}
    (hO : OracleFrom6 (VStep6 q F) Rq o x (FVM.HasTicks.tick s1 .int)) (hos : s1.os.started = false) :
    ∃ n, R_F6 q ws m F genv o μ x (entryV dfg b0 dt args st1) (GlueF4.entryL4 m o g fng vs s1 n)
      true (Rq := Rq) (Ad := Ad) := by
  -- F3's entry at the empty-argument liveness, then `InvF4` at the arguments' F4 liveness: the
  -- invariant is the only part of `R_F3_callee_entry`'s conclusion that reads `ArgsLive`/`ArgvOnly`.
  letI : Who := Who.main
  obtain ⟨d, w, hd', hw, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  rw [hd] at hd'; cases hd'
  obtain ⟨b, vb, sc0, hb, hvb, hid, hsc, hE⟩ := Equiv.Whole.RelEntry.R_callee_entry μ.ι hR hW st1 hA
  have hphi : vb.blk_phis = [] := by
    obtain ⟨b', vb', hb', hvb', -, -, hp, -⟩ := Equiv.Whole.RelInit.entry_block hR hW
    rw [hb] at hb'; cases hb'; rw [hvb] at hvb'; cases hvb'; exact hp
  have hfind : Equiv.Corr.findBlock dfg.df_instrs.init dfg.df_instrs.blks = some vb := by
    have h := hvb
    simp only [Equiv.Whole.Scope.vblockOf, hR.label0, Option.bind_some] at h
    exact h
  have hvb0 : vb = b0 := by
    have := Equiv.Whole.Rel.find_ocfg_map hfind
    rw [hb0] at this; cases this; rfl
  subst hvb0
  have hmeta : ∀ bk, (enterSt {} g (fng.attrs.meet {}) s1).mem.meta? bk = s1.mem.meta? bk := by
    intro bk; simp [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?]
  refine ⟨Equiv.Whole.RelF1.nCalls vb.blk_code, ⟨by rw [hx]; rfl, by rw [hx]; rfl, ?_⟩, dfg, w,
    ⟨hg, hd, hw, hR, rfl, hty, hT⟩, hG, hGLog, hLib, Or.inl ?_⟩
  · intro T O r hr k
    rw [hx, hxs]
    simp only [entryV, Equiv.Whole.RunHypF3.entryFrm, denote_block_eq, hphi]
    simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l,
      Vellvm.Utils.ListUtil.map_monad]
    exact TauTo.refl _
  have hp := hMF.inv.push
  refine ⟨0, vs.toArray, (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s1),
    ⟨b, vb, sc0, [], hb, hvb, hid, rfl, hsc, by simp [hphi, Equiv.Sim.TermF5.phiVals5], ?_, ?_, ?_, ?_,
    RelF4.globalsLive4_enterSt _ _ _ hGL, rfl, hPd, ?_,
    fun _ => rfl, Nat.le_refl _, ?_, ?_, actsF6_enter {} g hg hfa hAc,
    fun _ h => by cases h; exact ⟨hLG, hMLG⟩, ?_, ?_⟩, hos⟩
  · -- `EnvRel6 true` at the entry: `EnvRel` from `R_callee_entry`, and the pairing clause at the
    -- arguments' slots, by `WildPairsF6.wildPairs6_callee_entry` (each slot holds its argument,
    -- `RelEntry.lookup_argFrame`); `hWP` is its `ArgsWild` premise, unfolded.
    have hWP6 : WildPairsF6.WildPairs6 sc0 (locals (callSt st1 dfg args)) vs.toArray := by
      obtain ⟨b', vb', hb', hvb', -, -, -, -, -, -, -, -, hsc'⟩ := Equiv.Whole.RelInit.entry_block hR hW
      rw [hb] at hb'; cases hb'; rw [hvb] at hvb'; cases hvb'
      rw [hsc] at hsc'
      have e0 : sc0 = dfg.df_args.map some := List.append_cancel_right (Option.some.inj hsc')
      subst e0
      exact WildPairsF6.wildPairs6_callee_entry st1 dfg (Equiv.Whole.Scope.ssa hR).1
        (by have := hA.1; have := hA.2.1; have := hR.len; omega) hWP
    have hE6 : WildPairsF6.EnvRel6 true μ.ι sc0 (fng.inCtx 0 ++ b.params.toArray)
        (locals (callSt st1 dfg args)) vs.toArray := ⟨hE, hWP6⟩
    exact WildPairsF6.EnvRel6.mask _ (by simpa [addAll, GlueF4.entryL4, entryL, entryV] using hE6)
  · exact ⟨⟨⟨_, rfl⟩, rfl⟩, hgl, hgl⟩
  · refine ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ?_, ?_, ?_⟩
    · intro x hx
      simp only [enterSt_active, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact (Array.getElem?_eq_some_iff.1 hg).1
      · exact ha x hx
    · obtain ⟨_, _, _, _, _, hfa⟩ := (Equiv.Corr.inertAttrsL_iff _).1 hfa
      simp only [StG.accessFree, Bool.and_eq_true, Bool.not_eq_true'] at hAF ⊢
      refine ⟨hAF.1, ?_, ?_⟩
      · simp [enterSt, hfa, hAF.2.1]
        rfl
      · -- `accessFree` asks the `errno` object's right too (`StG.accessFree`,
        -- `LLVM2Lean/IR/Sem/State.lean:1361-1367`); the entered activation's `errnomem` is the
        -- default `readwrite` (`FnAttrs.act`, `Sem/Frame.lean:233`) and `enterSt` keeps `addrs`
        simp only [Bool.or_eq_true, List.all_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hAF ⊢
        simp [enterSt, hfa]
        exact hAF.2.2.imp_right fun h => ⟨rfl, h⟩
    · exact fun _ _ _ => Equiv.Whole.CallGlue.topFrameEmpty_enterSt {} _ _ _
  · exact memF6_setUsedW _ _
      { inv := ⟨Equiv.Bridge.MemRel.of_memory_stack (s := Equiv.Bridge.VState.push st1.1) rfl hp.rel,
          hp.prov.of_counter (Nat.le_of_lt (Equiv.Ops.next_provenance_toNat_gt _)),
          ⟨hp.vframes.bytes, hp.vframes.disj⟩, ⟨hp.vheap.nonempty, hp.vheap.bytes, hp.vheap.cover⟩,
          hp.wf, hp.heapNotDead, hp.globs, hp.copyStack⟩
        sb := SizeBound.push hMF.sb
        nc := Equiv.Ops.LiveBound.NoCopy.push hMF.nc
        lock := lockF6_callStW hMF.lock
        vab := ⟨hMF.vab.pushFrame.base, hMF.vab.zero⟩
        padG := fun b o hp => by simpa [Mem.pushFrame, Mem.meta?] using hMF.padG b o hp
        addr := AdCarry.pushFrame hMF.addr
        live := fun aid b base hb => by
          simpa [entryV, Mem.pushFrame, Mem.meta?] using liveAid_callSt (dfg := dfg) (args := args) (hMF.live aid b base hb)
        owned := stackOwned_pushFrame hMF.owned
        vcover := vFrameCover_callSt hMF.vcover
        place := hMF.place.of_fixed fun b k' hk' =>
          ⟨k', by simpa [Mem.pushFrame, Mem.meta?] using hk', rfl, id⟩
        glue := ⟨Equiv.Whole.GlueF6NullBlk.nullBlk_pushFrame hMF.glue.1,
          hMF.glue.2.fixedKept hMF.inv.rel.mapped fun b k hk =>
            ⟨k, by simpa [Mem.pushFrame, Mem.meta?] using hk, rfl⟩⟩
        heap := hMF.heap.pushFrame
        stackSz := hMF.stackSz.pushFrame }
  · obtain ⟨h0, -, h1⟩ := hAL
    have hloc : ∀ i v, Maps.lookup i (locals x.st) = some v → ∃ a ∈ args, a.2 = v := by
      intro i v hv
      rw [hxs] at hv
      exact RelF3.lookup_argFrame dfg args i v hv
    refine ⟨⟨⟨fun i v hv p hp => ?_, trivial, fun i v hv aid ha => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      RelF3.stackKept_enterSt _ _ _ _, RelF3.fixedKept_enterSt _ _ _ _,
      calleeKeep6_enterSt, fun aid b base k hb hk => hBK aid b base k hb (by rw [hmeta] at hk; exact hk)⟩
    · obtain ⟨a, ha, rfl⟩ := hloc i v hv; exact h0 a ha p hp
    · obtain ⟨a, ha', rfl⟩ := hloc i v hv
      rcases (h1 a ha' aid ha).2 with ⟨b, r, k, hb, hk, hgk⟩ | ⟨b, r, k, fam, hb, hk, hh, hpd⟩ |
          ⟨le, b, k, h1, h2, h3, h5, h6, h7, h8⟩
      · exact Or.inl ⟨b, r, k, hb, by rw [hmeta]; exact hk, hgk⟩
      · exact Or.inr (Or.inl ⟨b, r, k, fam, hb, by rw [hmeta]; exact hk, hh, hpd⟩)
      · exact Or.inr (Or.inr ⟨le, b, k, h1, h2, by rw [hmeta]; exact h3, h5, h6, h7, h8⟩)
    · exact hLM
    · intro aid b base k hb hk hs
      exact hSL aid b base k hb (by rw [hmeta] at hk; exact hk) hs
    · intro aid b base k fam hb hk hs
      exact hHL aid b base k fam hb (by rw [hmeta] at hk; exact hk) hs
    · intro i v hv hex aid ha hGC
      obtain ⟨b, r, k, hb, hk, hgk⟩ := hGC
      obtain ⟨b', r', k', hb', hk', hl, hh, hpd⟩ :=
        hAO i v hv hex aid ha ⟨b, r, k, hb, by rw [hmeta] at hk; exact hk, hgk⟩
      exact ⟨b', r', k', hb', by rw [hmeta]; exact hk', hl, hh, hpd⟩
    · intro b o hp
      obtain ⟨k, hk, hs⟩ := hPG b o hp
      exact ⟨k, by rw [hmeta]; exact hk, hs⟩
    · refine ⟨fun aid b base k hb hk hs => hAI.1 aid b base k hb ?_ hs, hAI.2⟩
      rw [hmeta] at hk; exact hk
    · exact hMP.of_meta hmeta
  · rintro _ ⟨⟩
    refine ⟨?_, by rw [hx]; rfl, by rw [hx]; rfl, ?_⟩
    · rw [hx, hid]; rfl
    · rw [hxs]; rfl
  · -- No root has a slot at the entry scope (the arguments, `RelInit.entry_block`).
    obtain ⟨b', vb', hb', hvb', -, -, -, -, -, -, -, -, hsc'⟩ := Equiv.Whole.RelInit.entry_block hR hW
    rw [hb] at hb'; cases hb'; rw [hvb] at hvb'; cases hvb'
    rw [hsc] at hsc'
    have e0 : sc0 = dfg.df_args.map some := List.append_cancel_right (Option.some.inj hsc')
    subst e0
    exact RelF4.rootsF4_entry hR
  · exact GlueF4.constGlobals_of_meta hCG hmeta
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨⟩
      exact RelF6Unnamed.UnnamedOk6.of_meta (RelF6Unnamed.UnnamedOk6.of_genv hUO (by rw [hxs]; rfl)) hmeta
    · simpa [enterSt, StG.setMem, StG.setActive, StG.setActs, FVM.HasTicks.tick] using hO

end Entry

section Shape
open Equiv.Whole.CallRetWildF6 (PtrShapeW)
open Equiv.Whole.GlueF6ArgsW (ArgsOKrP6)

/-- **The shape of an argument at `wild := true`** (`CallDefF6.argShape6` at `PtrShapeW true`): one of
`argShape6`'s shapes, or a pointer without provenance. -/
theorem argShape6W {ι : PtrMap} {s : St} {dt : dtyp} {dv : dvalue} {w : Val}
    (hd : Equiv.Corr.tyD5 dt = true) (hV : ValRel ι dt dv w) (hP : PtrShapeW true s dt w) :
    ((((∃ n x, w = .int n x) ∨ ∃ q, w = .ptr (.val q) ∧ (s.mem.meta? q.blk).isSome = true) ∨
      w = .ptr .poison) ∨ Equiv.Sim.L.Val.ptrFreeTop w = true) ∨
      ∃ (a : BitVec 64) (r : Option Ptr) (sl : Bool) (st : Option I2PStamp),
        w = .ptr (.noprov a r sl st) := by
  by_cases hn : ∃ (a : BitVec 64) (r : Option Ptr) (sl : Bool) (st : Option I2PStamp),
      w = .ptr (.noprov a r sl st)
  · exact .inr hn
  · refine .inl (Equiv.Whole.CallDefF6.argShape6 hd hV fun hdt => ?_)
    rcases hP hdt with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd h hn

/-- **`StepF6G` alternative 4's entry check at `wild := true`** (`RelF3.argsOKrP_aggP` at
`GlueF6ArgsW.ArgsOKrP6 · · true`): under empty parameter attributes, every argument of one of
`argShape6W`'s shapes passes. -/
theorem argsOKrP6_aggPW {m : Mem} {pas : List ParamAttrs} {vs : List Val}
    (hp : pas.all (· == {}) = true)
    (hv : ∀ v ∈ vs, ((((∃ w x, v = .int w x) ∨ ∃ p, v = .ptr (.val p) ∧ (m.meta? p.blk).isSome = true) ∨
      v = .ptr .poison) ∨ Equiv.Sim.L.Val.ptrFreeTop v = true) ∨
      ∃ (a : BitVec 64) (r : Option Ptr) (sl : Bool) (st : Option I2PStamp),
        v = .ptr (.noprov a r sl st)) :
    ArgsOKrP6 m (argPairs pas vs) true := by
  rintro ⟨v, a⟩ hm
  have ha0 : a = {} := by
    have := List.of_mem_zip hm
    rcases List.mem_append.1 this.2 with h | h
    · simpa using List.all_eq_true.1 hp a h
    · exact List.eq_of_mem_replicate h
  subst ha0
  rcases hv v (List.of_mem_zip hm).1 with ((h | rfl) | h) | h
  · left
    rcases h with ⟨w, x, rfl⟩ | ⟨p, rfl, hk⟩
    · left; cases x <;> rfl
    · exact ArgOK.forEntry_ptr rfl rfl (PtrArgOK.of_meta hk rfl rfl rfl rfl)
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, h⟩))
  · exact .inr (.inr (.inr ⟨rfl, h⟩))

end Shape

section Steps
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6Lock (Mid6)
open Equiv.Whole.RelF6 (MemF6 InvF6 MidBlockF6)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 OracleFrom6)
open Equiv.Whole.GlueF6Step (StepF6 StepF6Lib R_F6R)
open Equiv.Whole.CallRetWildF6 (CallDef6ResumeW)
open Equiv.Whole.CallDefF6 (noLibHead_call_def6 def_not_decl6)
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **The call of a definition at `wild := true`** (`CallStepF6.CallDef6 … true`;
`CallDefF6.callDef6`'s proof at the full-F6 block invariant). Part (b) is `call_sim6W` (no
`NoNoprov ρ`) and `argsLiveW_of_call`; part (a) is `R_F6_callee_entry6W`; alternative 4's entry
check is `argsOKrP6_aggPW`; part (c) is the premise `hRes : CallDef6ResumeW true`. -/
theorem callDef6W_ofRq {Rq : VPos → List Equiv.Whole.F6.Req6} (hRqS : Equiv.Whole.F6.RqStd Rq)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New] {Bx : VPos → Prop}
    (hRes : CallDef6ResumeW true) :
    CallStepF6.CallDef6 p ws m F genv o true (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hM id dt f args anns obs md rest' hcode hni hf
  open Equiv.Whole.RelF4 Equiv.Sim.Instr Equiv.Whole.Glue Equiv.Whole.GlueF1 in
  open Equiv.Bridge (TyRel) in
  open Equiv.Whole.GlueF3 (PadG) in
  letI : Who := Who.main
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hRf, hbm, hty, hT⟩ := hH'
  obtain ⟨lb, isp, ρ, s, ⟨b, vb, sc0, pre, rest, isr, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, hRt0, hAc0, hLGx, hCG, hUO, hTr⟩, hos⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hrest : rest = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest' :=
    hpcode.symm.trans hcode
  subst hrest
  have hW : Func.wf m cl.fn = .ok () := by
    obtain ⟨d', w', hd', hw', -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hfn
    exact hW
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hw0 := hfacts.insts
  have hCR0 := hCR
  cases hCR0 with
  | @cons _ _ _ _ _ ic isr2 hI _ hCR2 =>
  rw [hins] at hw0
  obtain ⟨-, hw1⟩ := Equiv.Sim.CodeCall.wfList_append hw0
  obtain ⟨hwc, -⟩ := wfList_cons hw1
  have hI0 := hI
  cases hI0 with
  | @call _ _ _ _ _ _ _ c hCRel =>
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  have hci : ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := CallStepF6.callOkD5_of_inF6 hp hdm hmem hci ⟨_, _, _, _, rfl⟩
  -- the call at the masked scope: its arguments mention no dead local (`noDead_of_inF6`)
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hmem
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h
    have h2 := h.1.2 _ hci
    cases hh : args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e)
    · rfl
    · exact absurd (by simp only [Equiv.Corr.instrMentionsD]; rw [Bool.or_eq_true]; exact .inr hh) h2
  have hIm : Equiv.Corr.InstRel m
      (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre)) id
      (.INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs) md (.call c) :=
    .call (callRel_mask hnmD hCRel)
  have hxa : ∀ pa ∈ args, Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) pa.1.2 := by
    intro pa hpa y hy
    have h0 := Equiv.Corr.instr_not_mentions_argv
      (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hmem hci
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    exact Equiv.Corr.not_ident_of_mentionsD (by simpa using h0.2 pa hpa)
  have hpo : ∀ pa ∈ args, Equiv.Corr.opdPtrOkD pa.1 = true := by
    intro pa hpa
    have h := Equiv.Corr.FactsF6.ptrConstOkD_of_inF6 hp hdm
    simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at h
    have h2 := (h vb hmem).1.2 _ hci
    simp only [Equiv.Corr.instrOpdsD, List.mem_map] at h2
    exact h2 _ ⟨pa, hpa, rfl⟩
  -- the arguments are F5's typed atoms (`callOkD5`)
  have hatom : ∀ pa ∈ args, Equiv.Corr.tyD5 pa.1.1 = true ∧
      Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) pa.1.2 = true := by
    intro pa hpa
    have h := List.all_eq_true.1 (Equiv.Whole.InF5Facts.callOkD5_parts hcall).argsOk pa hpa
    obtain ⟨⟨t0, e0⟩, at0⟩ := pa
    simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at h
    exact h.1
  have hgo : ∀ pa ∈ args, Equiv.Sim.InstrF4Mem.GlobalOpd m pa.1.2 := by
    intro pa hpa
    have h := (hatom pa hpa).2
    obtain ⟨⟨t0, e0⟩, at0⟩ := pa
    cases e0
    case EXP_Ident i =>
      cases i
      case ID_Global g =>
        exact Equiv.Sim.TermF4Edge.globalOpd_of_mem hC (by simpa [Equiv.Corr.atomD5] using h)
      all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
    all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
  -- no parameter or return attributes on LLVM2Lean's side (`hA_of_inF6` through `FuncRel`)
  have hMa : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
      fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} := by
    intro g fn hg
    obtain ⟨d', w', hd', -, hR', -⟩ := Equiv.Whole.Scope.of_corrWith hC hg
    obtain ⟨hpa0, hpa1, -⟩ := Equiv.Corr.FactsF6.hA_of_inF6 hp d' (List.mem_of_getElem? hd')
    refine ⟨?_, hR'.retAttrs_empty hpa0⟩
    have h := hR'.paramAttrs_empty hpa1
    rw [List.all_eq_true] at h ⊢
    intro a ha
    simpa using h a ha
  have hIA := Equiv.Whole.EntryF1.attrs_inert hC (Equiv.Whole.RelF6EntryProof.lower_attrs_inert_F6 p hp)
  have hnd : ∀ (d0 : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d0]? = some dc →
      (.EXP_Ident (.ID_Global f) : exp dtyp) ≠
        .EXP_Ident (.ID_Global (.Name (string.ofString dc.name))) := by
    intro d0 dc hd0 heq
    obtain ⟨vd, hvd, hrel⟩ := hC.decl_at hd0
    have hfe : f = vd.dc_name := by
      rw [hrel.1]; injection heq with h; injection h
    have hvm : vd ∈ (Equiv.Corr.lower p).m_declarations := (List.mem_filter.1 hvd).1
    exact def_not_decl6 hp hf (by rw [hfe]; exact List.mem_map.2 ⟨vd, hvm, rfl⟩)
  obtain ⟨sN, g, fng, dvs, vsL, post, hfe, hobs, hcal, hg, hnm, htyr, hnmt, htha, hdvs, hdl, hwl, hfty,
    hpar, hva, hpw, hCF, hVev, hVpost, hLnt, hLt, hpost⟩ :=
    call_sim6W (o := o) hE.toEnvRel
      (Equiv.Sim.CallF6.BlocksMapped.of_memRel hMF.inv.rel) hGL hMF.inv.wf.nonnull hIm hcall hpo hgo
      hwc hMa hnd hni
  injection hfe with hfe; injection hfe with hfe
  subst hfe; subst hobs
  obtain ⟨dfg, wg, fv, hdg, hwg, hFRg, hdgm, hnmg, hfv, hlk, hccv, hpa1, hpa2, hfa, hargl, hb0⟩ :=
    Equiv.Whole.CallGlue.callee_defn hC hT hg (Equiv.Corr.FactsF6.hA_of_inF6 hp)
  obtain ⟨-, -, -, -, -, -, hchk⟩ := Equiv.Whole.CallGlue.callee_of_site hC hT hg hnm (hnm ▸ hfv)
  obtain ⟨-, -, -, -, -, hAR, -, hccs, -⟩ := hCRel
  have hcl_len : c.args.length = args.length := Equiv.Whole.RelF1.argsRel_len hAR
  have hca_len : (Equiv.Sim.Call.callArgs args dvs).length = args.length := by
    simp [Equiv.Sim.Call.callArgs, hdl]
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  obtain ⟨-, -, -, -, -, hWg⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  obtain ⟨bg, hbg⟩ := Equiv.Whole.RelInit.entry_exists hWg
  obtain ⟨b0, hb0'⟩ := hb0 bg hbg
  have hinert : Equiv.Corr.inertAttrsL fng.attrs = true := hIA fng (Array.mem_of_getElem? hg)
  -- (tail-hide): a `tail` call is only in a function without `alloca` (`callOkD5`'s `ANN_tail`)
  have htfe : c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem := by
    intro ht
    have hha : Equiv.Corr.hasAllocaD d = false := htha ht
    have hhl : Equiv.Corr.hasAllocaL cl.fn = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblk⟩ := hRf
      cases h : Equiv.Corr.hasAllocaL cl.fn
      · rfl
      · rw [Equiv.Corr.hasAllocaL_le hblk h] at hha; cases hha
    exact hFL.2.2.2.2.2.2 cl.fn hfn hhl
  have hcb : cl.fn.paramAttrs.all (·.byval.isNone) = true := by
    have h0 := (hMa _ cl.fn hfn).1
    rw [List.all_eq_true] at h0 ⊢
    intro a ha
    have := h0 a ha
    simp only [beq_iff_eq] at this
    subst this; rfl
  -- LLVM2Lean: the call step, `tail` or not, under the oracle `declFix m X`
  have hLc : ∀ X : CallTarget → M LLVM2Lean.IR.Ret, ∃ kL : LLVM2Lean.IR.Ret → St →
      FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St),
      (blockStep (stepI {} m X cl.f cl.fn lb ρ
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2) (.call c))).run o s =
        Equiv.Sim.Call.thenK ((X ⟨.fn g, vsL, c.args.map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), Equiv.Sim.CallF3.PlainVS (o := o) s₂ w → FrameBack s s₂ →
        kL (.ret w) s₂ = (blockStep (instsB {} m X cl.f cl.fn lb b.term (ρ.push w) isr2)).run o s₂ := by
    intro X
    by_cases ht : c.tail = .tail
    · obtain ⟨kL, h1, h2⟩ := hLt ht {} X cl.f cl.fn lb
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2) hcb
      have hte := htfe ht
      rw [Equiv.Whole.CallGlue.hide_of_topFrameEmpty hte] at h1
      refine ⟨kL, h1, fun w s₂ hw hfb => ?_⟩
      obtain ⟨tf, tfs, htf, hte'⟩ := hte
      have ht2 : LLVM2Lean.IR.TopFrameEmpty s₂.mem := ⟨tf, tfs, hfb.2.2.2.trans htf, hte'⟩
      have h3 := h2 w s₂
      rw [Equiv.Whole.CallGlue.hide_of_topFrameEmpty ht2] at h3
      exact h3 hw
    · obtain ⟨kL, h1, h2⟩ := hLnt ht {} X cl.f cl.fn lb
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2)
      exact ⟨kL, h1, fun w s₂ hw _ => h2 w s₂ hw⟩
  have hfv' : Maps.lookup (Name sN) (globals st) = some fv := by
    show RM.find _ (globals st) = _
    rw [hgst, ← hnm]; exact hfv
  -- the run machine's call step
  have hstep : Equiv.Whole.RunHypF3.VStep (Equiv.Corr.lower p) F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ := by
    refine Equiv.Whole.RunHypF3.VStep.call x.top _ rest' x.callers x.st st x.log dt (anns_cconv anns) fv
      (Equiv.Sim.Call.callArgs args dvs) post dfg b0 hcode rfl ?_ hlk hdgm ?_ hb0'
    · intro T O r hr k
      rw [hpst]
      exact hVev r x.top.va k st fv rfl hgst hfv'
    · rw [hpst, hnmg]
      show RM.find _ (globals st) = _
      rw [hgst]; exact hfv
  -- the call pin: `call_sim6`'s `hdvs`, `hnm`/`hnmg`, `hpst` and `hpost`
  have hpin : Equiv.Whole.RunHypF3.CallPin (Equiv.Corr.lower p) F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ := by
    intro i' c' hc' _
    rw [hcode] at hc'; cases hc'
    refine ⟨id, dt, args, anns, [], md, dvs, dfg, b0, ?_, hdgm, hb0', ?_, ?_⟩
    · rw [hnmg, hnm]
    · rw [hpst]; exact Equiv.Whole.WalkCallF5.forall2_evalTo_args5 (by rw [hgst]; exact hdvs)
    · rw [hpst, hpost]
  have hS6 : VStep6 (Equiv.Corr.lower p) F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ :=
    ⟨.inl ⟨hstep, noLibHead_call_def6 hp hcode hni hf, hpin⟩, by rw [hpst]; rfl⟩
  -- the call step reads no answer: its head is not `malloc` (`hni`)
  have hRq : Rq x = [] := by
    have hm : Equiv.Whole.GlueF4.headMalloc x = none := by
      unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode]
      split
      · rename_i heq
        simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Call.injEq] at heq
        obtain ⟨⟨⟨-, ⟨-, rfl⟩, -⟩, -⟩, -⟩ := heq
        simp [Equiv.Whole.GlueF4.isMallocExp, hni]
      · rfl
    rw [hRqS x hm]
    unfold Rq6; rw [hcode]; simp [hm]
  refine .inl (.inr (.inr (.inr (.inl ⟨dt, anns_cconv anns, fv, Equiv.Sim.Call.callArgs args dvs,
    fun y => ITree.bind (post y) (fun _ => ITree.bind (denote_code rest' cv.va)
      (fun _ => denote_terminator vb.blk_term)),
    st, dfg, b0, g, fng, vsL, c.args.map (·.ty), s, μ,
    fun X => Classical.choose (hLc (Equiv.Whole.GlueF4.declFix m X)), ?_, hlk, hchk, ?_, hpa1, hpa2,
    hfa, ?_, hb0', hg, ?_, ?_, ?_, ?_, ?_, Equiv.Bridge.MemMap.Le.refl μ, _, VSteps6.step hS6 (.refl _),
    by simp, Equiv.Whole.RunHypF3.LogExt.refl _, ?_, ?_⟩))))
  · -- Vellvm up to the call event
    intro T O r hr k
    refine (hV r hr k).trans ?_
    rw [bind_bind, denote_code_cons, bind_bind]
    refine (hVev r cv.va _ st fv rfl hgst hfv').trans ?_
    simp only [bind_bind]
    exact TauTo.refl _
  · rw [hccs]; exact hccv
  · rw [hargl, hfty, hpar, List.length_map, hcl_len, hca_len]
  · -- `entryOKr`: inert attributes, the arity, no varargs
    have hsp := Equiv.Corr.inertAttrsL.meet_speculatable hinert
    have hlen : vsL.length = fng.ty.params.length := by rw [hwl, hfty, hpar, List.length_map]
    simp [entryOKr, FnAttrs.unchecked, hsp, hlen, hfty ▸ hva]
  · exact Equiv.Whole.RelF3.rootsNeeded_F3 fng vsL hinert (hMa g fng hg).1
  · -- `argsOKr`: every argument is an integer, a pointer, a poison pointer or pointer-free at its top
    refine argsOKrP6_aggPW (hMa g fng hg).1 (fun v hv => ?_)
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    have hjc : j < c.args.length := hwl ▸ hj
    have hja : j < args.length := hcl_len ▸ hjc
    have hjd : j < dvs.length := hdl ▸ hja
    obtain ⟨-, hV', -, -, -, hP, -⟩ := hpw j args[j] c.args[j] dvs[j] v (List.getElem?_eq_getElem hja)
      (List.getElem?_eq_getElem hjc) (List.getElem?_eq_getElem hjd) (hjv ▸ List.getElem?_eq_getElem hj)
    exact argShape6W (hatom _ (List.getElem_mem hja)).1 hV' hP
  · refine NorecOK.of_module ?_ hFL.2.2.2.2.1
    rw [List.all_eq_true]
    intro fn hfn
    simp [Equiv.Corr.inertAttrsL.norecurse (hIA fn (by simpa using hfn))]
  · intro X
    rw [hrun]
    exact (Classical.choose_spec (hLc (Equiv.Whole.GlueF4.declFix m X))).1
  · -- the callee's entry: part (a), `CalleeEntry6`, at `μ`; the arguments' liveness from their
    -- sources (`CallArgsF6.argsLive6_of_call`) and the caller's `LiveF6`
    have hAL := argsLiveW_of_call hInv.1 (by rw [hpst]) hdl (by rw [hwl])
      hcl_len hxa (fun j pa a dv w h1 h2 h3 h4 => (hpw j pa a dv w h1 h2 h3 h4).2.2.2.2.2.2)
    have hArgs : Equiv.Whole.RelEntry.ArgsRel μ.ι (Equiv.Sim.Call.callArgs args dvs) fng.ty.params vsL := by
      refine ⟨by rw [hca_len, hwl, hcl_len], by rw [hwl, hfty, hpar, List.length_map], ?_⟩
      intro j a t v ha ht hv
      simp only [Equiv.Sim.Call.callArgs] at ha
      obtain ⟨ha1, ha2⟩ := List.getElem?_zip_eq_some.1 ha
      rw [List.getElem?_map] at ha1
      obtain ⟨pa, hpa, hpe⟩ := Option.map_eq_some_iff.1 ha1
      rw [hfty, hpar, List.getElem?_map] at ht
      obtain ⟨a', ha', hae⟩ := Option.map_eq_some_iff.1 ht
      have := (hpw j pa a' a.2 v hpa ha' ha2 hv); replace this := And.intro this.1 this.2.1
      rw [← hpe, ← hae]; exact this
    -- the arguments' pointer leaves are paired (`wildPairV_of_arg`, at the caller's `EnvRel6 true`)
    have hWPa : ∀ (j : Nat) (a : dtyp × dvalue) (v : Val), (Equiv.Sim.Call.callArgs args dvs)[j]? = some a →
        vsL[j]? = some v → WildPairsF6.WildPairV a.2 v := by
      intro j a v ha hv
      simp only [Equiv.Sim.Call.callArgs] at ha
      obtain ⟨ha1, ha2⟩ := List.getElem?_zip_eq_some.1 ha
      rw [List.getElem?_map] at ha1
      obtain ⟨pa, hpa, -⟩ := Option.map_eq_some_iff.1 ha1
      have hj : j < c.args.length := by
        have := (List.getElem?_eq_some_iff.1 hv).1; rw [hwl] at this; exact this
      obtain ⟨-, hvr, hO, -, hev, -, hsrc⟩ :=
        hpw j pa c.args[j] a.2 v hpa (List.getElem?_eq_getElem hj) ha2 hv
      exact wildPairV_of_arg (o := o) hE hO hev hvr hsrc
    have hLGq : GlueF4.logG (Equiv.Corr.lower p) ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ = GlueF4.logG (Equiv.Corr.lower p) x := by
      funext aid; simp only [GlueF4.logG, GlueF4.globalLogE, hpst]; rfl
    obtain ⟨hLG0, hMLG0⟩ := hLGx x rfl
    have hlg := Equiv.Whole.RelF3.callArgs_index (cas := c.args) (ws := vsL)
      (fun _ dv _ => ∀ aid ∈ RelF3.dvAids dv, (GlueF4.logG (Equiv.Corr.lower p) x aid).isSome = true)
      hdl (by rw [hwl]) hcl_len (fun j pa a dv w h1 h2 h3 h4 => by
        obtain ⟨-, hV', -, hv', -, -, hS'⟩ := hpw j pa a dv w h1 h2 h3 h4
        have hpm := List.mem_of_getElem? h1
        refine Equiv.Whole.WalkCallF5.argLogG5_of_src (ex := Equiv.Corr.argvOf d) (genv := genv)
          (mem := s.mem) (ρ := ρ) hLG0 (by rw [hpst]; exact hgst) (fun g' hg' => ?_) (fun y hy => ?_)
          (by rw [hpst]; exact hv') (by rw [hpst]; exact hS') hV'
        · have ht := (hatom pa hpm).2
          rw [hg'] at ht
          have hgm : g' ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p) := by
            simpa [Equiv.Corr.atomD5] using ht
          obtain ⟨pv, hlk', -⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL hgm
          exact ⟨hgm, pv, hlk'⟩
        · have h0 := Equiv.Corr.instr_not_mentions_argv
            (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hmem hci
          simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
          simpa using h0.2 pa hpm)
    have hO : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o
        ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
          ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
          callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ (FVM.HasTicks.tick s .int) := by
      have h := Equiv.Whole.F6.oracleFrom6_step hTr hS6
      rwa [hRq, List.length_nil, Nat.add_zero] at h
    -- `ArgvOnly4` at the callee's entry: its locals are the arguments
    have hAO : ArgvOnly4 μ (Equiv.Corr.argvOf dfg)
        ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ s.mem := by
      intro i v hv _ aid hai hgc
      obtain ⟨a, ha, rfl⟩ := Equiv.Whole.RelF3.lookup_argFrame dfg _ i v hv
      exact (hAL.2.2 a ha aid hai).1 hgc
    -- `LocalsInLogG` at the callee's entry: its locals are the arguments (`argLogG5_of_src`)
    have hLG1 : LocalsInLogG (Equiv.Corr.lower p)
        ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ (Equiv.Corr.argvOf dfg) := by
      intro i v hv _ aid hai
      rw [hLGq]
      obtain ⟨a, ha, rfl⟩ := Equiv.Whole.RelF3.lookup_argFrame dfg _ i v hv
      obtain ⟨pa, -, w, h⟩ := hlg.1 a ha
      exact h aid hai
    -- `MemInLogG` at the callee's entry: `callSt` keeps Vellvm's byte map and the log
    have hMLG1 : GlueF4.MemInLogG (Equiv.Corr.lower p)
        ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ := by
      intro a mb aid0 hr h0 aid ha
      rw [hLGq] at h0 ⊢
      exact hMLG0 a mb aid0 (by rw [hpst]; exact hr) h0 aid ha
    obtain ⟨n, hn⟩ := R_F6_callee_entry6W (Equiv.Corr.lower p) ws m F genv o μ hC hT hg hdg hb0' dt (hfty ▸ htyr) _ vsL
      hArgs hWPa st hgst s hFL.2.2.2.2.1 hMF hinert hFL.2.2.2.2.2.1 (globalsInv_of_globalsLive4 hC hGL)
      (globalsLogInv_of_fixedKept hInv.2.2.1 hGLog) hLib
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩
      rfl rfl hInv.1.1.2.2.2 hAL hInv.1.2.1 hInv.1.2.2.1 hAO hInv.1.2.2.2.2.1 hInv.1.2.2.2.2.2.1 hGL hPd
      hLG1 hMLG1 hCG (by have h := hUO x rfl; rw [hpst] at h; exact h) hAc0 hInv.2.2.2.2
      (Equiv.Whole.MemPtrsF6Defs.MemPtrsLive6.congr (x := x) (by rw [hpst]; rfl) rfl hInv.1.2.2.2.2.2.2) hO hos
    exact ⟨n, hn, Equiv.Whole.F6Mutations.Reach6.steps hR (VSteps6.step hS6 (.refl _))⟩
  · -- part (c), the resume after the callee's `ret` (`CallDefF6Ret.CallDef6Resume`):
    -- `call_step5_def_gen`'s resume at F6, with `InvF6`, `RootsF4`, `LocalsInLogG` and the result's
    -- `PlainVS` from (c)
    intro μ' v wr st2 fm s2 y hle hv hwk hSy hcy hcy0 hterm hfs hls hgl hfb hAF2 hMF2 hSK hFK hKp hlx hLM2 hSL2 hAI2 hKV2
    obtain ⟨ytop, ycs, yst, ylog⟩ := y
    simp only at hcy hcy0 hterm hlx hLM2 hSL2 hAI2
    subst hcy
    have hret : Equiv.Whole.RunHypF3.VStep (Equiv.Corr.lower p) F
        ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩
        ⟨{ x.top with code := rest' }, x.callers,
          Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩ := by
      refine Equiv.Whole.RunHypF3.VStep.ret ytop ⟨{ x.top with code := rest' }, post, st⟩ x.callers yst st2
        _ ylog v fm hcy0 hterm hfs ?_
      intro T O r hr k
      exact hVpost r k _ v
    have hfuel' : Equiv.Whole.RelF1.nCalls rest' < cl.fuel := by
      have hfn := Equiv.Whole.RelF1.nCalls_call [] rest' id dt (EXP_Ident (ID_Global (Name sN))) args anns [] md
      simp only [List.nil_append] at hfn
      omega
    have hgy : yst.2.2 = st.2.2 := GlueF4.VSteps4.genv_eq hSy.vsteps4
    have hS6' : VStep6 (Equiv.Corr.lower p) F
        ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩
        ⟨{ x.top with code := rest' }, x.callers,
          Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩ := by
      refine ⟨.inl ⟨hret, fun i c hc => ?_, fun i c hc _ => ?_⟩, by cases id <;> exact hgl.trans hgy.symm⟩
      · simp only at hc; rw [hcy0] at hc; cases hc
      · simp only at hc; rw [hcy0] at hc; cases hc
    -- (c)'s premises: the malloc-root one from `root_shape` (a defined callee is no `malloc`)
    have hmr : ∀ x', id = .IId x' → x' ∉ Equiv.Corr.mallocRootsD d := by
      intro x' hid hx'
      subst hid
      rcases Equiv.Whole.RootsF4Walk.root_shape hRf hmem hci hx' with
        ⟨dt0, f0, args0, anns0, obs0, heq, hf0⟩ | ⟨fm0, c0, t1, a1, t2, b2, heq⟩
      · injection heq with h1 h2; injection h1 with h1 h3; injection h3 with h3; injection h3 with h3
        rw [h3, hf0] at hni
        exact absurd hni (by decide +kernel)
      · cases heq
    have hlen : (sc0 ++ Equiv.Corr.codeSlots pre).length = ρ.size := by
      have := hE.toEnvRel.1; simpa using this
    have hRes' := hRes (Equiv.Corr.lower p) F o μ μ' d x
      ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩
      ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩
      cl ρ s s2 sc0 pre rest' id dt v wr st2 fm hInv hFL.1 (by rw [hpst]; exact hRt0) hlen hmr
      (hLGx x rfl).1 hMF.inv.wf.nonnull hle hv hterm (by rw [hpst]; exact hgl) hfb hSK hFK hKp hlx
      hLM2 hSL2 hAI2 hKV2.1 hMF2.padG hKV2.2.2.1 hwk.toRetValOk6
      hKp.1.2.2 hKV2.2.2.2.2 (by rw [hpst])
    obtain ⟨hInv2, hRt2, hLG2, hpl⟩ := hRes'
    have hx : ∀ x', id = .IId x' → x' ∉ (sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id := by
      intro x' hid
      subst hid
      have hNall := Equiv.Whole.Scope.scope_nodup hRf hW hsc
      rw [hcode0] at hNall
      have h := hNall
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at h ⊢
      exact Equiv.Whole.RelF1.nodup_mid_notMem (by simpa [Equiv.Corr.slotOf, List.append_assoc] using h)
    refine ⟨_, hS6', rfl, Equiv.Whole.RunHypF3.LogExt.refl _, Equiv.Whole.RelF1.nCalls rest', hfuel',
      ⟨⟨?_, d, w, hH, globalsInv_mono hle hG, GlueF4.globalsLogInv_mono hle hGLog, hLib, Or.inr ?_⟩,
        Equiv.Whole.F6Mutations.Reach6.steps hR
          (Equiv.Whole.F6Mutations.vsteps6_trans (VSteps6.step hS6 hSy) (VSteps6.step hS6' (.refl _)))⟩⟩
    · -- `SegAt` after the resume
      refine ⟨hS.1, hS.2.1, fun r hr k => ?_⟩
      simp only [bind_bind]
      rw [hpt, ← hS.2.1]
      exact hVpost r _ _ v
    refine ⟨lb, isp ++ [.call c], ρ.push wr, s2, ⟨b, vb, sc0,
      pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name sN))) args anns []), md)],
      rest', isr2, Equiv.Sim.Call.callWrite id v (retSt st st2 fm),
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, ?_, ?_,
      Equiv.Whole.RelF3.framesF3_resume hFL hfb hAF2, ?_,
      globalsLive4_resume hGL hle hFK hKp.1.2.1 hKp.1.1, hKp.1.1.trans hAd, hle.pad.trans hPd, hInv2,
      fun X => ?_, Nat.le_refl _, ?_, ?_, Equiv.Whole.RelF6.ActsF6.resume hAc0 hfb.2.1 hFK, ?_, ?_, ?_⟩,
      hKp.2 hos⟩
    · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR2
    · -- `EnvRel6 true` grows by the result: `EnvRel` at `μ'.ι` (the pairing clause does not read `ι`)
      have hE' : WildPairsF6.EnvRel6 true μ'.ι _ _ _ _ := ⟨Equiv.Whole.RelF3.envRel_mono hle.ι hE.1, hE.2⟩
      rw [Equiv.Whole.RelF1.locals_callWrite, locals_retSt]
      cases id with
      | IId x' =>
        -- the returned pair `(v, wr)` meets `WildPairV`: `StepF6`'s `wOk` at `true` is
        -- `RetValOk6V v wr true`, which is `WildPairV v wr`
        have hWPr : WildPairsF6.WildPairV v wr := hwk
        have := WildPairsF6.EnvRel6.mask (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
          (WildPairsF6.EnvRel6.push hE' (not_mem_maskSc (hx x' rfl)) htyr hv (fun _ => hWPr))
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy] using this
      | IVoid n =>
        have := WildPairsF6.EnvRel6.push_none (ι := μ'.ι) (t := c.fty.ret) (w := wr) hE'
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc] using this
    · intro T O r hr k
      simp only [bind_bind]
      exact hVpost r _ _ v
    · exact (Equiv.Whole.RelF1.framesV_resume (s0 := cv.s0) (st1 := st) ⟨hFV0, hgst, hgs0⟩ hgl id v).1
    · cases id <;> exact hMF2
    · exact (Classical.choose_spec (hLc (GlueF4.declFix m X))).2 wr s2 hpl hfb
    · intro x2 hx2
      cases hx2
      exact ⟨hpc, rfl, hpt, rfl⟩
    · have e : sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name sN))) args anns []), md)]) =
          (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id] := by
        simp [Equiv.Corr.codeSlots]
      rw [e]
      exact hRt2
    · -- `LocalsInLogG` from (c); `MemInLogG` after the resume as at F5 (`HeapRetLog4`'s `RetMemInLogG`)
      intro x2 hx2; cases hx2
      refine ⟨hLG2, ?_⟩
      have hKV := hKV2.1.2.1 v st2 hterm
      have hgl2 : globals (Equiv.Sim.Call.callWrite id v (retSt st st2 fm)) = globals st2 := by
        cases id <;> rfl
      intro a mb aid0 hr h0 aid ha
      have hr' : read_byte_raw_mem st2.1.state_memory_stack.Memory_stack_memory a =
          some (mb, some aid0) := by
        have hm2 : (Equiv.Sim.Call.callWrite id v (retSt st st2 fm)).1 = (retSt st st2 fm).1 := by
          cases id <;> rfl
        rw [hm2] at hr
        simp only [retSt] at hr
        rw [Equiv.Bridge.read_free_frame_memory] at hr
        split at hr
        · cases hr
        · exact hr
      simp only [GlueF4.logG, GlueF4.globalLogE, hgl2] at h0 ⊢
      exact hKV a mb aid0 hr' h0 aid ha
    · -- `ConstGlobals` after the resume: `HeapRetLog4`'s `RetConstGlobals`
      have hCG2 := hKV2.1.2.2.1 v st2 hterm
      have hg2 : globals st2 = genv := by
        have e : globals st2 = globals st := hgl
        rw [e, hgst]
      rw [hg2] at hCG2
      exact hCG2
    · -- the oracle after the resume: `RetK6`'s `OracleFrom6` at `y`, whose `ret` reads nothing
      have hRqy : Rq ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩ = [] := by
        have hm : Equiv.Whole.GlueF4.headMalloc
            ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩ = none := by
          unfold Equiv.Whole.GlueF4.headMalloc; simp only; rw [hcy0]
        rw [hRqS _ hm]
        unfold Rq6; simp only; rw [hcy0]; simp [hm]
      refine ⟨?_, ?_⟩
      · -- `UnnamedOk6` after the resume: `RetK6`'s `RetUnnamed6` at `y`'s `ret`
        rintro _ ⟨⟩
        refine RelF6Unnamed.UnnamedOk6.of_genv (hKV2.2.2.2.1 v st2 hterm) ?_
        cases id <;> rfl
      · have h := Equiv.Whole.F6.oracleFrom6_step hKV2.2.1 hS6'
        rwa [hRqy, List.length_nil, Nat.add_zero] at h


/-- **`callDef6W_ofRq` at `Rq6`** (`F6.rqStd_rq6`): `CallStepF6.CallDef6 … true` at the default request
map, the statement `CallStepWildF6.callDef6W` consumes. -/
theorem callDef6W_of (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hRes : CallDef6ResumeW true) :
    CallStepF6.CallDef6 p ws m F genv o true :=
  callDef6W_ofRq p ws m F genv o Equiv.Whole.F6.rqStd_rq6 hC hp hRes

end Steps

end Equiv.Whole.CallDefWildF6
