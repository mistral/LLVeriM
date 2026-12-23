import Equiv.Sim.CallF4Post
import Equiv.Sim.OpdF5
import Equiv.Whole.LiveBridgeF3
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
set_option autoImplicit false

/-! # A direct call of a defined function, F5 (`call_sim5`)

`CallF4.call_sim4_post` with F5's arguments and result (`Corr.callOkD5`). F4's call takes
`tatomD4` arguments and a `tyD3` result, and reads arguments with `LocalsLive4.atomVal4`, which has
no floating-point literal; so a call with a `float`/`double` argument (a value or a literal) or a
`float`/`double` result cannot use `call_sim4`. Here:

* an argument is a typed F5 atom (`Corr.tatomD5`: `tyD5` type, `atomD5` operand) that passes
  `opdPtrOkD`, read on Vellvm's side by `OpdF5.atomVal5`: `@g` from the
  global environment, floating-point literals by `denote_float_syntax_as_float`, aggregate literals
  of F5 atoms;
* the result type is `tyD5` (`callOkD5`'s `IId` arm);
* each argument comes with its source (`ArgSrc5`): `ArgSrc4`'s first two cases (a caller's local,
  a pointer of `AddrCase4`), and, replacing `ArgSrc4`'s "F2 atom", a pointer-free constant: its type
  is `ptrFreeD` (integers, `float`/`double`, and aggregates and integer vectors of them, the only
  constants `opdPtrOkD` admits off `ptr`), its Vellvm value has no pointer leaf and its LLVM2Lean
  value no provenance-free pointer. That is what `ArgSrc4`'s consumers read off an F2 atom
  (`RelF4.argLive4_of_src`, `RelF4.argLogG_of_src`, through `RelF3Lock.plain_of_tyD2`).

Everything else (`CallF4.CallF4`, `PlainVS`, `PtrShape`, the LLVM2Lean side around the callee's run,
the named continuation `callPost`) is `call_sim4_post`'s. The consumer is `WalkCallF5`.

Status: proved. `arg_sim5` is `CallF4.arg_sim4`'s
proof: the `ptr` case through `InstrF4Mem.addr_opd4` and `OpdF5.atomVal5_of_atomVal4`, a local
through `EnvRel`, and a pointer-free constant through `OpdF5.const_sim5`, with no pointer leaf
(`InstrF3.noPtr_of_valRel`, hence `dvPtrs dv = []`); the empty checks of a `float`/`double` value
pass by `checkAttrs_empty_tyD5`. `call_sim5` is `CallF4Post.call_sim4_post`'s proof with `args_sim5`
and `VRun_call_to_event5`.
Duplication: `checkAttrs_empty_tyD5` is `CallF3.checkAttrs_empty_tyD3` plus the floating-point
arms; the other proofs are `CallF4`'s and `CallF4Post`'s with `atomVal5`/`VRun_atom5`/`const_sim5`.
-/

namespace Equiv.Sim.CallF5

/-- **Where an F5 argument comes from**: a local of the caller (whose LLVM2Lean value is in `ρ`), a
pointer of `AddrCase4` (poison, the null block, or a live stack, heap or global pointer), or a
pointer-free constant (`ptrFreeD`, no Vellvm pointer leaf, no provenance-free LLVM2Lean pointer).
`CallF4.ArgSrc4` with its third case (an F2 atom) widened to F5's pointer-free constants. -/
def ArgSrc5 (μ : MemMap) (mem : LLVM2Lean.IR.Mem) (l : local_env) (ρ : Env) (dt : dtyp)
    (e : exp dtyp) (dv : dvalue) (w : Val) : Prop :=
  (∃ i, e = .EXP_Ident (.ID_Local i) ∧ Maps.lookup i l = some dv ∧ w ∈ ρ.toList) ∨
  (∃ q, w = .ptr q ∧ AddrCase4 μ mem dv q ∧
    ∀ addr aid, dv = Equiv.Ops.vptr (addr, some [aid]) →
      Equiv.Sim.LocalsLive4.GlobalPtr μ mem (addr, some [aid])) ∨
  (Equiv.Corr.ptrFreeD dt = true ∧ Equiv.Whole.RelF3.dvPtrs dv = [] ∧
    Equiv.Whole.RelF3.valNoprov w = false)

section Args
variable [Who] {o : Orc}

/-- `CallF3.checkAttrs_empty_tyD3` at F5's register types: `float`/`double` values are
LLVM2Lean integers of 32/64 bits (`ValRel.float`/`.double`), and their poison is an integer
poison. -/
theorem checkAttrs_empty_tyD5 {ι : PtrMap} {dt : dtyp} {v : dvalue} {w : Val}
    (h : ValRel ι dt v w) (hd : Equiv.Corr.tyD5 dt = true) (hp : dt ≠ .DTYPE_Base .DTYPE_Pointer)
    (what : String) :
    (LLVM2Lean.IR.checkAttrs what {} w : M Val) = pure w := by
  cases h with
  | int sz x => exact Equiv.Sim.Term.checkAttrs_empty_int _ _ _
  | float f => exact Equiv.Sim.Term.checkAttrs_empty_int _ _ _
  | double f => exact Equiv.Sim.Term.checkAttrs_empty_int _ _ _
  | struct => exact Equiv.Sim.InstrF2.checkAttrs_empty_agg _ _
  | arr => exact Equiv.Sim.InstrF2.checkAttrs_empty_agg _ _
  | ptr => exact absurd rfl hp
  | none => simp [Equiv.Corr.tyD5] at hd
  | vec n de t vs ws ht hl he =>
    obtain ⟨sz, rfl⟩ : ∃ sz, de = .DTYPE_Base (.DTYPE_I sz) := by
      revert hd; cases de <;> simp [Equiv.Corr.tyD5]
      rename_i b; cases b <;> simp <;> rfl
    apply Equiv.Sim.InstrF2.checkAttrs_empty_vec
    intro w hw
    exact Equiv.Sim.InstrF2.eltsInt he w hw
  | poison dt t ht =>
    cases dt with
    | DTYPE_Base b =>
      cases b with
      | DTYPE_I sz =>
        simp [Equiv.Bridge.toTy?] at ht; subst ht
        exact Equiv.Sim.Term.checkAttrs_empty_int _ _ _
      | DTYPE_Pointer => exact absurd rfl hp
      | DTYPE_FP v =>
        cases v <;> simp [Equiv.Corr.tyD5] at hd <;>
        · simp [Equiv.Bridge.toTy?] at ht; obtain ⟨a, -, rfl⟩ := ht
          rw [Val.poisonOf, Val.fill]
          exact Equiv.Sim.Term.checkAttrs_empty_int _ _ _
      | _ => simp [Equiv.Corr.tyD5] at hd
    | DTYPE_Array b n de =>
      cases b
      · simp [Equiv.Bridge.toTy?] at ht; obtain ⟨t', -, rfl⟩ := ht
        exact Equiv.Sim.InstrF2.checkAttrs_empty_agg _ _
      · obtain ⟨sz, rfl⟩ : ∃ sz, de = .DTYPE_Base (.DTYPE_I sz) := by
          revert hd; cases de <;> simp [Equiv.Corr.tyD5]
          rename_i b; cases b <;> simp <;> rfl
        simp [Equiv.Bridge.toTy?] at ht; subst ht
        apply Equiv.Sim.InstrF2.checkAttrs_empty_vec
        intro w hw
        simp [Val.fill] at hw
        exact ⟨_, _, hw.2⟩
    | DTYPE_Struct pk dts =>
      simp [Equiv.Bridge.toTy?] at ht; obtain ⟨t', -, rfl⟩ := ht
      exact Equiv.Sim.InstrF2.checkAttrs_empty_agg _ _

/-- **One argument of an F5 call** (`CallF4.arg_sim4` at `tatomD5`/`atomVal5`): the values are
related, LLVM2Lean's evaluates (`EvalsTo`; `@g` reads the address table) and its empty checks pass at
`s`. -/
theorem arg_sim5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {ex : Option local_id} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hL : LocalsLive4 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (hwf : 0 < s.mem.blocks.size)
    {dt : dtyp} {e : exp dtyp} {a : LLVM2Lean.IR.Arg}
    (hty : TyRel dt a.ty) (hO : Equiv.Corr.OpdRel m sc dt e a.val)
    (hF : Equiv.Corr.tatomD5 gl (dt, e) = true) (hpo : Equiv.Corr.opdPtrOkD (dt, e) = true)
    (hgo : GlobalOpd m e) (hxa : NotArgv ex e)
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
    obtain ⟨dv, w, hv, he, hcase, -⟩ := Equiv.Sim.InstrF4Mem.addr_opd4 o hE hO
      (Equiv.Sim.CallF4.atomD4_of_ptrOpd hO) hL hxa hG hgo hc
    have hsrc : ArgSrc5 μ s.mem l ρ (.DTYPE_Base .DTYPE_Pointer) e dv (.ptr w) := by
      cases hO with
      | loc hx =>
        rename_i x lvl
        obtain ⟨dv', w', t', hl, hρ, -⟩ := hE.2.2 lvl x hx
        have hw : w' = .ptr w :=
          Equiv.Sim.CallF4.evalsTo_inj (EvalsTo.of_pure (o := o) (s := s) (LLVM2Lean.IR.Opd.eval_loc hρ)) he
        subst hw
        refine .inl ⟨x, rfl, ?_, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hρ)⟩
        simpa [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal] using hv
      | const hK =>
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

/-- **Call arguments, F5** (`CallF4.args_sim4` at `tatomD5`/`atomVal5`). -/
theorem args_sim5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {ex : Option local_id} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hL : LocalsLive4 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (hwf : 0 < s.mem.blocks.size) :
    ∀ {cps : List LLVM2Lean.IR.ParamAttrs} {args : List ((dtyp × exp dtyp) × List param_attr)}
      {as : List LLVM2Lean.IR.Arg},
    Equiv.Corr.ArgsRel m sc cps args as →
    args.all (fun p => Equiv.Corr.tatomD5 gl p.1 && Equiv.Corr.opdPtrOkD p.1) = true →
    (∀ p ∈ args, GlobalOpd m p.1.2) →
    (∀ p ∈ args, NotArgv ex p.1.2) →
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
  | _, _, _, @Equiv.Corr.ArgsRel.cons _ _ _ dt e pas a rest as _ _ hty ho hr, hF, hgo, hxa, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at hF
    obtain ⟨⟨hd, hk⟩, hF'⟩ := hF
    obtain ⟨dv, w, hv, he, hrel, hpl, hsh, hsrc⟩ := arg_sim5 (o := o) hE hL hG hwf hty ho hd hk
      (hgo _ List.mem_cons_self) (hxa _ List.mem_cons_self) (hc a (by simp))
    obtain ⟨dvs, ws, hvs, hl1, hl2, hp⟩ :=
      args_sim5 hE hL hG hwf hr (by simpa using hF') (fun p h => hgo p (List.mem_cons_of_mem _ h))
        (fun p h => hxa p (List.mem_cons_of_mem _ h)) (fun a' h => hc a' (by simp [h]))
    refine ⟨dv :: dvs, w :: ws, by simp [hv, hvs], by simp [hl1], by simp [hl2], ?_⟩
    intro j p a' dv' w' h1 h2 h3 h4
    cases j with
    | zero =>
      simp at h1 h2 h3 h4; subst h1 h2 h3 h4; exact ⟨he, hty, hrel, hpl, ho, hv, hsh, hsrc⟩
    | succ j => simp at h1 h2 h3 h4; exact hp j p a' dv' w' h1 h2 h3 h4

end Args

/-! ## Vellvm's side -/

theorem VRun_call_args5 {R O : Type} (r : Runner R O) (msg : string)
    (args : List ((dtyp × exp dtyp) × List param_attr))
    (hpa : args.all (fun p => p.2.isEmpty) = true) (k : List (dtyp × dvalue) → CFGtop R) (st : FusedS)
    (dvs : List dvalue)
    (h : args.mapM (fun p => atomVal5 (locals st) (globals st) (some p.1.1) p.1.2) = some dvs) :
    TauTo (r.run (ITree.bind (denote_call_args args msg) k) st)
      (r.run (k (Equiv.Sim.Call.callArgs args dvs)) st) := by
  induction args generalizing dvs k with
  | nil =>
    simp only [List.mapM_nil] at h
    cases h
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq, bind_ret_l]
    exact .refl _
  | cons a args ih =>
    obtain ⟨⟨t, e⟩, at'⟩ := a
    simp only [List.all_cons, Bool.and_eq_true, List.isEmpty_iff] at hpa
    obtain ⟨rfl, hpa⟩ := hpa
    simp only [List.mapM_cons] at h
    cases hv : atomVal5 (locals st) (globals st) (some t) e with
    | none => rw [hv] at h; cases h
    | some v =>
    rw [hv] at h
    cases hvs : List.mapM (fun p => atomVal5 (locals st) (globals st) (some p.fst.fst) p.fst.snd) args with
    | none => simp only [hvs] at h; cases h
    | some vs =>
    simp only [hvs] at h
    cases h
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind,
      apply_attrs_nil, bind_ret_l] at ih ⊢
    refine (Equiv.Sim.OpdF5.VRun_atom5 r (some t) e _ st v hv).trans ?_
    exact ih hpa _ vs hvs

/-- `CallF4.VRun_call_to_event4` with arguments read by `OpdF5.atomVal5`. -/
theorem VRun_call_to_event5 {R O : Type} (r : Runner R O) (id : instr_id) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = none)
    (hpa : args.all (fun p => p.2.isEmpty) = true) (hfa : ann_fun_attributes anns = [])
    (k : Unit → CFGtop R) (st : FusedS) (dvs : List dvalue) (fv : dvalue)
    (hdvs : args.mapM (fun p => atomVal5 (locals st) (globals st) (some p.1.1) p.1.2) = some dvs)
    (hfv : Maps.lookup (Name s) (globals st) = some fv) :
    TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st)
      (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv (Equiv.Sim.Call.callArgs args dvs)))
        (fun y => ITree.bind (Equiv.Sim.Call.callPost id dt anns md y) k)) st) := by
  simp only [denote_instr, Equiv.Sim.Call.operand_bundles_nil, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, hint,
    Equiv.Sim.Call.denote_exp'_global, Equiv.Sim.Call.call_eq, ITree.bind_eq, bind_bind, bind_ret_l, hfa,
    Equiv.Sim.Call.check_call_return_args]
  refine (VRun_call_args5 r _ args hpa _ st dvs hdvs).trans ?_
  simp only [bind_vis, bind_ret_l]
  refine (r.gread _ _ st fv hfv).trans ?_
  refine .of_eq ?_
  simp only [callPost, hfa, bind_bind]
  congr 2; funext y; congr 1; funext res
  cases res <;> cases id <;> rfl
section CallL
variable [Who] {o : Orc} {cfg : SemCfg} {m : Module}

/-- **A direct call of a defined function, F5** (`CallF4.call_sim4_post` with `callOkD5`):
arguments read by `OpdF5.atomVal5` (floating-point literals, `@g` from Vellvm's global environment
`genv`, related by `GlobalsLive4`), related at `μ.ι`, evaluated on LLVM2Lean's side by `EvalsTo`
with empty checks at the call state (`CallF4.CallF4`), each with its source (`ArgSrc5`); the result
type may be `float`/`double`. The callee is not a declaration (`hnd`) and not one of Vellvm's
intrinsics (`hni`); the continuation is `denote_instr`'s own, `Call.callPost id dt anns md`. -/
theorem call_sim5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {id : instr_id} {dt : dtyp} {fe : exp dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call}
    {names libs : List function_id} {gl : List global_id} {ha : Bool} {s₀ : St}
    {ex : Option local_id} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hE : EnvRel μ.ι sc Γ l ρ) (hL : LocalsLive4 μ s₀.mem ex l ρ) (hG : GlobalsLive4 μ m genv s₀)
    (hwf : 0 < s₀.mem.blocks.size)
    (hI : Equiv.Corr.InstRel m sc id (.INSTR_Call (dt, fe) args anns obs) md (.call c))
    (hF : Equiv.Corr.callOkD5 names libs gl ha id (.INSTR_Call (dt, fe) args anns obs) = true)
    (hpo : ∀ p ∈ args, Equiv.Corr.opdPtrOkD p.1 = true) (hgo : ∀ p ∈ args, GlobalOpd m p.1.2)
    (hxa : ∀ p ∈ args, NotArgv ex p.1.2)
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
  obtain ⟨dvs, ws, hvs, hl1, hl2, hp⟩ := args_sim5 (o := o) hE hL hG hwf hA hFt hgo hxa hc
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
    exact VRun_call_to_event5 r id dt s args anns md va hint hpa hfa k st dvs fv hvs hfv
  · intro R O r k st v
    exact Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv k st v
  · intro htl cfg call f caller lb k
    exact Equiv.Sim.CallF4.blockStep_call4 (cfg := cfg) (call := call) (f := f) (caller := caller) (lb := lb) (k := k)
      hCF htl hmt
  · intro htl cfg call f caller lb k hcb
    exact Equiv.Sim.CallF4.blockStep_call4_tail (cfg := cfg) (call := call) (f := f) (caller := caller) (lb := lb)
      (k := k) hCF htl hcb


end CallL

end Equiv.Sim.CallF5
