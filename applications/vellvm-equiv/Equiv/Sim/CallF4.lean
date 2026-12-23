import Equiv.Sim.CallF3
import Equiv.Sim.InstrF4Mem
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3
open Equiv.Sim.CallF3 (PlainVS plainVS_ptr plainVS_poison plainVS_of_plainV plainVS_of_checkAttrs
  checkAttrs_empty_tyD3 PtrShape beginCall3 run_resumeI3_ret anns_tail_of_D3)
open Equiv.Sim.InstrF4Mem (EvalsTo AddrCase4 LivePtrB GlobalOpd VRun_atom4)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 atomVal4 isGlobalD)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L Equiv.Sim.Call
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! # A direct call of a defined function, F4 (`call_sim4`)

`CallF3.call_sim3` with F4's arguments (`callOkD4`):

* an argument is a typed atom of F4 (`Corr.tatomD4`) that passes `opdPtrOkD` (`ptrConstOkD`): a
  `ptr` operand (a local, `null`, `poison`/`undef`, or a global's address `@g`, read by
  `InstrF4Mem.addr_opd4` through `GlobalsLive4`), a local, or a pointer-free constant without a
  pointer leaf, which is an F2 atom (`atomD3_of_atomD4_noPtrLeaf`);
* a pointer argument is poison, LLVM2Lean's null block, or a live stack, heap or global pointer
  (`LivePtrB`), whose block has a record, so its (empty) attribute checks pass (`PlainVS`);
* `@g`'s LLVM2Lean value is read from the state's address table, so the arguments' evaluation is
  `EvalsTo`, not `pure` (`CallF4`'s `eval`);
* the arguments' attributes are at most `immarg` (what a memory intrinsic's declaration merges in);
  a defined callee's `ArgsRel` relates no `immarg` (`pAttr?` has no case for it), so they are empty
  (`ArgsRel.immarg_nil`);
* the callee is a definition: not a declaration (`hnd`, from the names' uniqueness and
  `callOkD4`'s name clause at the consumer) and not one of Vellvm's intrinsics (`hni`).

Each argument also comes with its source (`ArgSrc4`): a local of the caller, a pointer of
`AddrCase4`, or an F2 atom; the consumer (`RelF4.call_step4_def`) builds the callee's `ArgsLiveF4`
and `ArgvOnly4` from it.

Duplication: the proofs of `VRun_call_args4`, `VRun_call_to_event4`, `blockStep_call4` and
`blockStep_call4_tail` are `CallF3`'s with `atomVal4`/`VRun_atom4` and `EvalsTo`.
-/

namespace Equiv.Sim.CallF4

/-! ## The F4 argument decider -/

section D
open Equiv.Corr

mutual
/-- **An F4 atom without a pointer leaf is an F3 atom** (`@g` is a pointer leaf). -/
theorem atomD3_of_atomD4_noPtrLeaf (gl : List global_id) : (e : exp dtyp) → atomD4 gl e = true →
    noPtrLeafD e = true → atomD3 e = true
  | EXP_Struct fs, h, hp | EXP_Array fs, h, hp | EXP_Vector fs, h, hp | EXP_Cstring fs, h, hp => by
    simp only [atomD4, noPtrLeafD, atomD3] at h hp ⊢; exact atomD3L_of_atomD4L_noPtrLeaf gl fs h hp
  | EXP_Zero_initializer, _, _ => rfl
  | EXP_Null, _, _ => rfl
  | EXP_Ident (ID_Global _), _, hp => by simp [noPtrLeafD] at hp
  | e, h, hp => by
    cases e <;> first
      | (simp_all [atomD3, atomD4]; done)
      | (simp only [atomD3, atomD4, noPtrLeafD] at h hp ⊢; exact atomD3L_of_atomD4L_noPtrLeaf gl _ h hp)
      | (rename_i x; cases x <;> simp_all [atomD3, atomD4, atomD, noPtrLeafD])
termination_by e => sizeOf e
theorem atomD3L_of_atomD4L_noPtrLeaf (gl : List global_id) : (fs : List (dtyp × exp dtyp)) →
    atomD4L gl fs = true → noPtrLeafDL fs = true → atomD3L fs = true
  | [], _, _ => rfl
  | (t, e) :: r, h, hp => by
    simp only [atomD4L, noPtrLeafDL, atomD3L, Bool.and_eq_true] at h hp ⊢
    exact ⟨⟨h.1.1, atomD3_of_atomD4_noPtrLeaf gl e h.1.2 hp.1.2⟩,
      atomD3L_of_atomD4L_noPtrLeaf gl r h.2 hp.2⟩
termination_by fs => sizeOf fs
end

/-- **An F4 call argument is a `ptr`, a local or an F2 atom** (`opd3_cases` for F4). -/
theorem opd4_cases {gl : List global_id} {x : dtyp × exp dtyp} (h : tatomD4 gl x = true)
    (hp : opdPtrOkD x = true) :
    ptrD x.1 = true ∨ isLocalD x.2 = true ∨ tatomD2 x = true := by
  rcases x with ⟨t, e⟩
  simp only [opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hp
  simp only [tatomD4, Bool.and_eq_true] at h
  rcases hp with (hp | hp) | ⟨ht, he⟩
  · exact .inl hp
  · exact .inr (.inl hp)
  · exact .inr (.inr (by
      simp only [tatomD2, Bool.and_eq_true]
      exact ⟨tyD2_of_ptrFree t h.1 ht,
        atomD2_of_noPtrLeaf e (atomD3_of_atomD4_noPtrLeaf gl e h.2 he) he⟩))

/-- `immarg` has no LLVM2Lean record (`pAttr?`): a list of `immarg`s is related only when empty. -/
theorem pattr_immarg_nil {t : LLVM2Lean.IR.Ty} {l : List param_attr} {a : LLVM2Lean.IR.ParamAttrs}
    (h : PAttrRel t l a) (hi : l.all immargD = true) : l = [] := by
  cases l with
  | nil => rfl
  | cons x xs =>
    exfalso
    simp only [List.all_cons, Bool.and_eq_true] at hi
    have hx : x = .PARAMATTR_Immarg := by
      cases x <;> simp_all [immargD]
    subst hx
    simp [PAttrRel, pAttrs?, List.foldlM_cons, pAttr?] at h

theorem psplit_immarg_nil {t : LLVM2Lean.IR.Ty} {l : List param_attr}
    {site callee : LLVM2Lean.IR.ParamAttrs} (h : PSplitRel t l site callee)
    (hi : l.all immargD = true) : l = [] := by
  obtain ⟨s, c, rfl, h1, h2⟩ := h
  simp only [List.all_append, Bool.and_eq_true] at hi
  rw [pattr_immarg_nil h1 hi.1, pattr_immarg_nil h2 hi.2]; rfl

/-- **`immarg`-only argument attributes are empty** under `ArgsRel`. -/
theorem args_immarg_nil {m : LLVM2Lean.IR.Module} {sc : Equiv.Corr.Scope} :
    ∀ {cps : List LLVM2Lean.IR.ParamAttrs} {args : List ((dtyp × exp dtyp) × List param_attr)}
      {as : List LLVM2Lean.IR.Arg},
    ArgsRel m sc cps args as → args.all (fun p => p.2.all immargD) = true →
    args.all (fun p => p.2.isEmpty) = true
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons hp _ _ _ h, hi => by
    simp only [List.all_cons, Bool.and_eq_true] at hi ⊢
    exact ⟨by rw [psplit_immarg_nil hp hi.1]; rfl, args_immarg_nil h hi.2⟩

end D

/-! ## Operands -/

/-- An operand related at `ptr` is an F4 address atom (`LocalsLive4.atomD4`): a local, `null`,
`poison`, `undef`, `zeroinitializer`, or a global name. -/
theorem atomD4_of_ptrOpd {m : Module} {sc : Equiv.Corr.Scope} {e : exp dtyp} {p : Opd}
    (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p) :
    Equiv.Sim.LocalsLive4.atomD4 e = true := by
  cases hO with
  | loc => simp [Equiv.Sim.LocalsLive4.atomD4, Equiv.Corr.atomD3, Equiv.Corr.atomD]
  | const hK =>
    cases hK <;> simp [Equiv.Sim.LocalsLive4.atomD4, isGlobalD, Equiv.Corr.atomD3, Equiv.Corr.atomD]

theorem atomVal4_of_not_global (l : local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (t : Option dtyp) {e : exp dtyp} (h : isGlobalD e = false) :
    atomVal4 l genv t e = atomVal3 l t e := by
  cases e <;> try rfl
  rename_i i; cases i <;> simp_all [isGlobalD] <;> rfl

theorem evalsTo_run [Who] {ρ : Env} {p : Opd} {o : Orc} {s : St} {v : Val} (h : EvalsTo ρ p o s v) :
    (p.eval ρ : M Val).run o s = .ret [] (.ok v, s) := by
  have := h (k := pure)
  rw [bind_pure] at this
  exact this

theorem evalsTo_inj [Who] {ρ : Env} {p : Opd} {o : Orc} {s : St} {v v' : Val} (h : EvalsTo ρ p o s v)
    (h' : EvalsTo ρ p o s v') : v = v' := by
  have := (evalsTo_run h).symm.trans (evalsTo_run h')
  simp only [FVM.T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at this
  exact this.2.1

/-- **Where an F4 argument comes from**: a local of the caller (whose LLVM2Lean value is in `ρ`), a
pointer of `AddrCase4` (poison, the null block, or a live stack, heap or global pointer), or an F2
atom (no pointer). -/
def ArgSrc4 (μ : MemMap) (mem : LLVM2Lean.IR.Mem) (l : local_env) (ρ : Env) (dt : dtyp)
    (e : exp dtyp) (dv : dvalue) (w : Val) : Prop :=
  (∃ i, e = .EXP_Ident (.ID_Local i) ∧ Maps.lookup i l = some dv ∧ w ∈ ρ.toList) ∨
  (∃ q, w = .ptr q ∧ AddrCase4 μ mem dv q ∧
    ∀ addr aid, dv = Equiv.Ops.vptr (addr, some [aid]) →
      Equiv.Sim.LocalsLive4.GlobalPtr μ mem (addr, some [aid])) ∨
  Equiv.Corr.tatomD2 (dt, e) = true

section Args
variable [Who] {o : Orc}

/-- **One argument of an F4 call** (`CallF3.arg_sim3` for F4): the values are related, LLVM2Lean's
evaluates (`EvalsTo`; `@g` reads the address table) and its empty checks pass at `s`. -/
theorem arg_sim4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {ex : Option local_id} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hL : LocalsLive4 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (hwf : 0 < s.mem.blocks.size)
    {dt : dtyp} {e : exp dtyp} {a : LLVM2Lean.IR.Arg}
    (hty : TyRel dt a.ty) (hO : Equiv.Corr.OpdRel m sc dt e a.val)
    (hF : Equiv.Corr.tatomD4 gl (dt, e) = true) (hpo : Equiv.Corr.opdPtrOkD (dt, e) = true)
    (hgo : GlobalOpd m e) (hxa : NotArgv ex e)
    (hc : Opd.check m Γ a.val a.ty = .ok ()) :
    ∃ (dv : dvalue) (w : Val), atomVal4 l genv (some dt) e = some dv ∧
      EvalsTo ρ a.val o s w ∧ ValRel μ.ι dt dv w ∧ PlainVS (o := o) s w ∧
      PtrShape s dt w ∧ ArgSrc4 μ s.mem l ρ dt e dv w := by
  obtain ⟨aty, av, aat⟩ := a
  simp only at hty hO hc ⊢
  have hF' := hF
  simp only [Equiv.Corr.tatomD4, Bool.and_eq_true] at hF'
  by_cases hp : dt = .DTYPE_Base .DTYPE_Pointer
  · subst hp
    cases hty
    obtain ⟨dv, w, hv, he, hcase, -⟩ := Equiv.Sim.InstrF4Mem.addr_opd4 o hE hO (atomD4_of_ptrOpd hO)
      hL hxa hG hgo hc
    have hsrc : ArgSrc4 μ s.mem l ρ (.DTYPE_Base .DTYPE_Pointer) e dv (.ptr w) := by
      cases hO with
      | loc hx =>
        rename_i x lvl
        obtain ⟨dv', w', t', hl, hρ, -⟩ := hE.2.2 lvl x hx
        have hw : w' = .ptr w :=
          evalsTo_inj (EvalsTo.of_pure (o := o) (s := s) (LLVM2Lean.IR.Opd.eval_loc hρ)) he
        subst hw
        refine .inl ⟨x, rfl, ?_, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hρ)⟩
        simpa [atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal] using hv
      | const hK =>
        refine .inr (.inl ⟨w, rfl, hcase, fun addr aid hdv => ?_⟩)
        subst hdv
        cases hK with
        | global hg hn =>
          rename_i g gl
          subst hn
          obtain ⟨pv, pl, hlk, -, -, hGP⟩ := hG g gl hg
          simp only [atomVal4] at hv
          rw [hlk] at hv; cases hv
          exact hGP
        | func hf hn => obtain ⟨g, hg⟩ := hgo rfl _ (.func hf hn); cases hg
        | decl hd hn hi => obtain ⟨g, hg⟩ := hgo rfl _ (.decl hd hn hi); cases hg
        | null =>
          have h1 : (Vellvm.Semantics.Interfaces.Pointer.null : Equiv.Bridge.VPtr) = (addr, some [aid]) := by
            simpa [atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2, Equiv.Ops.vptr] using hv
          have h2 := congrArg Prod.snd h1
          cases h2
        | zero ht hz =>
          cases ht
          have h0 : atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) EXP_Zero_initializer =
              some (Equiv.Ops.vptr Vellvm.Semantics.Interfaces.Pointer.null) := by
            simp only [atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2]
            rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
            simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base]; rfl
          rw [h0] at hv
          have h1 : (Vellvm.Semantics.Interfaces.Pointer.null : Equiv.Bridge.VPtr) = (addr, some [aid]) := by
            simpa [Equiv.Ops.vptr] using hv
          have h2 := congrArg Prod.snd h1
          cases h2
        | _ =>
          simp [atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, poison_of_dtyp,
            dtyp_is_empty, Equiv.Ops.vptr] at hv
    refine ⟨dv, .ptr w, hv, he, ?_⟩
    rcases hcase with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩
    · exact ⟨.poison (.DTYPE_Base .DTYPE_Pointer) (.ptr 0) rfl, plainVS_poison, fun _ => .inl rfl, hsrc⟩
    · have hk0 : s.mem.meta? (⟨0, BitVec.ofInt 64 addr.toInt, []⟩ : Ptr).blk = some s.mem.blocks[0] := by
        simp [LLVM2Lean.IR.Mem.meta?, hwf]
      exact ⟨.ptr _ _ (.nullBlock addr), plainVS_ptr hk0, fun _ => .inr ⟨_, _, rfl, hk0⟩, hsrc⟩
    · obtain ⟨k, hk, -⟩ := hlv.meta hb
      exact ⟨.ptr _ _ (.alloc _ _ _ _ hb), plainVS_ptr hk, fun _ => .inr ⟨_, _, rfl, hk⟩, hsrc⟩
  · cases hO with
    | loc hx =>
      rename_i x lvl
      obtain ⟨dv, w, h1, h2, h3⟩ := Equiv.Sim.Instr.opd_sim (H := LLVM2Lean.IR.Mem) hE (.loc hx)
        (by simp [Equiv.Corr.atomD]) hty hc
      obtain ⟨dv', w', t', hl, hρ, -⟩ := hE.2.2 lvl x hx
      have hw : w' = w := evalsTo_inj (o := o) (s := s)
        (EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ)) (EvalsTo.of_pure h2)
      subst hw
      have hlk : Maps.lookup x l = some dv := by
        simpa [atomVal] using h1
      refine ⟨dv, w', ?_, EvalsTo.of_pure h2, h3,
        plainVS_of_checkAttrs w' (checkAttrs_empty_tyD3 h3 hF'.1 hp ""), fun h => absurd h hp,
        .inl ⟨x, rfl, hlk, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hρ)⟩⟩
      simp only [atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2]; exact h1
    | const hK =>
      rcases opd4_cases hF hpo with hpd | hloc | h2
      · exfalso; apply hp; revert hpd; simp only; cases dt <;> simp [Equiv.Corr.ptrD]
      · exfalso; cases hK <;> simp [Equiv.Corr.isLocalD] at hloc
      · have h2' := h2
        simp only [Equiv.Corr.tatomD2, Bool.and_eq_true] at h2'
        obtain ⟨dv, w, h1, he, h3⟩ := Equiv.Sim.InstrF2.const_sim2 (H := LLVM2Lean.IR.Mem)
          (ι := μ.ι) (l := l) hK h2'.2 h2'.1
        have hng : isGlobalD e = false := by
          revert h2'; cases e <;> simp [isGlobalD]
          rename_i i; cases i <;> simp [Equiv.Corr.atomD2, Equiv.Corr.atomD]
        have hnn : e ≠ .EXP_Null := by
          rintro rfl; simp [Equiv.Corr.atomD2, Equiv.Corr.atomD] at h2'
        refine ⟨dv, w, ?_, EvalsTo.of_pure (by simpa [Opd.eval] using he), h3,
          plainVS_of_plainV (Equiv.Sim.InstrF2.plainV_of_tyD2' h3 h2'.1), fun h => absurd h hp,
          .inr (.inr h2)⟩
        rw [atomVal4_of_not_global _ _ _ hng, Equiv.Sim.CallF3.atomVal3_ne_null _ _ _ hnn]; exact h1

/-- **Call arguments, F4** (`CallF3.args_sim3` for F4). -/
theorem args_sim4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {ex : Option local_id} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hL : LocalsLive4 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (hwf : 0 < s.mem.blocks.size) :
    ∀ {cps : List LLVM2Lean.IR.ParamAttrs} {args : List ((dtyp × exp dtyp) × List param_attr)}
      {as : List LLVM2Lean.IR.Arg},
    Equiv.Corr.ArgsRel m sc cps args as →
    args.all (fun p => Equiv.Corr.tatomD4 gl p.1 && Equiv.Corr.opdPtrOkD p.1) = true →
    (∀ p ∈ args, GlobalOpd m p.1.2) →
    (∀ p ∈ args, NotArgv ex p.1.2) →
    (∀ a ∈ as, Opd.check m Γ a.val a.ty = .ok ()) →
    ∃ (dvs : List dvalue) (ws : List Val),
      args.mapM (fun p => atomVal4 l genv (some p.1.1) p.1.2) = some dvs ∧
      dvs.length = args.length ∧ ws.length = as.length ∧
      ∀ (j : Nat) (p : (dtyp × exp dtyp) × List param_attr) (a : LLVM2Lean.IR.Arg) (dv : dvalue) (w : Val),
        args[j]? = some p → as[j]? = some a → dvs[j]? = some dv → ws[j]? = some w →
        EvalsTo ρ a.val o s w ∧ TyRel p.1.1 a.ty ∧ ValRel μ.ι p.1.1 dv w ∧
        PlainVS (o := o) s w ∧ Equiv.Corr.OpdRel m sc p.1.1 p.1.2 a.val ∧
        atomVal4 l genv (some p.1.1) p.1.2 = some dv ∧ PtrShape s p.1.1 w ∧
        ArgSrc4 μ s.mem l ρ p.1.1 p.1.2 dv w
  | _, _, _, .nil, _, _, _, _ => ⟨[], [], rfl, rfl, rfl, fun j _ _ _ _ h => by simp at h⟩
  | _, _, _, @Equiv.Corr.ArgsRel.cons _ _ _ dt e pas a rest as _ _ hty ho hr, hF, hgo, hxa, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at hF
    obtain ⟨⟨hd, hk⟩, hF'⟩ := hF
    obtain ⟨dv, w, hv, he, hrel, hpl, hsh, hsrc⟩ := arg_sim4 (o := o) hE hL hG hwf hty ho hd hk
      (hgo _ List.mem_cons_self) (hxa _ List.mem_cons_self) (hc a (by simp))
    obtain ⟨dvs, ws, hvs, hl1, hl2, hp⟩ :=
      args_sim4 hE hL hG hwf hr (by simpa using hF') (fun p h => hgo p (List.mem_cons_of_mem _ h))
        (fun p h => hxa p (List.mem_cons_of_mem _ h)) (fun a' h => hc a' (by simp [h]))
    refine ⟨dv :: dvs, w :: ws, by simp [hv, hvs], by simp [hl1], by simp [hl2], ?_⟩
    intro j p a' dv' w' h1 h2 h3 h4
    cases j with
    | zero =>
      simp at h1 h2 h3 h4; subst h1 h2 h3 h4; exact ⟨he, hty, hrel, hpl, ho, hv, hsh, hsrc⟩
    | succ j => simp at h1 h2 h3 h4; exact hp j p a' dv' w' h1 h2 h3 h4

end Args

/-! ## Vellvm's side -/

theorem VRun_call_args4 {R O : Type} (r : Runner R O) (msg : string)
    (args : List ((dtyp × exp dtyp) × List param_attr))
    (hpa : args.all (fun p => p.2.isEmpty) = true) (k : List (dtyp × dvalue) → CFGtop R) (st : FusedS)
    (dvs : List dvalue)
    (h : args.mapM (fun p => atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) = some dvs) :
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
    cases hv : atomVal4 (locals st) (globals st) (some t) e with
    | none => rw [hv] at h; cases h
    | some v =>
    rw [hv] at h
    cases hvs : List.mapM (fun p => atomVal4 (locals st) (globals st) (some p.fst.fst) p.fst.snd) args with
    | none => simp only [hvs] at h; cases h
    | some vs =>
    simp only [hvs] at h
    cases h
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind,
      apply_attrs_nil, bind_ret_l] at ih ⊢
    refine (VRun_atom4 r (some t) e _ st v hv).trans ?_
    exact ih hpa _ vs hvs

/-- `CallF3.VRun_call_to_event3` with arguments read by `atomVal4`. -/
theorem VRun_call_to_event4 {R O : Type} (r : Runner R O) (id : instr_id) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = none)
    (hpa : args.all (fun p => p.2.isEmpty) = true) (hfa : ann_fun_attributes anns = [])
    (k : Unit → CFGtop R) (st : FusedS) (dvs : List dvalue) (fv : dvalue)
    (hdvs : args.mapM (fun p => atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) = some dvs)
    (hfv : Maps.lookup (Name s) (globals st) = some fv) :
    TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st)
      (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv (Equiv.Sim.Call.callArgs args dvs)))
        (fun y => ITree.bind (Equiv.Sim.Call.callPost id dt anns md y) k)) st) := by
  simp only [denote_instr, Equiv.Sim.Call.operand_bundles_nil, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, hint,
    Equiv.Sim.Call.denote_exp'_global, Equiv.Sim.Call.call_eq, ITree.bind_eq, bind_bind, bind_ret_l, hfa,
    Equiv.Sim.Call.check_call_return_args]
  refine (VRun_call_args4 r _ args hpa _ st dvs hdvs).trans ?_
  simp only [bind_vis, bind_ret_l]
  refine (r.gread _ _ st fv hfv).trans ?_
  refine .of_eq ?_
  simp only [callPost, hfa, bind_bind]
  congr 2; funext y; congr 1; funext res
  cases res <;> cases id <;> rfl

/-! ## LLVM2Lean's side -/

section CallL
variable [Who] {o : Orc} {cfg : SemCfg} {m : Module}

/-- `CallF3.CallF3` with the arguments' evaluation `EvalsTo` (an argument `@g` reads the state's
address table). -/
structure CallF4 (m : Module) (ρ : Env) (c : LLVM2Lean.IR.Call) (g : FnId) (fn : Func)
    (ws : List Val) (s : St) : Prop where
  callee : c.callee = .defined g
  func : m.funcs[g]? = some fn
  fty : fn.ty = c.fty
  varargs : c.fty.varargs = false
  argAttrs : c.args.all (fun a => a.attrs == {}) = true
  attrs : c.attrs = {}
  retAttrs : c.retAttrs = {}
  md : c.md = {}
  cc : c.cc = none
  fnParams : fn.paramAttrs.all (· == {}) = true
  fnRet : fn.retAttrs = {}
  len : ws.length = c.args.length
  eval : ∀ (j : Nat) (a : LLVM2Lean.IR.Arg) (w : Val), c.args[j]? = some a → ws[j]? = some w →
    EvalsTo ρ a.val o s w
  plain : ∀ w ∈ ws, PlainVS (o := o) s w

theorem CallF4.hev {ρ : Env} {c : Call} {g : FnId} {fn : Func} {ws : List Val} {s : St}
    (hC : CallF4 (o := o) m ρ c g fn ws s) :
    ∀ p ∈ c.args.zip ws, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
      PlainVS (o := o) s p.2 := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
  have hj' := hj
  simp only [List.length_zip] at hj'
  simp only [List.getElem_zip]
  refine ⟨?_, hC.plain _ (List.getElem_mem _)⟩
  exact evalsTo_run (hC.eval j _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega)))

/-- **A call instruction of F4, not `tail`, around the callee's run** (`CallF3.blockStep_call3`). -/
theorem blockStep_call4 {call : CallTarget → M Ret} {f : FnId} {caller : Func} {lb : Label}
    {ρ : Env} {k : Val → LLVM2Lean.IR.BMl Ret} {c : LLVM2Lean.IR.Call} {g : FnId} {fn : Func}
    {ws : List Val} {s : St} (hC : CallF4 (o := o) m ρ c g fn ws s) (htl : c.tail ≠ .tail)
    (hmt : c.tail ≠ .musttail) :
    ∃ kL : Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
      (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k (.call c))).run o s =
        Equiv.Sim.Call.thenK ((call ⟨.fn g, ws, c.args.map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), PlainVS (o := o) s₂ w →
        kL (.ret w) s₂ = (blockStep (k w)).run o s₂ := by
  have hev := CallF4.hev hC
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨hce, hg, hfty, hva, hat, hattrs, hra, hmd, hcc, hfp, hfr, hlen, _, _⟩ := hC
  simp only at hce hfty hva hat hattrs hra hmd hcc hlen htl hmt hev
  subst hce hattrs hra hmd hcc
  have hdir := directOK_nil hg hfty hva hat hfp hfr
  have hpa : (m.funcs[g]?.map (·.paramAttrs.all (· == {}))) = some true := by simp [hg, hfp]
  have hb := beginCall3 (cfg := cfg) (o := o) (caller := caller) (ρ := ρ) (tk := tk) (cc := none)
    hdir hat hpa hlen.symm hev
  have htlb : (tk == .tail || tk == .musttail) = false := by
    cases tk <;> simp_all
  simp only [LLVM2Lean.IR.stepI, FVM.blockStep_lift_bind, htlb, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind_ret hb]
  simp only [FVM.blockStep_lift_bind]
  have hra' : (CallTarget.retAttrs m ⟨.fn g, ws, args.map (·.ty), {}⟩ : M _) = pure {} := by
    simp only [CallTarget.retAttrs, Code.retAttrs, func?_of hg, hfr, pure_bind]
  rw [hra', pure_bind]
  refine ⟨fun r s₂ => (resumeI caller ρ ⟨.defined g, fty, args, {}, {}, tk, {}, none⟩ {} ws
      (CalleeLate.of m ws false (.fn g)) false (Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, none⟩ cfg) r
      >>= fun a => blockStep (match a with | .inl v => k v | .inr r => pure r)).run o s₂, ?_, ?_⟩
  · rw [FVM.SemM.run_bind]; unfold Equiv.Sim.Call.thenK; congr 1; funext p; rcases p with ⟨_ | _, _⟩ <;> rfl
  · intro w s₂ hw
    show FVM.SemM.run (_ >>= _) o s₂ = _
    rw [calleeLate_nil hg hfp hfr, run_bind_ret (run_resumeI3_ret hat hw)]

/-- **A `tail` call instruction of F4 around the callee's run** (`CallF3.blockStep_call3_tail`). -/
theorem blockStep_call4_tail {call : CallTarget → M Ret} {f : FnId} {caller : Func} {lb : Label}
    {ρ : Env} {k : Val → LLVM2Lean.IR.BMl Ret} {c : LLVM2Lean.IR.Call} {g : FnId} {fn : Func}
    {ws : List Val} {s : St} (hC : CallF4 (o := o) m ρ c g fn ws s) (htl : c.tail = .tail)
    (hcb : caller.paramAttrs.all (·.byval.isNone) = true) :
    ∃ kL : Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
      (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k (.call c))).run o s =
        Equiv.Sim.Call.thenK ((call ⟨.fn g, ws, c.args.map (·.ty), {}⟩).run o
          (s.setMem (s.hideMem true))) kL ∧
      ∀ (w : Val) (s₂ : St), PlainVS (o := o) (s₂.setMem (s₂.hideMem false)) w →
        kL (.ret w) s₂ = (blockStep (k w)).run o (s₂.setMem (s₂.hideMem false)) := by
  have hev := CallF4.hev hC
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨hce, hg, hfty, hva, hat, hattrs, hra, hmd, hcc, hfp, hfr, hlen, _, _⟩ := hC
  simp only at hce hfty hva hat hattrs hra hmd hcc hlen htl hev
  subst hce hattrs hra hmd hcc htl
  have hdir := directOK_nil hg hfty hva hat hfp hfr
  have hpa : (m.funcs[g]?.map (·.paramAttrs.all (· == {}))) = some true := by simp [hg, hfp]
  have hb := beginCall3 (cfg := cfg) (o := o) (caller := caller) (ρ := ρ) (tk := .tail) (cc := none)
    hdir hat hpa hlen.symm hev
  have htlb : (TailKind.tail == .tail || TailKind.tail == .musttail) = true := rfl
  simp only [LLVM2Lean.IR.stepI, FVM.blockStep_lift_bind, htlb, ↓reduceIte]
  rw [run_bind_ret hb]
  simp only [FVM.blockStep_lift_bind]
  rw [run_bind_ret (run_hideFrame hcb s)]
  have hra' : (CallTarget.retAttrs m ⟨.fn g, ws, args.map (·.ty), {}⟩ : M _) = pure {} := by
    simp only [CallTarget.retAttrs, Code.retAttrs, func?_of hg, hfr, pure_bind]
  rw [hra', pure_bind]
  refine ⟨fun r s₂ => (resumeI caller ρ ⟨.defined g, fty, args, {}, {}, .tail, {}, none⟩ {} ws
      (CalleeLate.of m ws false (.fn g)) true (Call.copyCharge ⟨.defined g, fty, args, {}, {}, .tail, {}, none⟩ cfg) r
      >>= fun a => blockStep (match a with | .inl v => k v | .inr r => pure r)).run o s₂, ?_, ?_⟩
  · rw [FVM.SemM.run_bind]; unfold Equiv.Sim.Call.thenK; congr 1; funext p; rcases p with ⟨_ | _, _⟩ <;> rfl
  · intro w s₂ hw
    show FVM.SemM.run (_ >>= _) o s₂ = _
    have hch : Call.copyCharge ⟨.defined g, fty, args, {}, {}, .tail, {}, none⟩ cfg = 0 := by
      simp only [Call.copyCharge, byvalBytes]
      refine byvalBytes_plain _ _ 0 ?_
      simpa [List.all_map] using hat
    have h0 := run_resumeI3_ret (cfg := cfg) (caller := caller) (ρ := ρ) (g := g) (fty := fty)
      (tk := .tail) (cc := none) (vs := ws) hat hw
    simp only [resumeI, hch, releaseCopies_zero, ↓reduceIte, Bool.false_eq_true, pure_bind] at h0 ⊢
    rw [calleeLate_nil hg hfp hfr, FVM.SemM.run_bind, FVM.SemM.run_bind,
      run_hideFrame hcb s₂]
    simp only [FVM.T.ret_bind, FVM.T.prepend_nil]
    rw [← FVM.SemM.run_bind, run_bind_ret h0]

/-- **A direct call of a defined function, F4** (`CallF3.call_sim3` with `callOkD4`): arguments
read by `atomVal4` (`@g` from Vellvm's global environment `genv`, related by `GlobalsLive4`),
related at `μ.ι`, evaluated on LLVM2Lean's side by `EvalsTo` with empty checks at the call state
(`CallF4`), each with its source (`ArgSrc4`). The callee is not a declaration (`hnd`) and not one of
Vellvm's intrinsics (`hni`). -/
theorem call_sim4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {id : instr_id} {dt : dtyp} {fe : exp dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call}
    {names libs : List function_id} {gl : List global_id} {ha : Bool} {s₀ : St}
    {ex : Option local_id} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hE : EnvRel μ.ι sc Γ l ρ) (hL : LocalsLive4 μ s₀.mem ex l ρ) (hG : GlobalsLive4 μ m genv s₀)
    (hwf : 0 < s₀.mem.blocks.size)
    (hI : Equiv.Corr.InstRel m sc id (.INSTR_Call (dt, fe) args anns obs) md (.call c))
    (hF : Equiv.Corr.callOkD4 names libs gl ha id (.INSTR_Call (dt, fe) args anns obs) = true)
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
      args.mapM (fun p => atomVal4 l genv (some p.1.1) p.1.2) = some dvs ∧
      dvs.length = args.length ∧ ws.length = c.args.length ∧
      fn.ty = c.fty ∧ c.fty.params = c.args.map (·.ty) ∧ c.fty.varargs = false ∧
      (∀ (j : Nat) (p : (dtyp × exp dtyp) × List param_attr) (a : LLVM2Lean.IR.Arg) (dv : dvalue)
          (w : Val),
        args[j]? = some p → c.args[j]? = some a → dvs[j]? = some dv → ws[j]? = some w →
        TyRel p.1.1 a.ty ∧ ValRel μ.ι p.1.1 dv w ∧ Equiv.Corr.OpdRel m sc p.1.1 p.1.2 a.val ∧
        atomVal4 l genv (some p.1.1) p.1.2 = some dv ∧ EvalsTo ρ a.val o s₀ w ∧
        PtrShape s₀ p.1.1 w ∧ ArgSrc4 μ s₀.mem l ρ p.1.1 p.1.2 dv w) ∧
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
            kL (.ret w) s₂ = (blockStep (k w)).run o (s₂.setMem (s₂.hideMem false))) := by
  have hI' := hI
  cases hI' with
  | call hC =>
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  obtain ⟨s, hfe, hint, hcal, hty, hA, hobs, -, hcc, hfaR, hrs, hmdv, hmd, htail⟩ := hC
  subst hfe hobs
  simp only [Equiv.Corr.callOkD4, Bool.and_eq_true] at hF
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
  have hann' := anns_tail_of_D3 anns hann
  rw [hcg] at hA hrs
  have hpa0 : args.all (fun p => p.2.isEmpty) = true := by
    refine args_immarg_nil hA ?_
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this
    exact this.2
  have hFt : args.all (fun p => Equiv.Corr.tatomD4 gl p.1 && Equiv.Corr.opdPtrOkD p.1) = true := by
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this ⊢
    exact ⟨this.1, hpo p hp'⟩
  have hc : ∀ a ∈ c.args, Opd.check m Γ a.val a.ty = .ok () := fun a ha =>
    hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
  obtain ⟨dvs, ws, hvs, hl1, hl2, hp⟩ := args_sim4 (o := o) hE hL hG hwf hA hFt hgo hxa hc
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
    htha, hvs, hl1, hl2, hfty, hpar, hva, fun j p a dv w h1 h2 h3 h4 => ?_, hCF, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e1, e2, e3, -, e5, e6, e7, e8⟩ := hp j p a dv w h1 h2 h3 h4
    exact ⟨e2, e3, e5, e6, e1, e7, e8⟩
  · intro R O r va k st fv hl hgv hfv
    subst hl hgv
    exact VRun_call_to_event4 r id dt s args anns md va hint hpa hfa k st dvs fv hvs hfv
  · intro R O r k st v
    exact Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv k st v
  · intro htl cfg call f caller lb k
    exact blockStep_call4 (cfg := cfg) (call := call) (f := f) (caller := caller) (lb := lb) (k := k)
      hCF htl hmt
  · intro htl cfg call f caller lb k hcb
    exact blockStep_call4_tail (cfg := cfg) (call := call) (f := f) (caller := caller) (lb := lb)
      (k := k) hCF htl hcb

end CallL

end Equiv.Sim.CallF4
