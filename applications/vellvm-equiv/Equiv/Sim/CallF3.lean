import Equiv.Sim.InstrF3
import Equiv.Ops.HeapCallSite
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L Equiv.Sim.Call
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! # A direct call of F3 (`call_sim3`)

`InstrF2.call_sim2` lifted to F3's arguments: pointer-typed atoms and locals, read by `atomVal3`,
related at `μ.ι` and with empty attribute checks that pass at the call state (`PlainVS`: a pointer
argument's check reads its block's record, which `LocalsLive` gives).

* `arg_sim3`/`args_sim3`: the arguments (`callOkD3`'s `tatomD3`, plus `argOk3`: a pointer-typed
  atom, a local, or an F2 atom; the decider excludes aggregate constants with a pointer leaf, and
  `argOk3` is a named premise), none of them `argv` (`NotArgv`).
* `VRun_call_args3`, `VRun_call_to_event3`: Vellvm up to the call event.
* `CallF3`, `blockStep_call3`, `blockStep_call3_tail`: LLVM2Lean around the callee's run; the
  result's checks at the return state are the continuation's premise.
* `call_sim3`: all of it from `InstRel`, `callOkD3`, `argOk3` and `Inst.wf`; `tail` only when the
  caller has no `alloca` (`callOkD3`'s D-0021 clause), returned as `c.tail = .tail → ha = false`.

Consumer: `RelF3Lock.blk_call3` (the mid-block call case of the F3 block lock).
-/

namespace Equiv.Sim.CallF3
variable [Who] {o : Orc}

def PlainVS (s : St) (w : Val) : Prop :=
  ∀ (what : String) (pend : Bool),
    (checkAttrsAll what [({} : ParamAttrs), {}] {} w pend : M Val).run o s = .ret [] (.ok w, s)

theorem plainVS_of_plainV {s : St} {w : Val} (h : Equiv.Sim.InstrF2.PlainV w) : PlainVS (o := o) s w := by
  intro what pend; rw [h what pend]; rfl

theorem plainVS_ptr {s : St} {q : Ptr} {k : BlockMeta} (hk : s.mem.meta? q.blk = some k) :
    PlainVS (o := o) s (.ptr (.val q)) := by
  intro what pend
  have hp : s.mem.addrOf q = some (k.addr + q.off) := by
    simp [Mem.addrOf, hk]
  unfold checkAttrsAll
  simp [show ({} : ParamAttrs).unchecked = none from rfl, ValMd.applyPoison, Val.noFPClass,
    ValMd.applyLeaf_ptr_mem, SemM.run_bind, Equiv.Ops.HeapSite.run_getMem', hp, checkDeref,
    show ({} : ParamAttrs).derefBytes = 0 from rfl, show ({} : ParamAttrs).derefOrNull = 0 from rfl]
  all_goals rfl

theorem plainVS_poison {s : St} : PlainVS (o := o) s (.ptr .poison) := by
  intro what pend
  unfold checkAttrsAll
  simp [show ({} : ParamAttrs).unchecked = none from rfl, ValMd.applyPoison, Val.noFPClass,
    ValMd.applyLeaf_ptr_mem, SemM.run_bind, Equiv.Ops.HeapSite.run_getMem', checkDeref,
    show ({} : ParamAttrs).derefBytes = 0 from rfl, show ({} : ParamAttrs).derefOrNull = 0 from rfl]
  all_goals rfl

theorem checkAttrs_empty_tyD3 {ι : PtrMap} {dt : dtyp} {v : dvalue} {w : Val}
    (h : ValRel ι dt v w) (hd : Equiv.Corr.tyD3 dt = true) (hp : dt ≠ .DTYPE_Base .DTYPE_Pointer)
    (what : String) :
    (LLVM2Lean.IR.checkAttrs what {} w : M Val) = pure w := by
  cases h with
  | int sz x => exact Equiv.Sim.Term.checkAttrs_empty_int _ _ _
  | struct => exact Equiv.Sim.InstrF2.checkAttrs_empty_agg _ _
  | arr => exact Equiv.Sim.InstrF2.checkAttrs_empty_agg _ _
  | vec n de t vs ws ht hl he =>
    obtain ⟨sz, rfl⟩ : ∃ sz, de = .DTYPE_Base (.DTYPE_I sz) := by
      revert hd; cases de <;> simp [Equiv.Corr.tyD3]
      rename_i b; cases b <;> simp <;> rfl
    apply Equiv.Sim.InstrF2.checkAttrs_empty_vec
    intro w hw
    exact Equiv.Sim.InstrF2.eltsInt he w hw
  | poison dt t ht =>
    cases dt with
    | DTYPE_Base b =>
      cases b <;> simp [Equiv.Corr.tyD3] at hd hp
      simp [Equiv.Bridge.toTy?] at ht; subst ht
      exact Equiv.Sim.Term.checkAttrs_empty_int _ _ _
    | DTYPE_Array b n de =>
      cases b
      · simp [Equiv.Bridge.toTy?] at ht; obtain ⟨t', -, rfl⟩ := ht
        exact Equiv.Sim.InstrF2.checkAttrs_empty_agg _ _
      · obtain ⟨sz, rfl⟩ : ∃ sz, de = .DTYPE_Base (.DTYPE_I sz) := by
          revert hd; cases de <;> simp [Equiv.Corr.tyD3]
          rename_i b; cases b <;> simp <;> rfl
        simp [Equiv.Bridge.toTy?] at ht; subst ht
        apply Equiv.Sim.InstrF2.checkAttrs_empty_vec
        intro w hw
        simp [Val.fill] at hw
        exact ⟨_, _, hw.2⟩
    | DTYPE_Struct pk dts =>
      simp [Equiv.Bridge.toTy?] at ht; obtain ⟨t', -, rfl⟩ := ht
      exact Equiv.Sim.InstrF2.checkAttrs_empty_agg _ _
  | ptr => exact absurd rfl hp
  | _ => simp [Equiv.Corr.tyD3] at hd

theorem atomVal3_ne_null (l : local_env) (t : Option dtyp) (e : exp dtyp) (h : e ≠ .EXP_Null) :
    atomVal3 l t e = Equiv.Sim.InstrF2.atomVal2 l t e := by
  cases e <;> first | rfl | exact absurd rfl h


/-- **The argument shapes `call_sim3` covers** (`argsOk3`):
a pointer-typed atom, a local, or an F2 atom (a constant without a pointer leaf). The decider
clause that gives it is FragX `callX 3`, `callOkD3`. -/
def argOk3 : dtyp × exp dtyp → Bool
  | (.DTYPE_Base .DTYPE_Pointer, _) => true
  | (_, .EXP_Ident (.ID_Local _)) => true
  | a => Equiv.Corr.tatomD2 a

omit [Who] in
theorem argOk3_eq {dt : dtyp} {e : exp dtyp} (hp : dt ≠ .DTYPE_Base .DTYPE_Pointer)
    (hl : ∀ x, e ≠ .EXP_Ident (.ID_Local x)) : argOk3 (dt, e) = Equiv.Corr.tatomD2 (dt, e) := by
  unfold argOk3; split <;> simp_all

/-- **The shape of a pointer argument** (for `ArgsOKr`): a pointer-typed F3 argument is `poison` or
a pointer into a block with a record in `s.mem` (the null block, or a live stack block). -/
def PtrShape (s : St) (dt : dtyp) (w : Val) : Prop :=
  dt = .DTYPE_Base .DTYPE_Pointer →
    w = .ptr .poison ∨ ∃ (q : Ptr) (k : BlockMeta), w = .ptr (.val q) ∧ s.mem.meta? q.blk = some k

theorem plainVS_of_checkAttrs {s : St} (w : Val) (h : (checkAttrs "" {} w : M Val) = pure w) :
    PlainVS (o := o) s w :=
  plainVS_of_plainV (Equiv.Sim.InstrF2.plainV_of_checkAttrs w h)

/-- **One argument of an F3 call** (`args_sim2`'s step): its values on both sides are related and
its empty checks pass at `s` (`PlainVS`): a pointer is poison, LLVM2Lean's null block or a live
stack block, whose record exists. -/
theorem arg_sim3 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {ex : Option local_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hL : LocalsLive μ s.mem ex l ρ) (hwf : 0 < s.mem.blocks.size)
    {dt : dtyp} {e : exp dtyp} {a : LLVM2Lean.IR.Arg}
    (hty : TyRel dt a.ty) (hO : Equiv.Corr.OpdRel m sc dt e a.val)
    (hF : Equiv.Corr.tatomD3 (dt, e) = true) (hok : argOk3 (dt, e) = true) (hxa : NotArgv ex e)
    (hc : Opd.check m Γ a.val a.ty = .ok ()) :
    ∃ (dv : dvalue) (w : Val), atomVal3 l (some dt) e = some dv ∧
      (Opd.eval ρ a.val : M Val) = pure w ∧ ValRel μ.ι dt dv w ∧ PlainVS (o := o) s w ∧
      PtrShape s dt w := by
  obtain ⟨aty, av, aat⟩ := a
  simp only at hty hO hc ⊢
  by_cases hp : dt = .DTYPE_Base .DTYPE_Pointer
  · subst hp
    cases hty
    simp only [Equiv.Corr.tatomD3, Bool.and_eq_true] at hF
    obtain ⟨dv, w, hv, he, hcase⟩ := addr_opd3 hE hO hF.2 hL hxa hc
    refine ⟨dv, .ptr w, hv, he, ?_⟩
    rcases hcase with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩
    · exact ⟨.poison (.DTYPE_Base .DTYPE_Pointer) (.ptr 0) rfl, plainVS_poison, fun _ => .inl rfl⟩
    · have hk0 : s.mem.meta? (⟨0, BitVec.ofInt 64 addr.toInt, []⟩ : Ptr).blk = some s.mem.blocks[0] := by
        simp [LLVM2Lean.IR.Mem.meta?, hwf]
      exact ⟨.ptr _ _ (.nullBlock addr), plainVS_ptr hk0, fun _ => .inr ⟨_, _, rfl, hk0⟩⟩
    · obtain ⟨addr', aid', b', base', k, he', hb', hk, -⟩ := hlv
      cases he'
      rw [hb] at hb'; cases hb'
      exact ⟨.ptr _ _ (.alloc _ _ _ _ hb), plainVS_ptr hk, fun _ => .inr ⟨_, _, rfl, hk⟩⟩
  · cases hO with
    | loc hx =>
      rename_i x lvl
      have hF' := hF
      simp only [Equiv.Corr.tatomD3, Bool.and_eq_true] at hF'
      obtain ⟨dv, w, h1, h2, h3⟩ := Equiv.Sim.Instr.opd_sim (H := LLVM2Lean.IR.Mem) hE (.loc hx)
        (by simp [Equiv.Corr.atomD]) hty hc
      refine ⟨dv, w, ?_, h2, h3, plainVS_of_checkAttrs w (checkAttrs_empty_tyD3 h3 hF'.1 hp ""),
        fun h => absurd h hp⟩
      simp only [atomVal3, Equiv.Sim.InstrF2.atomVal2]; exact h1
    | const hK =>
      have h2 : Equiv.Corr.tatomD2 (dt, e) = true := by
        have hnl : ∀ x, e ≠ .EXP_Ident (.ID_Local x) := by rintro x rfl; cases hK
        rw [← argOk3_eq hp hnl]; exact hok
      simp only [Equiv.Corr.tatomD2, Bool.and_eq_true] at h2
      obtain ⟨dv, w, h1, he, h3⟩ := Equiv.Sim.InstrF2.const_sim2 (H := LLVM2Lean.IR.Mem)
        (ι := μ.ι) (l := l) hK h2.2 h2.1
      refine ⟨dv, w, ?_, by simpa [Opd.eval] using he, h3,
        plainVS_of_plainV (Equiv.Sim.InstrF2.plainV_of_tyD2' h3 h2.1), fun h => absurd h hp⟩
      rw [atomVal3_ne_null]; exact h1
      rintro rfl; simp [Equiv.Corr.atomD2, Equiv.Corr.atomD] at h2

/-- **Call arguments, F3** (`InstrF2.args_sim2`): F3 typed atoms of the covered shapes (`argOk3`)
with no attribute, none of them `argv`; the values are related and their empty checks pass at `s`. -/
theorem args_sim3 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {ex : Option local_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hL : LocalsLive μ s.mem ex l ρ) (hwf : 0 < s.mem.blocks.size) :
    ∀ {cps : List LLVM2Lean.IR.ParamAttrs} {args : List ((dtyp × exp dtyp) × List param_attr)}
      {as : List LLVM2Lean.IR.Arg},
    Equiv.Corr.ArgsRel m sc cps args as →
    args.all (fun p => Equiv.Corr.tatomD3 p.1 && argOk3 p.1) = true →
    (∀ p ∈ args, NotArgv ex p.1.2) →
    (∀ a ∈ as, Opd.check m Γ a.val a.ty = .ok ()) →
    ∃ (dvs : List dvalue) (ws : List Val),
      args.mapM (fun p => atomVal3 l (some p.1.1) p.1.2) = some dvs ∧
      dvs.length = args.length ∧ ws.length = as.length ∧
      ∀ (j : Nat) (p : (dtyp × exp dtyp) × List param_attr) (a : LLVM2Lean.IR.Arg) (dv : dvalue) (w : Val),
        args[j]? = some p → as[j]? = some a → dvs[j]? = some dv → ws[j]? = some w →
        (Opd.eval ρ a.val : M Val) = pure w ∧ TyRel p.1.1 a.ty ∧ ValRel μ.ι p.1.1 dv w ∧
        PlainVS (o := o) s w ∧ Equiv.Corr.OpdRel m sc p.1.1 p.1.2 a.val ∧
        atomVal3 l (some p.1.1) p.1.2 = some dv ∧ PtrShape s p.1.1 w
  | _, _, _, .nil, _, _, _ => ⟨[], [], rfl, rfl, rfl, fun j _ _ _ _ h => by simp at h⟩
  | _, _, _, @Equiv.Corr.ArgsRel.cons _ _ _ dt e pas a rest as _ _ hty ho hr, hF, hxa, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at hF
    obtain ⟨⟨hd, hk⟩, hF'⟩ := hF
    obtain ⟨dv, w, hv, he, hrel, hpl, hsh⟩ := arg_sim3 (o := o) hE hL hwf hty ho hd hk
      (hxa _ List.mem_cons_self) (hc a (by simp))
    obtain ⟨dvs, ws, hvs, hl1, hl2, hp⟩ :=
      args_sim3 hE hL hwf hr (by simpa using hF') (fun p h => hxa p (List.mem_cons_of_mem _ h))
        (fun a' h => hc a' (by simp [h]))
    refine ⟨dv :: dvs, w :: ws, by simp [hv, hvs], by simp [hl1], by simp [hl2], ?_⟩
    intro j p a' dv' w' h1 h2 h3 h4
    cases j with
    | zero =>
      simp at h1 h2 h3 h4; subst h1 h2 h3 h4; exact ⟨he, hty, hrel, hpl, ho, hv, hsh⟩
    | succ j => simp at h1 h2 h3 h4; exact hp j p a' dv' w' h1 h2 h3 h4

theorem VRun_call_args3 {R O : Type} (r : Runner R O) (msg : string)
    (args : List ((dtyp × exp dtyp) × List param_attr))
    (hpa : args.all (fun p => p.2.isEmpty) = true) (k : List (dtyp × dvalue) → CFGtop R) (st : FusedS)
    (dvs : List dvalue)
    (h : args.mapM (fun p => atomVal3 (locals st) (some p.1.1) p.1.2) = some dvs) :
    TauTo (r.run (ITree.bind (denote_call_args args msg) k) st) (r.run (k (Equiv.Sim.Call.callArgs args dvs)) st) := by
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
    cases hv : atomVal3 (locals st) (some t) e with
    | none => rw [hv] at h; cases h
    | some v =>
    rw [hv] at h
    cases hvs : List.mapM (fun p => atomVal3 (locals st) (some p.fst.fst) p.fst.snd) args with
    | none => simp only [hvs] at h; cases h
    | some vs =>
    simp only [hvs] at h
    cases h
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind, apply_attrs_nil, bind_ret_l] at ih ⊢
    refine (VRun_atom3 r (some t) e _ st v hv).trans ?_
    exact ih hpa _ vs hvs

/-- `InstrF2.VRun_call_to_event2` with arguments read by `atomVal3`. -/
theorem VRun_call_to_event3 {R O : Type} (r : Runner R O) (id : instr_id) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = none)
    (hpa : args.all (fun p => p.2.isEmpty) = true) (hfa : ann_fun_attributes anns = [])
    (k : Unit → CFGtop R) (st : FusedS) (dvs : List dvalue) (fv : dvalue)
    (hdvs : args.mapM (fun p => atomVal3 (locals st) (some p.1.1) p.1.2) = some dvs)
    (hfv : Maps.lookup (Name s) (globals st) = some fv) :
    TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st)
      (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv (Equiv.Sim.Call.callArgs args dvs)))
        (fun y => ITree.bind (Equiv.Sim.Call.callPost id dt anns md y) k)) st) := by
  simp only [denote_instr, Equiv.Sim.Call.operand_bundles_nil, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, hint,
    Equiv.Sim.Call.denote_exp'_global, Equiv.Sim.Call.call_eq, ITree.bind_eq, bind_bind, bind_ret_l, hfa, Equiv.Sim.Call.check_call_return_args]
  refine (VRun_call_args3 r _ args hpa _ st dvs hdvs).trans ?_
  simp only [bind_vis, bind_ret_l]
  refine (r.gread _ _ st fv hfv).trans ?_
  refine .of_eq ?_
  simp only [callPost, hfa, bind_bind]
  congr 2; funext y; congr 1; funext res
  cases res <;> cases id <;> rfl

theorem run_checkArg_plainVS {s : St} (what : String) {v : Val} (hv : PlainVS (o := o) s v) :
    (checkArg what [{}, {}] v : M ArgPre).run o s = .ret [] (.ok (.val v), s) := by
  unfold checkArg
  rw [run_bind_ret (hv what true)]
  unfold checkAbi
  simp only [List.any_cons, List.any_nil]
  rw [argPre_eq_val (by decide)]
  rfl

theorem run_checkCallArgs3 {ρ : Env} {ps : List ParamAttrs} {s : St}
    (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (args : List Arg) (vs : List Val), args.length = vs.length →
      args.all (fun a => a.attrs == {}) = true →
      (∀ p ∈ args.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
        PlainVS (o := o) s p.2) →
      (checkCallArgs ρ ps i args : M _).run o s = .ret [] (.ok (vs.map .val), s)
  | _, [], [], _, _, _ => rfl
  | i, a :: as, v :: vs, hl, ha, hev => by
    obtain ⟨t, op, at'⟩ := a
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at ha
    obtain ⟨rfl, ha⟩ := ha
    obtain ⟨he, hpv⟩ := hev _ List.mem_cons_self
    have ih := run_checkCallArgs3 hps (i + 1) as vs (by simpa using hl) ha
      fun p hp => hev p (List.mem_cons_of_mem _ hp)
    simp only [checkCallArgs, hps i]
    rw [run_bind_ret he, run_bind_ret (run_checkArg_plainVS _ hpv), run_bind_ret ih]
    rfl
  | _, [], _ :: _, hl, _, _ => by simp at hl
  | _, _ :: _, [], hl, _, _ => by simp at hl


section CallL
variable {cfg : SemCfg} {m : Module}

theorem beginCall3 {caller : Func} {ρ : Env} {g : FnId} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {vs : List Val} {s : St}
    (hdir : directOK m g fty args {} = true)
    (hat : args.all (fun a => a.attrs == {}) = true)
    (hpa : (m.funcs[g]?.map (·.paramAttrs.all (· == {}))) = some true)
    (hlen : args.length = vs.length)
    (hev : ∀ p ∈ args.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
      PlainVS (o := o) s p.2) :
    (beginCall cfg m caller ρ ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ : M _).run o s =
      .ret [] (.ok (.inl ⟨.fn g, vs, args.map (·.ty), {}⟩), s) := by
  rw [beginCall_defined_eq caller ρ g fty args {} {} tk {} cc hdir]
  have hps : ∀ i, ((m.funcs[g]?.map (·.paramAttrs.map ParamAttrs.valueChecks)).getD []).getD i {}
      = {} := by
    intro i
    cases hg : m.funcs[g]? with
    | none => simp
    | some fn =>
      rw [hg] at hpa
      simp only [Option.map_some, Option.some.injEq] at hpa
      simp only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
        List.getElem?_map]
      cases hi : fn.paramAttrs[i]? with
      | none => rfl
      | some a =>
        have := List.all_eq_true.1 hpa a (List.mem_of_getElem? hi)
        simp only [beq_iff_eq] at this
        subst this; rfl
  have hch : Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ cfg = 0 := by
    simp only [Call.copyCharge, byvalBytes]
    refine byvalBytes_plain _ _ 0 ?_
    simpa [List.all_map] using hat
  simp only [evalCallArgs, hch, chargeCopies_zero, bind_assoc]
  rw [run_bind_ret (run_checkCallArgs3 hps 0 args vs hlen hat hev)]
  simp only [checkStoreBacks_vals, raiseRefused_vals, makeCopies_vals, pure_bind]
  rfl

theorem run_resumeI3_ret {caller : Func} {ρ : Env} {g : FnId} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {vs : List Val} {w : Val} {s : St}
    (hat : args.all (fun a => a.attrs == {}) = true) (hw : PlainVS (o := o) s w) :
    (resumeI caller ρ ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ {} vs {}
      false (Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ cfg)
      (.ret w) : M _).run o s = .ret [] (.ok (.inl w), s) := by
  have hch : Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ cfg = 0 := by
    simp only [Call.copyCharge, byvalBytes]
    refine byvalBytes_plain _ _ 0 ?_
    simpa [List.all_map] using hat
  simp only [resumeI, callResult, hch, releaseCopies_zero, checkReturnedArgs_plain _ _ hat,
    returnedArgsBad_plain _ _ hat, Bool.false_eq_true, ↓reduceIte, pure_bind]
  have h1 : ({} : CalleeLate).retdBad w = false := rfl
  have h2 : ({} : CalleeLate).why? w = none := rfl
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, bind_pure, bind_assoc, pure_bind]
  rw [run_bind_ret (hw _ false)]
  rfl


/-- `InstrF2.CallF2` with the arguments' attribute checks read at the state `s` (`PlainVS`): an
F3 argument may be a pointer, whose (empty) checks read its block's record. -/
structure CallF3 (m : Module) (ρ : Env) (c : LLVM2Lean.IR.Call) (g : FnId) (fn : Func)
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
    (Opd.eval ρ a.val : M Val) = pure w
  plain : ∀ w ∈ ws, PlainVS (o := o) s w

theorem CallF3.hev {ρ : Env} {c : Call} {g : FnId} {fn : Func} {ws : List Val} {s : St}
    (hC : CallF3 (o := o) m ρ c g fn ws s) :
    ∀ p ∈ c.args.zip ws, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
      PlainVS (o := o) s p.2 := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
  have hj' := hj
  simp only [List.length_zip] at hj'
  simp only [List.getElem_zip]
  refine ⟨?_, hC.plain _ (List.getElem_mem _)⟩
  rw [hC.eval j _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))]
  rfl

/-- **A call instruction of F3, not `tail`, around the callee's run** (`InstrF2.blockStep_call2`
with `PlainVS`): the rest of the block runs from `s₂` on a result whose empty checks pass at
`s₂`. -/
theorem blockStep_call3 {call : CallTarget → M Ret} {f : FnId} {caller : Func} {lb : Label}
    {ρ : Env} {k : Val → LLVM2Lean.IR.BMl Ret} {c : LLVM2Lean.IR.Call} {g : FnId} {fn : Func}
    {ws : List Val} {s : St} (hC : CallF3 (o := o) m ρ c g fn ws s) (htl : c.tail ≠ .tail)
    (hmt : c.tail ≠ .musttail) :
    ∃ kL : Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
      (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k (.call c))).run o s =
        Equiv.Sim.Call.thenK ((call ⟨.fn g, ws, c.args.map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), PlainVS (o := o) s₂ w →
        kL (.ret w) s₂ = (blockStep (k w)).run o s₂ := by
  have hev := CallF3.hev hC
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

/-- **A `tail` call instruction of F3 around the callee's run** (`InstrF2.blockStep_call2_tail`
with `PlainVS` at the revealed state). -/
theorem blockStep_call3_tail {call : CallTarget → M Ret} {f : FnId} {caller : Func} {lb : Label}
    {ρ : Env} {k : Val → LLVM2Lean.IR.BMl Ret} {c : LLVM2Lean.IR.Call} {g : FnId} {fn : Func}
    {ws : List Val} {s : St} (hC : CallF3 (o := o) m ρ c g fn ws s) (htl : c.tail = .tail)
    (hcb : caller.paramAttrs.all (·.byval.isNone) = true) :
    ∃ kL : Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
      (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k (.call c))).run o s =
        Equiv.Sim.Call.thenK ((call ⟨.fn g, ws, c.args.map (·.ty), {}⟩).run o
          (s.setMem (s.hideMem true))) kL ∧
      ∀ (w : Val) (s₂ : St), PlainVS (o := o) (s₂.setMem (s₂.hideMem false)) w →
        kL (.ret w) s₂ = (blockStep (k w)).run o (s₂.setMem (s₂.hideMem false)) := by
  have hev := CallF3.hev hC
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

omit [Who] in
theorem anns_tail_of_D3 {ha : Bool} (anns : List (annotation dtyp))
    (h : anns.all (fun | ANN_tail Tail => !ha | ANN_tail Notail => true | _ => false) = true) :
    anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true := by
  rw [List.all_eq_true] at h ⊢
  intro a hm
  have := h a hm
  rcases a <;> simp_all
  rename_i t; cases t <;> simp_all <;> exact absurd (h _ hm) (by simp)

/-- **A direct call of F3** (`InstrF2.call_sim2` with `callOkD3`, `argsOk3`): arguments read by
`atomVal3`, related at `μ.ι`, and with empty checks at the call state (`CallF3`). The result's
checks at the return state are the continuation's premise (`PlainVS`). That premise is easy to
meet only because F3 has no pointer results (`FragmentX`'s `protoX`, D-0001; pointer results are
F6's), so every result is an integer or an aggregate of integers (`plainVS_of_plainV`). The F6 lift
needs more: a pointer returned into the callee's popped frame keeps its block's record (`CodeKeep`
(2)), so `PlainVS` would still hold at the return state, but the pointer is not a `LiveStackPtr`,
so the caller's `LocalsLive` fails at the resume. -/
theorem call_sim3 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {id : instr_id} {dt : dtyp} {fe : exp dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call}
    {defs : List function_id} {ha : Bool} {s₀ : St} {ex : Option local_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hL : LocalsLive μ s₀.mem ex l ρ) (hwf : 0 < s₀.mem.blocks.size)
    (hI : Equiv.Corr.InstRel m sc id (.INSTR_Call (dt, fe) args anns obs) md (.call c))
    (hF : Equiv.Corr.callOkD3 defs ha id (.INSTR_Call (dt, fe) args anns obs) = true)
    (hk : args.all (fun p => argOk3 p.1) = true) (hxa : ∀ p ∈ args, NotArgv ex p.1.2)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    (hM : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
      fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {}) (hnd : m.decls.size = 0)
    (hni : defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true) :
    ∃ (s : string) (g : FnId) (fn : Func) (dvs : List dvalue) (ws : List Val)
      (post : exc ⊕ dvalue → CFGtop Unit),
      fe = .EXP_Ident (.ID_Global (.Name s)) ∧ obs = [] ∧
      c.callee = .defined g ∧ m.funcs[g]? = some fn ∧ string.ofString fn.name = s ∧
      TyRel dt c.fty.ret ∧ c.tail ≠ .musttail ∧ (c.tail = .tail → ha = false) ∧
      args.mapM (fun p => atomVal3 l (some p.1.1) p.1.2) = some dvs ∧
      dvs.length = args.length ∧ ws.length = c.args.length ∧
      fn.ty = c.fty ∧ c.fty.params = c.args.map (·.ty) ∧ c.fty.varargs = false ∧
      (∀ (j : Nat) (p : (dtyp × exp dtyp) × List param_attr) (a : LLVM2Lean.IR.Arg) (dv : dvalue)
          (w : Val),
        args[j]? = some p → c.args[j]? = some a → dvs[j]? = some dv → ws[j]? = some w →
        TyRel p.1.1 a.ty ∧ ValRel μ.ι p.1.1 dv w ∧ Equiv.Corr.OpdRel m sc p.1.1 p.1.2 a.val ∧
        atomVal3 l (some p.1.1) p.1.2 = some dv ∧ (Opd.eval ρ a.val : M Val) = pure w ∧
        PtrShape s₀ p.1.1 w) ∧
      CallF3 (o := o) m ρ c g fn ws s₀ ∧
      -- Vellvm: up to the call event, and back
      (∀ {R O : Type} (r : Runner R O) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
          (k : Unit → CFGtop R) (st : FusedS) (fv : dvalue),
        locals st = l → Maps.lookup (Name s) (globals st) = some fv →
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
  simp only [Equiv.Corr.callOkD3, Bool.and_eq_true] at hF
  obtain ⟨⟨⟨⟨hdc, -⟩, hFa⟩, hann⟩, hrt⟩ := hF
  obtain ⟨g, fn, hcg, hg, hnm⟩ : ∃ g fn, c.callee = .defined g ∧ m.funcs[g]? = some fn ∧
      string.ofString fn.name = s := by
    clear hA hrs hty hsh
    generalize c.callee = ce at hcal ⊢
    cases hcal with
    | defined hg hnm => exact ⟨_, _, rfl, hg, hnm⟩
    | external hd _ => simp [hnd] at hd
    | intrinsic hi =>
      exfalso
      have hin := List.all_eq_true.1 hni _ (List.elem_iff.1 hdc)
      unfold Equiv.Corr.memIntr? at hi
      simp only [Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic] at hin
      split at hi <;> simp_all
  obtain ⟨hva, hret, hpar⟩ := Equiv.Sim.Call.callTyRel_defined hty hcg
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = none := by
    rw [hcg] at hint; exact Equiv.Corr.callNameOk_defined hint
  have hann' := anns_tail_of_D3 anns hann
  have hpa0 : args.all (fun p => p.2.isEmpty) = true := by
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this
    exact this.2
  have hFt : args.all (fun p => Equiv.Corr.tatomD3 p.1 && argOk3 p.1) = true := by
    rw [List.all_eq_true] at hFa hk ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this ⊢
    exact ⟨this.1, hk p hp'⟩
  rw [hcg] at hA hrs
  have hc : ∀ a ∈ c.args, Opd.check m Γ a.val a.ty = .ok () := fun a ha =>
    hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
  obtain ⟨dvs, ws, hvs, hl1, hl2, hp⟩ := args_sim3 (o := o) hE hL hwf hA hFt hxa hc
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
  have hCF : CallF3 (o := o) m ρ c g fn ws s₀ :=
    { callee := hcg, func := hg, fty := hfty, varargs := hva, argAttrs := hat, attrs := hattrs,
      retAttrs := hrattrs, md := hmd, cc := hcc, fnParams := hfp, fnRet := hfr, len := hl2,
      eval := fun j a w ha hw' => by
        have hja : j < c.args.length := (List.getElem?_eq_some_iff.1 ha).1
        have hjd : j < dvs.length := by omega
        have hjv : j < args.length := by omega
        exact (hp j _ a _ w (List.getElem?_eq_getElem hjv) ha (List.getElem?_eq_getElem hjd) hw').1,
      plain := hplain }
  refine ⟨s, g, fn, dvs, ws, Equiv.Sim.Call.callPost id dt anns md, rfl, rfl, hcg, hg, hnm, hret, hmt,
    htha, hvs, hl1, hl2, hfty, hpar, hva, fun j p a dv w h1 h2 h3 h4 =>
      ⟨(hp j p a dv w h1 h2 h3 h4).2.1, (hp j p a dv w h1 h2 h3 h4).2.2.1,
        (hp j p a dv w h1 h2 h3 h4).2.2.2.2.1, (hp j p a dv w h1 h2 h3 h4).2.2.2.2.2.1,
        (hp j p a dv w h1 h2 h3 h4).1, (hp j p a dv w h1 h2 h3 h4).2.2.2.2.2.2⟩, hCF, ?_, ?_, ?_, ?_, rfl⟩
  · intro R O r va k st fv hl hfv
    subst hl
    exact VRun_call_to_event3 r id dt s args anns md va hint hpa hfa k st dvs fv hvs hfv
  · intro R O r k st v
    exact Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv k st v
  · intro htl cfg call f caller lb k
    exact blockStep_call3 (cfg := cfg) (call := call) (f := f) (caller := caller) (lb := lb) (k := k)
      hCF htl hmt
  · intro htl cfg call f caller lb k hcb
    exact blockStep_call3_tail (cfg := cfg) (call := call) (f := f) (caller := caller) (lb := lb)
      (k := k) hCF htl hcb

end CallL

end Equiv.Sim.CallF3
