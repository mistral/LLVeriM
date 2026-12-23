import Equiv.Whole.F6TypingLocalsFit
import Equiv.Whole.PrefixLockLibBodyRet
import Equiv.Whole.PrefixLockLibIoHead
import Equiv.Whole.PrefixLockLocalsStep
import Equiv.Whole.PrefixLockRetResume
import Equiv.Whole.F6Heads
import Equiv.Whole.InF5Facts
import Equiv.Sim.OpdF5

/-!
# `LibResultLeaf`'s `puts`/`putchar` arm

`libResult_io` is `LibResultLeaf` (`F6TypingLocalsFit`) at a head that is not one of Vellvm's
intrinsics (`libIntr? = none`), so the step is `LibCallStep.io`.

* **Locals.** The route of `ArgvSealedStepF6.locals_io`: the
  call's arguments are F5 atoms (`callOkD5_parts`), whose evaluation keeps the state (`StO`,
  `stO_callArgs5`); the callee is the library function bound in `F` (`libTable_lib`); the call
  event's continuation writes the result (`libIo_head_of_pin`: `y.st = callWrite id v s''`), and the
  library body keeps the top frame (`libBody_top`), so `locals y.st = locals (callWrite id v x.st)`.
  The `StO` helpers are copies of `ArgvSealedStepF6`'s private ones.
* **The result fits.** `puts`/`putchar` return `DVALUE_I 8 _` (`retO_i8_puts`/`_putchar`). The
  call's type is `i32`: the source call is `callX 6` (`FactsF6.instrX6_of_mem`), whose `sigX` matches
  the callee's prototype, a declaration's (a definition never has a declared name, `fxfr?`'s
  `names.Nodup`), which `declOk` pins to `libDecls`' `i32 (...)` (`io_ret_i32`). `fitsD` at a
  non-pointer base type admits every base value but pointers and `DVALUE_B`, so
  `fitsD (DTYPE_I 32) (DVALUE_I 8 _)` holds (by `rfl`): `fitsD` does not compare widths.
-/

namespace Equiv.Whole.F6Typing.LibResIo

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Syntax.RawIdMaps
open Equiv.Corr (lower)
open Equiv.Whole.RunHypF3 (FTab VPos VFrm VStep EvalTo isCall)
open Equiv.Whole.GlueF4 (libIntr? libIO? LibCallStep)
open Equiv.Whole.F6 (Reach6 VStep6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

section IoArgs
open Equiv.Whole.PrefixLockLibBodyRet (StO StO.of_NFS StO.bind NFS RetO RetO.bind RetO.ret RetO.true RetO.map RetO.raise RetO.raiseUB)
open Equiv.Whole.PrefixLockLibBodyTail (OutTo.tau_ret_inv OutTo.ret_ret)
open Equiv.Sim.VInstr (VRun VRun_ret VRun_bind lrE glE locals globals)
open Vellvm.Semantics.Handlers.Local Vellvm.Semantics.Handlers.Intrinsics
set_option linter.unusedSimpArgs false

private theorem stO_lread (ctx : CallE ~> CFGtop) (x : raw_id) : StO ctx (Vis (lrE x) Ret) := by
  intro s s1 v w h
  cases hl : Maps.lookup x (locals s) with
  | some u =>
    rw [Equiv.Sim.VInstr.VRun_read ctx x Ret s u hl, VRun_ret] at h
    cases OutTo.ret_ret (OutTo.tau_ret_inv (OutTo.tau_ret_inv (OutTo.tau_ret_inv h))); rfl
  | none =>
    obtain ⟨m, ⟨f, stk⟩, g⟩ := s
    simp only [locals] at hl
    simp only [VRun, lrE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
      interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_local, on_ls,
      Vellvm.Semantics.Handlers.Stack.handle_local_stack,
      ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger] at h
    simp only [handle_local_debug, update_locals_ref, handle_local, hl, raise, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, ITree.pure_eq, ITree.bind_eq, bind_ret_l, bind_vis, bind_bind,
      ITree.stateT_bind_app, ITree.stateT_pure_app] at h
    exact (Equiv.Whole.PrefixLockLibCallIo.not_outTo_empty _ _ h).elim

private theorem stO_gread (ctx : CallE ~> CFGtop) (x : raw_id) : StO ctx (Vis (glE (GlobalRead x)) Ret) := by
  intro s s1 v w h
  cases hl : Maps.lookup x (globals s) with
  | some u =>
    rw [Equiv.Sim.VInstr.VRun_gread ctx x Ret s u hl, VRun_ret] at h
    cases OutTo.ret_ret (OutTo.tau_ret_inv (OutTo.tau_ret_inv (OutTo.tau_ret_inv h))); rfl
  | none =>
    obtain ⟨m, ls, g⟩ := s
    simp only [globals] at hl
    simp only [VRun, glE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
      interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_global, on_genv,
      ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger] at h
    simp only [Vellvm.Semantics.Handlers.handle_global_debug, Vellvm.Semantics.Handlers.handle_global,
      Vellvm.Semantics.Handlers.update_globals_ref, hl, raise, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, ITree.pure_eq, ITree.bind_eq,
      bind_ret_l, bind_vis, bind_bind, ITree.stateT_bind_app, ITree.stateT_pure_app] at h
    exact (Equiv.Whole.PrefixLockLibCallIo.not_outTo_empty _ _ h).elim

private theorem stO_ret (ctx : CallE ~> CFGtop) {X : Type} (x : X) : StO ctx (Ret x : CFGtop X) :=
  StO.of_NFS ctx (.ret x)

private theorem stO_eou (ctx : CallE ~> CFGtop) {X : Type} (r : Vellvm.Semantics.EOU.EOU X) :
    StO ctx (EOU_to_itree r : CFGtop X) :=
  StO.of_NFS ctx (Equiv.Whole.PrefixLockLibBodyRet.NFS.eou r)

open Equiv.Sim.InstrF2 Equiv.Sim.VInstr in
mutual
private theorem stO_atom5 (ctx : CallE ~> CFGtop) (gl : List global_id) (dt : dtyp) (e : exp dtyp)
    (h : Equiv.Corr.atomD5 gl e = true) : StO ctx (denote_exp' (some dt) e) := by
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g => rw [Equiv.Sim.Call.denote_exp'_global]; exact stO_gread ctx g
    | ID_Local x => rw [denote_exp'_local]; exact stO_lread ctx x
  | EXP_Integer n => rw [denote_exp'_int]; exact stO_eou ctx _
  | EXP_Float f => rw [Equiv.Sim.OpdF5.denote_exp'_float]; exact stO_eou ctx _
  | EXP_Bool b => cases b
                  · rw [denote_exp'_false]; exact stO_ret ctx _
                  · rw [denote_exp'_true]; exact stO_ret ctx _
  | EXP_Null => rw [Equiv.Sim.InstrF3.denote_exp'_null]; exact stO_ret ctx _
  | EXP_Zero_initializer => rw [denote_exp'_zero]; exact stO_eou ctx _
  | EXP_Undef => rw [denote_exp'_undef]; exact stO_ret ctx _
  | EXP_Poison => rw [denote_exp'_poison]; exact stO_ret ctx _
  | EXP_Struct es =>
    rw [denote_exp'_struct]
    exact StO.bind (stO_atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => stO_ret ctx _
  | EXP_Array es =>
    rw [denote_exp'_array]
    exact StO.bind (stO_atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => stO_ret ctx _
  | EXP_Vector es =>
    rw [denote_exp'_vector]
    exact StO.bind (stO_atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => stO_ret ctx _
  | EXP_Cstring es =>
    rw [denote_exp'_cstring]
    exact StO.bind (stO_atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => stO_ret ctx _
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at h
private theorem stO_atom5L (ctx : CallE ~> CFGtop) (gl : List global_id) (es : List (dtyp × exp dtyp))
    (h : Equiv.Corr.atomD5L gl es = true) :
    StO ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) := by
  match es, h with
  | [], _ => simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]; exact stO_ret ctx _
  | (t, e) :: es, h =>
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at h
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact StO.bind (stO_atom5 ctx gl t e h.1.2) fun _ =>
      StO.bind (stO_atom5L ctx gl es h.2) fun _ => stO_ret ctx _
end

private theorem stO_callArgs5 (ctx : CallE ~> CFGtop) (gl : List global_id) (msg : string) :
    ∀ (args : List ((dtyp × exp dtyp) × List param_attr)),
    args.all (fun p => Equiv.Corr.tatomD5 gl p.1 && p.2.all Equiv.Corr.immargD) = true →
    StO ctx (denote_call_args args msg)
  | [], _ => by
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]; exact stO_ret ctx _
  | ((t, e), at') :: args, hA => by
    simp only [List.all_cons, Bool.and_eq_true] at hA
    obtain ⟨⟨hte, hat⟩, hA⟩ := hA
    have hat' : at'.all Equiv.Corr.memIntrAttrOk = true := by
      rw [List.all_eq_true] at hat ⊢; intro a ha; have := hat a ha
      cases a <;> simp_all [Equiv.Corr.immargD, Equiv.Corr.memIntrAttrOk]
    have ih := stO_callArgs5 ctx gl msg args hA
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind,
      Equiv.Sim.VIntr.apply_attrs_immarg _ hat', bind_ret_l] at ih ⊢
    exact StO.bind (stO_atom5 ctx gl t e
      (by simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at hte; exact hte.2)) fun _ =>
      StO.bind ih fun _ => stO_ret ctx _
/-- The postcondition of `puts`/`putchar`'s body: a returned value is an `i8`. -/
def I8R (y : exc ⊕ dvalue) : Prop :=
  ∀ v, y = .inr v → ∃ n, v = DVALUE_Base (DVALUE_I 8 n)

theorem retO_i8_puts (ctx : CallE ~> CFGtop) (cc : cconv) (dt : dtyp) (args : List (dtyp × dvalue)) :
    RetO ctx I8R (Vellvm.Semantics.Libraries.puts_denotation cc dt args) := by
  unfold Vellvm.Semantics.Libraries.puts_denotation
  dsimp only
  split
  · refine RetO.map (Q := fun v => ∃ n, v = DVALUE_Base (DVALUE_I 8 n)) _ ?_
      fun _ hx v hv => by cases hv; exact hx
    split
    · simp only [ITree.bind_eq, ITree.pure_eq]
      refine RetO.bind (RetO.true ctx _) fun _ _ => ?_
      refine RetO.bind (RetO.true ctx _) fun _ _ => ?_
      refine RetO.bind (RetO.true ctx _) fun _ _ => ?_
      exact RetO.ret ctx ⟨_, rfl⟩
    · exact RetO.raiseUB ctx _
  · exact RetO.raise ctx _

theorem retO_i8_putchar (ctx : CallE ~> CFGtop) (cc : cconv) (dt : dtyp)
    (args : List (dtyp × dvalue)) :
    RetO ctx I8R (Vellvm.Semantics.Libraries.putchar_denotation cc dt args) := by
  unfold Vellvm.Semantics.Libraries.putchar_denotation
  dsimp only
  split
  · refine RetO.map (Q := fun v => ∃ n, v = DVALUE_Base (DVALUE_I 8 n)) _ ?_
      fun _ hx v hv => by cases hv; exact hx
    split
    · split
      · simp only [ITree.bind_eq, ITree.pure_eq]
        exact RetO.bind (RetO.true ctx _) fun _ _ => RetO.ret ctx ⟨_, rfl⟩
      · exact RetO.raiseUB ctx _
    · exact RetO.raiseUB ctx _
  · exact RetO.raise ctx _

end IoArgs

/-! ## The call's type -/

section Ty
open Equiv.Fragment Equiv.FragX
open Equiv.Corr.FactsF6 (envOf)
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Semantics.TopLevel

/-- Every declaration of an `InF6` program passes `declOk` (`fxfr?`'s top-level-entity check). -/
theorem declOk_of_inF6 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) :
    ∀ d ∈ decls p, declOk p d = true := by
  intro d hd
  unfold Equiv.Fragment.InF6 Equiv.FragX.f6? Equiv.FragX.f6fr? Equiv.FragX.fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  have := hp.1.1.1.1.1 _ (Equiv.Corr.LowerF4.mem_decls hd)
  simpa [tleX, tleOk] using this

/-- **A call of a declared `@puts`/`@putchar` of an `InF6` program is at `i32`**: its source is a
`callX 6` call, whose `sigX` matches the declaration's prototype (no definition has the name), and
`declOk` pins that to `libDecls`' `i32 (...)`. -/
theorem io_ret_i32 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {d : definition dtyp (cfg dtyp)} (hd : d ∈ (lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {iid : instr_id} {dt : dtyp} {n : string}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : List (metadata dtyp)}
    (hi : ((iid, INSTR_Call (dt, EXP_Ident (ID_Global (Name n))) args anns obs), md) ∈ b.blk_code)
    (hpn : (string.eqb n (string.ofString "puts") || string.eqb n (string.ofString "putchar")) = true)
    (hdecl : (lower p).m_declarations.any (fun d => decide (dc_name d = Name n)) = true) :
    dt = DTYPE_Base (DTYPE_I 32) := by
  obtain ⟨ha, iid0, i0, hx, heq⟩ := Equiv.Corr.FactsF6.instrX6_of_mem hp hd hb hi
  have hgn : Name n = nm "puts" ∨ Name n = nm "putchar" := by
    rcases Bool.or_eq_true_iff.1 hpn with h | h
    · exact .inl (congrArg Name (Equiv.Whole.PrefixLockLocalsStep.string_eqb_true h))
    · exact .inr (congrArg Name (Equiv.Whole.PrefixLockLocalsStep.string_eqb_true h))
  have hnd : Name n ∈ (decls p).map (·.dc_name) := by
    rw [← Equiv.Corr.LowerF4.declNamesD_lower]
    obtain ⟨d1, hd1, he⟩ := List.any_eq_true.1 hdecl
    exact List.mem_map.2 ⟨d1, hd1, (of_decide_eq_true he)⟩
  cases i0 with
  | INSTR_Call fn args0 anns0 obs0 =>
    have hcx : callX 6 (envOf p) ha iid0 (INSTR_Call fn args0 anns0 obs0) = true := by
      simp only [instrX, Bool.or_eq_true, Bool.and_eq_true] at hx
      rcases hx with (h | h) | ⟨-, h⟩
      · cases iid0 <;> simp [instrOk] at h
      · cases iid0 <;> exact h
      · cases iid0 <;> simp [instrF3] at h
    rcases fn with ⟨t0, f0⟩
    cases f0 <;> try (simp [callX] at hcx; done)
    rename_i idt; cases idt <;> try (simp [callX] at hcx; done)
    rename_i g
    simp only [resolve_instr, tfmap, instr.INSTR_Call.injEq] at heq
    obtain ⟨hfn, -, -, -⟩ := heq
    simp only [Prod.mk.injEq] at hfn
    obtain ⟨hdt, hf⟩ := hfn
    have hg' : (EXP_Ident (ID_Global (Name n)) : exp dtyp) = EXP_Ident (ID_Global g) := by
      rw [hf, ft_exp]; rfl
    have hg : g = Name n := by injection hg' with h; injection h with h; exact h.symm
    subst hg
    simp only [callX, Bool.and_eq_true] at hcx
    obtain ⟨⟨⟨⟨⟨⟨⟨hs, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hcx
    have hnodup : (defNames p ++ (decls p).map (·.dc_name)).Nodup := by
      have h := hp
      unfold Equiv.Fragment.InF6 Equiv.FragX.f6? Equiv.FragX.f6fr? Equiv.FragX.fxfr? at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact (List.nodup_append.1 h.1.1.1.2).1
    have hnotdef : Name n ∉ defNames p := fun hm =>
      (List.nodup_append.1 hnodup).2.2 _ hm _ hnd rfl
    have hdefs : (defSigs p).find? (fun d => d.1 == Name n) = none := by
      rw [List.find?_eq_none]
      intro z hz he
      simp only [beq_iff_eq] at he
      simp only [defSigs, List.mem_map] at hz
      obtain ⟨d0, hd0, rfl⟩ := hz
      apply hnotdef
      rw [Equiv.Corr.Lower.defNames_eq]; simp only at he; rw [← he]; exact List.mem_map_of_mem hd0
    simp only [envOf, List.find?_append, hdefs, Option.none_or] at hs
    cases hfd : (decls p).map (fun d => (d.dc_name, d.dc_type)) |>.find? (fun d => d.1 == Name n) with
    | none => rw [hfd] at hs; cases hs
    | some y =>
      rw [hfd] at hs
      rcases y with ⟨yn, ft⟩
      simp only at hs
      have hm := List.mem_of_find?_eq_some hfd
      have he := List.find?_some hfd
      simp only [beq_iff_eq] at he
      simp only [List.mem_map] at hm
      obtain ⟨d0, hd0, hd0e⟩ := hm
      simp only [Prod.mk.injEq] at hd0e
      obtain ⟨hyn, hft⟩ := hd0e
      subst hyn hft
      have hok := declOk_of_inF6 hp d0 hd0
      simp only [declOk, Bool.and_eq_true] at hok
      have hok := hok.1.1.1.1.1
      have hr : ∀ r, tyEq (TYPE_I 32) r = true → tyEq r t0 = true → t0 = TYPE_I 32 := by
        intro r h1 h2
        cases r <;> simp [tyEq] at h1
        subst h1
        cases t0 <;> simp [tyEq] at h2
        subst h2; rfl
      have hlib : ∃ ps, libDecls.find? (fun l => l.1 == d0.dc_name) =
          some (d0.dc_name, TYPE_Function (TYPE_I 32) ps false) := by
        rw [he]
        rcases hgn with hg | hg <;> rw [hg]
        · refine ⟨[TYPE_Pointer none], ?_⟩
          have : (nm "malloc" == nm "puts") = false := by decide +kernel
          have h2 : (nm "free" == nm "puts") = false := by decide +kernel
          simp only [libDecls, List.find?_cons, beq_self_eq_true, this, h2]
        · refine ⟨[TYPE_I 32], ?_⟩
          have : (nm "malloc" == nm "putchar") = false := by decide +kernel
          have h2 : (nm "free" == nm "putchar") = false := by decide +kernel
          have h3 : (nm "puts" == nm "putchar") = false := by decide +kernel
          simp only [libDecls, List.find?_cons, beq_self_eq_true, this, h2, h3]
      obtain ⟨ps, hlib⟩ := hlib
      rw [hlib] at hok
      simp only at hok
      have ht0 : t0 = TYPE_I 32 := by
        generalize d0.dc_type = ty at hok hs
        cases ty <;> simp at hok
        rename_i r ps' va
        simp only [sigX] at hs
        cases va <;> simp at hok hs
        exact hr r hok.1 hs.1
      rw [hdt, ht0, Equiv.Corr.typ_to_dtyp_I]
  | _ => simp [resolve_instr, tfmap] at heq

end Ty

/-! ## The arm -/

section Arm
open Equiv.Whole.PrefixLockLibBodyTail (OutTo.tau_ret_inv)

/-- **`LibResultLeaf` at a `puts`/`putchar` head** (`libIntr? = none`, so `LibCallStep.io`): the
step writes an `i8` result (`retO_i8_puts`/`_putchar`) to the call's id and keeps the other locals
(`ArgvSealedStepF6.locals_io`'s route), and the call is at `i32` (`io_ret_i32`), which an `i8`
fits. The `VStep` alternative of `VStep6` is empty here: `CallPin` pushes a caller, a
`LibCallStep` keeps the callers. -/
theorem libResult_io (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (F : FTab) (x y : VPos)
    (id : instr_id) (dt : dtyp) (fe : exp dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)) (md : List (metadata dtyp))
    (c : code dtyp) (_hC : Equiv.Corr.CorrP p m)
    (hp : Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) (_hTy : TyOkD (lower p) = true)
    (hR : Reach6 p F x) (_hFT : FrmTyped (lower p) x.top (Equiv.Sim.VInstr.locals x.st))
    (hcode : x.top.code = ((id, INSTR_Call (dt, fe) args anns obs), md) :: c)
    (hxy : VStep6 (lower p) F x y) (hlib : LibCallStep F x y)
    (hli : libIntr? ((id, INSTR_Call (dt, fe) args anns obs), md) = none) :
    ∃ v, fitsD dt v = true ∧ Equiv.Sim.VInstr.locals y.st =
      Equiv.Sim.VInstr.locals (Equiv.Sim.Call.callWrite id v x.st) := by
  have hp5 : Equiv.Fragment.InF5 p := hp.elim Equiv.Fragment.InF4.inF5 _root_.id
  have hp6 := Equiv.Fragment.InF5.inF6 hp5
  have hD : Equiv.Corr.InF5D (lower p) := Equiv.Corr.lower_F5 p hp5
  have hL := Equiv.Whole.PrefixLockRetResume.reach4_libTable (Equiv.Whole.F6.reach4_of_reach6 hR)
  obtain ⟨d, hd, b, hbk, hi⟩ :=
    Equiv.Whole.CallPremState.Reach4.head_mem (Equiv.Whole.F6.reach4_of_reach6 hR) hcode
  rcases hxy with ⟨⟨-, -, hP⟩ | ⟨-, hok⟩, -⟩
  · exfalso
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, hy⟩ := hP _ _ hcode rfl
    have hcs : y.callers = x.callers := by cases hlib <;> rfl
    rw [hy] at hcs; exact List.cons_ne_self _ _ hcs
  have hio := hok _ _ hcode hli
  obtain ⟨pt, n, dt0, cargs, anns0, obs0, md0, heqi, hpn, hdecl⟩ :=
    Equiv.Whole.PrefixLockLocalsStep.libIO?_inv hio
  simp only [Prod.mk.injEq, instr.INSTR_Call.injEq] at heqi
  obtain ⟨⟨h1, ⟨h2, h3⟩, h4, h5, h6⟩, h7⟩ := heqi
  subst h1 h2 h3 h4 h5 h6 h7
  have hdt := io_ret_i32 hp6 hd hbk hi hpn hdecl
  have hc5 := Equiv.Whole.InF5Facts.callOkD5_of_f5frD hD hd hbk hi ⟨_, _, _, _, rfl⟩
  have hmdp := (Equiv.Whole.InF5Facts.instrOkD5_of_f5frD hD hd hbk hi).2
  cases hlib with
  | intr fr i' c' cs s s' log log' n' hc hli' hrun hlog =>
    simp only at hcode; rw [hc] at hcode; cases hcode; rw [hli] at hli'; cases hli'
  | io fr i' c' cs s s1 s' log dt' cc fv args' kV ld bs hc hrun hni hlk hld =>
    simp only at hcode hL ⊢; rw [hc] at hcode; cases hcode
    obtain ⟨h1, k', h2, h3⟩ := hrun (Equiv.Sim.VInstr.VRunner (mcfg_ctx F) Unit) rfl
      (Equiv.Sim.VInstr.libCallLaw_VRunner _ _) Ret
    simp only [Equiv.Sim.VInstr.VRunner, Equiv.Sim.VInstr.VRun_ret, bind_ret_r] at h1 h2 h3
    have hO := Equiv.Whole.GlueF4.OutTo.pre (h1.trans h2) (.out (Equiv.Whole.GlueF4.OutTo.of_TauTo h3))
    have hie : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
        (EXP_Ident (ID_Global (Name n)) : exp dtyp) = none := hni
    simp only [denote_instr, hie, Equiv.Sim.Call.denote_exp'_global, Equiv.Sim.Call.call_eq,
      ITree.bind_eq, ITree.pure_eq] at hO
    have hGs := Equiv.Whole.PrefixLockLocalsStep.libTable_lib hL hpn hdecl
    have hP := Equiv.Whole.InF5Facts.callOkD5_parts hc5
    have hobs : obs = [] := List.isEmpty_iff.1 hP.obsEmpty
    subst hobs
    have hanns : anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true := by
      have h := hP.annsOk
      rw [List.all_eq_true] at h ⊢
      intro a ha; have h1 := h a ha
      cases a <;> first | rfl | (simp at h1) | skip
      all_goals (rename_i t; cases t <;> first | rfl | exact h1)
    have hfa := Equiv.Sim.Call.ann_fun_attributes_tail anns hanns
    have hra : (ann_ret_attributes anns).isEmpty = true := by
      rw [Equiv.Sim.Call.ann_ret_attributes_tail anns hanns]; rfl
    have hmd := Equiv.Whole.RelF4.LibInv.metadata_range_posOnly md hmdp
    rw [Equiv.Sim.Call.operand_bundles_nil, Equiv.Sim.VInstr.VRun_bind] at hO
    obtain ⟨⟨s2, vs⟩, w1, w2, h1, h2⟩ := Equiv.Whole.PrefixLockLibBodyTail.OutTo.bind_ret_inv hO
    have hs2 : s2.2 = s.2 := stO_callArgs5 _ _ _ args hP.argsOk s s2 vs w1 h1
    simp only [bind_ret_l] at h2
    simp only [hfa, Equiv.Sim.Call.check_call_return_args] at h2
    simp only [bind_vis, bind_ret_l] at h2
    obtain ⟨fv0, ld0, hfind, hld0, hlib0⟩ := hGs
    have hg : Maps.lookup (Name n) (Equiv.Sim.VInstr.globals s2) = some fv0 := by
      simp only [Equiv.Sim.VInstr.globals, hs2]; exact hfind
    rw [Equiv.Sim.VInstr.VRun_gread _ _ _ s2 fv0 hg] at h2
    have h3 := OutTo.tau_ret_inv (OutTo.tau_ret_inv (OutTo.tau_ret_inv h2))
    have hpin : Equiv.Whole.GlueF4.OutTo (Equiv.Sim.VInstr.VRun (mcfg_ctx F)
        (Vis (.inl1 (Call dt (anns_cconv anns) fv0 vs)) (Equiv.Sim.Call.callPost id dt anns md)) s2)
        w2 (Ret (s', ())) := by
      refine Eq.mp (congrArg (fun (k : exc ⊕ dvalue → CFGtop Unit) => Equiv.Whole.GlueF4.OutTo
        (Equiv.Sim.VInstr.VRun (mcfg_ctx F) (Vis (.inl1 (Call dt (anns_cconv anns) fv0 vs)) k) s2) w2
          (Ret (s', ()))) ?_) h3
      funext y
      unfold Equiv.Sim.Call.callPost
      simp only [hfa, ITree.pure_eq, bind_ret_l]
      cases id <;> (congr 1; funext r; rcases r with e | r <;> rfl)
    obtain ⟨w', s'', v, hB, hs'⟩ :=
      Equiv.Whole.PrefixLockLibIoHead.libIo_head_of_pin hfa hra hmd hld0 hpin
    have htop : s''.2.1.1 = s.2.1.1 := by
      rw [Equiv.Whole.PrefixLockLibBodyRet.libBody_top _ hlib0 _ _ _ hB, hs2]
    have hloc : Equiv.Sim.VInstr.locals s'' = Equiv.Sim.VInstr.locals s :=
      congrArg (·.stack_vars) htop
    obtain ⟨k, rfl⟩ : ∃ k, v = DVALUE_Base (DVALUE_I 8 k) := by
      rcases hlib0 with rfl | rfl
      · exact retO_i8_puts _ _ _ _ s2 s'' _ w' hB v rfl
      · exact retO_i8_putchar _ _ _ _ s2 s'' _ w' hB v rfl
    refine ⟨DVALUE_Base (DVALUE_I 8 k), by rw [hdt]; rfl, ?_⟩
    subst hs'
    cases id with
    | IId z => simp only [Equiv.Sim.Call.callWrite, Equiv.Sim.VInstr.locals_withLocals, hloc]
    | IVoid _ => exact hloc

end Arm

end Equiv.Whole.F6Typing.LibResIo
