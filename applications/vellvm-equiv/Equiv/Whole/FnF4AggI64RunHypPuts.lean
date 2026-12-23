import Equiv.Whole.FnF4AggI64RunHypRun
import Equiv.Whole.FnF4ExamplesRecurse
import Equiv.Whole.FnF4VEnt
import Equiv.Whole.FreeF4Start

/-!
# `@h0(i64 7)` never calls `puts` (clause `c_putsByte`)

`@h0`'s only calls are `malloc`, `llvm.memcpy.p0.p0.i64` and `free` (`h0_code`). The two calls
with one argument, the shape `BadPutsByte` asks for, are `malloc` and `free`. Both are intrinsics
declared in `lower i64P`, which `build_global_environment` leaves unbound
(`interpreter_call_entry_F4_runs`), and `VStep4` keeps the global environment. Reading an unbound
global raises (`handle_global`), so the callee evaluates to no value: no `EvalTo` holds.
-/

namespace Equiv.Whole.FnF4AggI64RunHypPuts

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.LLVMEvents Vellvm.Semantics.Denotation
open Vellvm.Semantics.EOU Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Whole Equiv.Whole.FnF4 Equiv.Whole.FnF4AggI64Examples Equiv.Whole.FnF4AggI64RunHypPos
open Equiv.Whole.FnF4AggI64RunHypRun
open ITree Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Sim.VInstr
open Equiv.Whole.FnF4Examples.RecurseRH (StuckV)
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- A read of an unbound global is stuck (`handle_global` raises). -/
theorem VRun_gread_none (ctx : CallE ~> CFGtop) {R : Type} (x : raw_id) (k : dvalue → CFGtop R)
    (s : FusedS) (h : Maps.lookup x (globals s) = none) :
    StuckV (VRun ctx (Vis (glE (GlobalRead x)) k) s) := by
  obtain ⟨m, ls, g⟩ := s
  simp only [globals] at h
  simp only [VRun, glE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
    interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_global, on_genv,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger]
  simp only [Vellvm.Semantics.Handlers.handle_global_debug, Vellvm.Semantics.Handlers.handle_global,
    Vellvm.Semantics.Handlers.update_globals_ref, h, ITree.pure_eq, ITree.bind_eq, bind_ret_l,
    ITree.stateT_bind_app, ITree.stateT_pure_app]
  simp only [raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  refine ⟨_, _, _, ?_, rfl⟩; intro x; exact nomatch x

/-- An unbound global evaluates to no value. -/
theorem not_evalTo_global {F : FTab} {s : FusedS} {x : raw_id} {v : dvalue}
    (h : Maps.lookup x (globals s) = none) : ¬ EvalTo F none (EXP_Ident (ID_Global x)) s v := by
  intro he
  have h1 := he (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  simp only [VRunner, Equiv.Sim.Call.denote_exp'_global, bind_vis, bind_ret_l, VRun_ret] at h1
  obtain ⟨X, e, k, -, hst⟩ := VRun_gread_none (mcfg_ctx F) x (fun _ => Ret ()) s h
  rw [hst] at h1
  exact Equiv.Whole.GlueExamples.TauTo_ret_vis h1 (.refl _)

set_option maxRecDepth 100000 in
theorem decl_malloc : ∃ d ∈ (Equiv.Corr.lower i64P).m_declarations,
    dc_name d = Name (string% "malloc") ∧
    Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true := by
  rw [lower_i64]
  exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by decide +kernel,
    by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem decl_free : ∃ d ∈ (Equiv.Corr.lower i64P).m_declarations,
    dc_name d = Name (string% "free") ∧
    Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true := by
  rw [lower_i64]; exact ⟨_, List.mem_cons_self, by decide +kernel, by decide +kernel⟩

/-- **The call's entry state leaves `malloc` and `free` unbound.** -/
theorem vPreCall_unbound {s0 : FusedS} (hV : VPreCall (Equiv.Corr.lower i64P) s0) :
    Maps.lookup (Name (string% "malloc")) s0.2.2 = none ∧
    Maps.lookup (Name (string% "free")) s0.2.2 = none := by
  have hp := inF4_i64
  have hd := Equiv.Corr.lower_F4 i64P hp
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp corrP_i64
  have hal : ∀ g ∈ (Equiv.Corr.lower i64P).m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ (Equiv.Corr.lower i64P).m_globals,
      dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Ops.MemInvInitF4.dtyp_eqb_void_of_ok (hM.ok g hg)
  have hdf : h0Df ∈ (Equiv.Corr.lower i64P).m_definitions := by rw [lower_i64, fdefs]; simp
  obtain ⟨-, -, s0', -, -, -, -, -, -, -, -, hint, -, -, -, -, hTop⟩ :=
    Equiv.Ops.MainEntryF4.interpreter_call_entry_F4_runs (Vellvm.Semantics.TopLevel.link_all [i64P] []) (Equiv.Corr.lower i64P)
      h0Df rfl (Equiv.Whole.BaFX.mcfg_ba_F4 i64P hp) (Equiv.Whole.EntryF4.nodup_of_F4D hd)
      (Equiv.Whole.HniFX.hni_of_F4 i64P hp) hal hv (fun g => Equiv.Ops.GInitF4.iniOf g)
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hdf s64 _ rfl argsV7
  cases vPreCall_det hV hTop
  obtain ⟨d1, hd1, hn1, hi1⟩ := decl_malloc
  obtain ⟨d2, hd2, hn2, hi2⟩ := decl_free
  exact ⟨hn1 ▸ hint d1 hd1 hi1, hn2 ▸ hint d2 hd2 hi2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **No position of `@h0(i64 7)`'s run calls `puts`.** -/
theorem not_badPutsByte_h0 (F : FTab) (x : VPos) (h : Reach4Call i64P s64 "h0" argsV7 F x) :
    ¬ BadPutsByte F x := by
  rintro ⟨iid, dt, f, t, e, pa, anns, obs, md, c, fv, sp, k, d, hc, hf, -⟩
  obtain ⟨fv0, a', s0, x0, -, hE, hS, hV, rfl⟩ := h
  obtain ⟨hm, hfr⟩ := vPreCall_unbound hV
  obtain ⟨va, σ2, rfl⟩ := h0_entry hE
  have hg : x.st.2.2 = s0.2.2 := hS.genv_eq
  obtain ⟨-, -, -, j, hj, hcj, -⟩ := h0pos_steps (h0pos_entry _ _) hS
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18,
    hc0, -, -, -, -, -, hq⟩ := h0_code
  have hc0' : (entryFrm h0Df h0B0 (some va)).code = _ := hc0
  rw [hc0', hc] at hcj
  have hq15 := (hq i15 (by simp)).1; have hq16 := (hq i16 (by simp)).1
  have hq17 := (hq i17 (by simp)).1; have hq18 := (hq i18 (by simp)).1
  have hglob : ∀ y, Maps.lookup y s0.2.2 = none → f ≠ EXP_Ident (ID_Global y) := by
    rintro y hy rfl
    exact not_evalTo_global (by simp only [globals]; rw [hg]; exact hy) hf
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨
        j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
  all_goals simp only [List.drop, List.cons.injEq] at hcj
  all_goals first
    | (cases hcj; done)
    | (obtain ⟨h1, -⟩ := hcj; subst h1; simp [isCall] at hq15 hq16 hq17 hq18; done)
    | (simp only [Prod.mk.injEq] at hcj; obtain ⟨⟨⟨-, h1⟩, -⟩, -⟩ := hcj; cases h1; done)
    | (simp only [Prod.mk.injEq] at hcj; obtain ⟨⟨⟨-, h1⟩, -⟩, -⟩ := hcj; cases h1; exact hglob _ hm rfl)
    | (simp only [Prod.mk.injEq] at hcj; obtain ⟨⟨⟨-, h1⟩, -⟩, -⟩ := hcj; cases h1; exact hglob _ hfr rfl)

/-- A head that is not a call is not a `free` head. -/
theorem headFree_of_noCall {x : VPos} {i : VInstrT} {c : code dtyp} (hc : x.top.code = i :: c)
    (hi : isCall i = false) : headFree x = none := by
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  simp only [headFree, hc]
  cases ins <;> simp_all [isCall]

/-- The `free(%h6)` instruction of `@h0`, with its metadata. -/
abbrev freeH6 (m : List (metadata dtyp)) : VInstrT := ((IVoid 4, iFree), m)

/-- **`c_free` from the liveness of `%h6`** at the `free` head. The one fact used is what `H0St`
gives at `k = 13`: there `%h6` is a pointer to the start of a live heap block of its own
allocation. Every other head of `@h0` is not a `free` (`headFree = none`). -/
theorem not_badFree_h0_of
    (hLive : ∀ F x m c, Reach4Call i64P s64 "h0" argsV7 F x → x.top.code = freeH6 m :: c →
      ∃ a aid, Maps.lookup (Name (string% "h6")) (locals x.st) =
          some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ LiveHeapStart x.st.1 a aid)
    (F : FTab) (x : VPos) (h : Reach4Call i64P s64 "h0" argsV7 F x) : ¬ BadFree F x := by
  intro hB
  have hh0 := hB
  obtain ⟨t, e, v, addr, hh, -⟩ := hh0
  have h' := h
  obtain ⟨fv0, a', s0, x0, -, hE, hS, hV, rfl⟩ := h'
  obtain ⟨va, σ2, rfl⟩ := h0_entry hE
  obtain ⟨-, -, -, j, hj, hcj, -⟩ := h0pos_steps (h0pos_entry _ _) hS
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18,
    hc0, -, -, -, -, -, hq⟩ := h0_code
  have hc0' : (entryFrm h0Df h0B0 (some va)).code = _ := hc0
  rw [hc0'] at hcj
  have hq15 := (hq i15 (by simp)).1; have hq16 := (hq i16 (by simp)).1
  have hq17 := (hq i17 (by simp)).1; have hq18 := (hq i18 (by simp)).1
  by_cases h13 : j = 13
  · subst h13
    obtain ⟨a, aid, hy, hl⟩ := hLive F _ m14 _ h hcj
    exact Equiv.Whole.FreeF4Examples.not_badFree_live (n := 4) hcj hy hl hB
  · exfalso
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl :
        j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨
          j = 11 ∨ j = 12 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
    all_goals simp only [List.drop] at hcj
    all_goals first
      | (rw [headFree_of_noCall hcj (by first | exact hq15 | exact hq16 | exact hq17 | exact hq18)]
          at hh; cases hh; done)
      | (simp only [headFree, hcj] at hh; cases hh; done)
      | (have hF : isFreeExp (EXP_Ident (ID_Global (Name (string% "malloc")))) = false := by
            decide +kernel
         simp only [headFree, hcj, hF] at hh; cases hh)

/-! ## `c_intrAccess`: the `memcpy` at `k = 8` -/

/-- A head that is not a call is not a memory-intrinsic head. -/
theorem headMemIntr_of_noCall {x : VPos} {i : VInstrT} {c : code dtyp} (hc : x.top.code = i :: c)
    (hi : isCall i = false) : headMemIntr x = none := by
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  simp only [headMemIntr, hc]
  cases ins <;> simp_all [isCall]

/-- The `memcpy(%h6, @g1, 8)` instruction of `@h0`, with its metadata. -/
abbrev cpyH6 (m : List (metadata dtyp)) : VInstrT := ((IVoid 2, iCpy), m)

/-- **An access of `8` bytes that `BadIntrAccess` allows** at `x`, through a pointer into the
allocation `aid` at `addr`: the bytes stay in `[0, 2^64)` and inside `logG`'s entry for `aid`, and,
for a write, `aid` is no `constant` global's allocation. -/
def AccOk8 (q : mcfg dtyp) (x : VPos) (w : Bool) (addr : Z) (aid : N) : Prop :=
  0 ≤ addr.toInt ∧ addr.toInt + 8 ≤ 2 ^ 64 ∧
  (∃ le, logG q x aid = some le ∧ le.base = addr ∧ 8 ≤ le.size.toNat) ∧
  (w = true → ∀ g ∈ q.m_globals, g.g_constant = true → ∀ gv gaddr,
    Maps.lookup g.g_ident (globals x.st) = some gv → ptrOf gv ≠ some (gaddr, aid))

theorem len8_unsigned :
    (dvalue_base_int_unsigned (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 8))).toInt = 8 := by decide +kernel

theorem atom_dec8 (l : _) : atomVal l (some i64) (dec Decimal.Nil.D8) =
    some (DVALUE_Base (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 8))) := by
  with_unfolding_all rfl

theorem not_bad_of_accOk8 {q : mcfg dtyp} {x : VPos} {w : Bool} {addr : Z} {aid : N}
    (h : AccOk8 q x w addr aid) :
    ¬ ((¬ (0 ≤ addr.toInt ∧ addr.toInt + 8 ≤ 2 ^ 64)) ∨
     (∃ le, logG q x aid = some le ∧
       Equiv.Whole.RunHypF3.inAlloc (addr.toInt - le.base.toInt) (8 : Int).toNat le.size.toNat = false) ∨
     (w = true ∧ ∃ (g : global dtyp) (gv : dvalue) (gaddr : Z),
       g ∈ q.m_globals ∧ g.g_constant = true ∧ Maps.lookup g.g_ident (globals x.st) = some gv ∧
       ptrOf gv = some (gaddr, aid))) := by
  obtain ⟨h0, h1, ⟨le, hle, hb, hs⟩, hc⟩ := h
  rintro (hd | ⟨le', hle', hin⟩ | ⟨hw, g, gv, gaddr, hg, hgc, hgv, hp⟩)
  · exact hd ⟨h0, h1⟩
  · rw [hle] at hle'; cases hle'
    subst hb
    simp only [Equiv.Whole.RunHypF3.inAlloc, Int.sub_self, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hin
    omega
  · exact hc hw g hg hgc gv gaddr hgv hp

/-- **`c_intrAccess` from the two accesses of the `memcpy`.** At `@h0`'s `memcpy(%h6, @g1, i64 8)`
head, `%h6` and `@g1` are pointers whose `8`-byte accesses `BadIntrAccess` allows (`AccOk8`: the
destination is written, the source read). These are `H0St`'s facts at `k = 8`: `%h6` is the
`malloc` block of `8` bytes, logged, and `@g1` is the `8`-byte constant global, read only. Every
other head of `@h0` is no memory intrinsic (`headMemIntr = none`). -/
theorem not_badIntrAccess_h0_of
    (hAcc : ∀ F x m c, Reach4Call i64P s64 "h0" argsV7 F x → x.top.code = cpyH6 m :: c →
      (∃ a aid, Maps.lookup (Name (string% "h6")) (locals x.st) =
          some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
          AccOk8 (Equiv.Corr.lower i64P) x true a aid) ∧
      (∃ ga gaid, Maps.lookup (Name (string% "g1")) (globals x.st) =
          some (DVALUE_Base (DVALUE_Pointer (ga, some [gaid]))) ∧
          AccOk8 (Equiv.Corr.lower i64P) x false ga gaid))
    (F : FTab) (x : VPos) (h : Reach4Call i64P s64 "h0" argsV7 F x) :
    ¬ BadIntrAccess (Equiv.Corr.lower i64P) F x := by
  intro hB
  obtain ⟨i, args, a, w, tl, el, lv, lb, v, addr, aid, hh, hmem, h2, hev, hlb, hpos, hv, hptr, hd⟩ := hB
  have h' := h
  obtain ⟨fv0, a', s0, x0, -, hE, hS, hV, rfl⟩ := h'
  obtain ⟨va, σ2, rfl⟩ := h0_entry hE
  obtain ⟨-, -, -, j, hj, hcj, -⟩ := h0pos_steps (h0pos_entry _ _) hS
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18,
    hc0, -, -, -, -, -, hq⟩ := h0_code
  have hc0' : (entryFrm h0Df h0B0 (some va)).code = _ := hc0
  rw [hc0'] at hcj
  have hq15 := (hq i15 (by simp)).1; have hq16 := (hq i16 (by simp)).1
  have hq17 := (hq i17 (by simp)).1; have hq18 := (hq i18 (by simp)).1
  by_cases h8 : j = 8
  · subst h8
    simp only [List.drop] at hcj
    obtain ⟨⟨ad, aidd, hd6, hokd⟩, ⟨ga, gaid, hg1, hoks⟩⟩ := hAcc F _ m9 _ h hcj
    have hM : Equiv.Corr.memIntr? (string% "llvm.memcpy.p0.p0.i64") = some .memcpy := by
      decide +kernel
    simp only [headMemIntr, hcj, hM, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    simp only [List.map, intrAccesses, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false, Prod.mk.injEq] at hmem
    simp only [List.map, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have hl8 : EvalTo F (some i64) (dec Decimal.Nil.D8) x.st
        (DVALUE_Base (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 8))) := by
      intro T O r _ k
      exact VRun_atom r _ _ k _ _ (atom_dec8 _)
    cases RunHypF3Reach.EvalTo.det hev hl8
    simp only [dvalue_to_dvalue_base] at hlb
    cases hlb
    rw [len8_unsigned] at hd
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hv' : EvalTo F (some ptrT) (EXP_Ident (ID_Local (Name (string% "h6")))) x.st
          (DVALUE_Base (DVALUE_Pointer (ad, some [aidd]))) := by
        intro T O r _ k
        exact VRun_atom r _ _ k _ _ (by simp only [atomVal, hd6])
      cases RunHypF3Reach.EvalTo.det hv hv'
      simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hptr
      obtain ⟨rfl, rfl⟩ := hptr
      exact not_bad_of_accOk8 hokd hd
    · have hv' : EvalTo F (some ptrT) (EXP_Ident (ID_Global (Name (string% "g1")))) x.st
          (DVALUE_Base (DVALUE_Pointer (ga, some [gaid]))) := by
        intro T O r _ k
        rw [Equiv.Sim.Call.denote_exp'_global, ITree.bind_vis]
        refine (r.gread _ _ _ _ hg1).trans (.of_eq ?_)
        simp only [ITree.bind_ret_l]
      cases RunHypF3Reach.EvalTo.det hv hv'
      simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hptr
      obtain ⟨rfl, rfl⟩ := hptr
      exact not_bad_of_accOk8 hoks hd
  · exfalso
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl :
        j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 9 ∨ j = 10 ∨
          j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
    all_goals simp only [List.drop] at hcj
    all_goals first
      | (rw [headMemIntr_of_noCall hcj (by first | exact hq15 | exact hq16 | exact hq17 | exact hq18)]
          at hh; cases hh; done)
      | (simp only [headMemIntr, hcj] at hh; cases hh; done)
      | (have hF : Equiv.Corr.memIntr? (string% "malloc") = none := by decide +kernel
         simp only [headMemIntr, hcj, hF, Option.map_none] at hh; cases hh; done)
      | (have hF : Equiv.Corr.memIntr? (string% "free") = none := by decide +kernel
         simp only [headMemIntr, hcj, hF, Option.map_none] at hh; cases hh)

end Equiv.Whole.FnF4AggI64RunHypPuts
