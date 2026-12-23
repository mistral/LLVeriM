import Equiv.Whole.EntryF6PtrA
import Equiv.Whole.RelF4Walk
/-!
# F6 entry with pointer globals: the initialiser leaves (`InitLeaves6Stmt`)

`initLeaves6_of` proves `EntryF6Ptr.InitLeaves6Stmt` (`hini` and the memptrs entry without
`NoPtrGlob6`) from `vpre_split6'` and the leaves of an F5 atom at the top level (`atomLeaf6`):
`null`, or the pointer the global environment binds to a global. Its remaining premises are named
statements: `GlobalOkD6Stmt` (the lowered F6 global clause), `GlobInitPtr6` (the initialisers'
`GInit6`) and `GlobalsLow6Stmt` (the globals' address bound at `VPre`'s genv).
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps
open Vellvm.Semantics.Handlers.Global Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Syntax.TypToDtyp Equiv.Sim Equiv.Sim.VInstr Equiv.Ops.MainEntryF4 Vellvm.Utils.ListUtil
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
set_option autoImplicit false
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace Equiv.Whole.EntryF6PtrLeaves
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Equiv.Whole.EntryF6Defs Equiv.Whole.EntryF6Ptr
open Equiv.Whole.PtrBytesInitF6 (BaseP LeafP LeafPL)
open Equiv.Corr (CorrP lower)
open Equiv.Fragment (InF6)
open Equiv.FragX (fxfr? f6? f6fr? globals)

theorem topRet_ret_inv {R : Type} {x y : R} {s s' : FusedS} (h : TopRet (Ret x : MCFGtop R) s s' y) :
    s' = s ∧ y = x := by
  have h0 := TopRet.ret x s
  obtain ⟨h1, h2⟩ := Equiv.Ops.MemInvInitF4.TopRet_det h h0
  exact ⟨h1, h2⟩

theorem topRet_bind_inv {R S : Type} {t : MCFGtop R} {k : R → MCFGtop S} {s s2 : FusedS} {y : S}
    (h : TopRet (ITree.bind t k) s s2 y) : ∃ s1 x, TopRet t s s1 x ∧ TopRet (k x) s1 s2 y := by
  unfold TopRet at h
  have e : interp_mcfg (ITree.bind t k) s =
      ITree.bind (interp_mcfg t s) (fun sx => interp_mcfg (k sx.2) sx.1) := by
    simp only [interp_mcfg, interp_intrinsics, ITree.interp_bind, ITree.interp_state_bind]
  rw [e] at h
  obtain ⟨⟨s1, x⟩, h1, h2⟩ := Equiv.Whole.RelF4.tauTo_bind_ret_inv4 h
  exact ⟨s1, x, h1, h2⟩

theorem topRet_eou_inv {X : Type} {r : EOU X} {s s' : FusedS} {v : X}
    (h : TopRet (EOU_to_itree r : MCFGtop X) s s' v) : r = raise_ret v ∧ s' = s := by
  cases r with
  | raise_ret x =>
    simp only [EOU_to_itree, ITree.pure_eq] at h
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h; exact ⟨rfl, rfl⟩
  | _ =>
    unfold TopRet at h
    simp only [EOU_to_itree, raise, raiseOOM, raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', interp_mcfg,
      interp_intrinsics, interp_vis, interp_state_vis, interp_state_bind, interp_bind, subevent, ReSum.resum,
      interp_intrinsics_h, case_, Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h,
      ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, fused_trigger, ITree.trigger, unfold_trigger] at h
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h).elim

theorem topRet_gread_inv {x : raw_id} {s s' : FusedS} {v : dvalue}
    (h : TopRet (gread x : MCFGtop dvalue) s s' v) : s' = s ∧ Maps.lookup x s.2.2 = some v := by
  cases hl : Maps.lookup x s.2.2 with
  | some w =>
    obtain ⟨h1, h2⟩ := Equiv.Ops.MemInvInitF4.TopRet_det h (TopRet.gread x w s hl)
    exact ⟨h1, h2 ▸ rfl⟩
  | none =>
    exfalso
    obtain ⟨m, ls, g⟩ := s
    simp only at hl
    unfold TopRet at h
    simp only [Vellvm.Semantics.LLVMEvents.gread, interp_mcfg, interp_intrinsics, unfold_trigger, interp_vis,
      interp_state_vis, interp_state_tau, interp_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_global, on_genv,
      ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind] at h
    simp only [Vellvm.Semantics.Handlers.handle_global_debug, Vellvm.Semantics.Handlers.handle_global,
      Vellvm.Semantics.Handlers.update_globals_ref, hl, raise, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, ITree.pure_eq, ITree.bind_eq,
      bind_ret_l, bind_vis, bind_bind, ITree.stateT_bind_app, ITree.stateT_pure_app] at h
    exact Equiv.Whole.RunHypF3.TauTo.not_vis_ret h

theorem topRet_lread_none {x : raw_id} {s s' : FusedS} {v : dvalue}
    (h : TopRet (lread x : MCFGtop dvalue) s s' v) (hl : Maps.lookup x s.2.1.1.stack_vars = none) : False := by
  obtain ⟨m, ⟨f, stk⟩, g⟩ := s
  simp only at hl
  unfold TopRet at h
  simp only [Vellvm.Semantics.LLVMEvents.lread, interp_mcfg, interp_intrinsics, unfold_trigger, interp_vis,
    interp_state_vis, interp_state_tau, interp_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_local, on_ls, handle_local_stack,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind] at h
  simp only [handle_local_debug, update_locals_ref, handle_local, hl, raise, Vellvm.Utils.ITreeUtil.trigger_cast',
    ITree.trigger, ITree.pure_eq, ITree.bind_eq, bind_ret_l, bind_vis, bind_bind,
    ITree.stateT_bind_app, ITree.stateT_pure_app] at h
  exact Equiv.Whole.RunHypF3.TauTo.not_vis_ret h


theorem lookup_empty_none (x : raw_id) : Maps.lookup x (Maps.empty : local_env) = none := by
  rfl

/-! ## `LeafP` of the values the leaves of an initialiser denote -/

theorem leaf6L_iff (P : Equiv.Bridge.VPtr → Prop) :
    ∀ vs : List dvalue, LeafPL P vs ↔ ∀ v ∈ vs, LeafP P v
  | [] => by simp [LeafPL]
  | v :: vs => by simp [LeafPL, leaf6L_iff P vs]

theorem leaf6_empty (P : Equiv.Bridge.VPtr → Prop) (dt : dtyp) : LeafP P (empty_dvalue_of_dtyp dt) := by
  induction dt using empty_dvalue_of_dtyp.induct with
  | case1 b => rw [empty_dvalue_of_dtyp]; simp [LeafP, BaseP]
  | case2 p fs ih =>
    rw [empty_dvalue_of_dtyp]; simp only [LeafP]
    exact (leaf6L_iff P _).2 fun v hv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact ih x hx
  | case3 vc sz t ih =>
    rw [empty_dvalue_of_dtyp]; simp only [LeafP]
    exact (leaf6L_iff P _).2 fun v hv => by rw [List.eq_of_mem_replicate hv]; exact ih

theorem leaf6_poison (P : Equiv.Bridge.VPtr → Prop) (dt : dtyp) : LeafP P (poison_of_dtyp dt) := by
  unfold poison_of_dtyp; split
  · exact leaf6_empty P dt
  · simp [LeafP, BaseP]

theorem leaf6_canon {P : Equiv.Bridge.VPtr → Prop} {dt : dtyp} {vs : List dvalue}
    (h : ∀ v ∈ vs, LeafP P v) : LeafP P (canonicalize_agg dt vs) := by
  unfold canonicalize_agg
  split
  · simp [LeafP, BaseP]
  · split <;> simp only [LeafP, BaseP] <;> first | trivial | exact (leaf6L_iff P _).2 h

/-- `null` is `(0, some [])`. -/
theorem null_eq : (null : Vellvm.Semantics.Interfaces.Pointer.ptr) = (Z.ofInt 0, some []) := rfl

theorem leaf6_default {P : Equiv.Bridge.VPtr → Prop} (hP : P (Z.ofInt 0, some [])) (dt : dtyp) :
    ∀ v, default_dvalue_of_dtyp dt = raise_ret v → LeafP P v := by
  induction dt using default_dvalue_of_dtyp.induct with
  | case1 b =>
    intro v hv
    rw [default_dvalue_of_dtyp] at hv
    cases b with
    | DTYPE_Pointer => cases hv; exact hP
    | DTYPE_FP fp => cases fp <;> (cases hv <;> simp [LeafP, BaseP])
    | DTYPE_B sz => cases hv; simp [LeafP, BaseP]
    | _ => (cases hv <;> simp [LeafP, BaseP, default_dvalue_of_dtyp_i])
  | case2 pk fs ih =>
    intro v hv
    rw [default_dvalue_of_dtyp] at hv
    cases hm : map_monad default_dvalue_of_dtyp fs with
    | raise_ret vs =>
      rw [hm] at hv; cases hv
      simp only [LeafP]
      exact (leaf6L_iff P _).2 fun w hw => by
        obtain ⟨x, hx, hxw⟩ := Equiv.Whole.RelF3.map_monad_EOU_mem _ fs vs hm w hw
        exact ih x hx w hxw
    | _ => rw [hm] at hv; cases hv
  | case3 vc sz t ih =>
    intro v hv
    rw [default_dvalue_of_dtyp] at hv
    cases hm : default_dvalue_of_dtyp t with
    | raise_ret w =>
      rw [hm] at hv; cases hv
      simp only [LeafP]
      exact (leaf6L_iff P _).2 fun u hu => by
        rw [Equiv.Sim.InstrF2.repeat_acc_eq] at hu
        rw [List.eq_of_mem_replicate hu]; exact ih w hm
    | _ => rw [hm] at hv; cases hv

theorem leaf6_int {P : Equiv.Bridge.VPtr → Prop} (dt : dtyp) (n : int_syntax) (v : dvalue)
    (h : denote_int_syntax_as_int dt n = raise_ret v) : LeafP P v := by
  unfold denote_int_syntax_as_int at h
  split at h
  · obtain ⟨b, hb, h⟩ := Equiv.Whole.RelF4.eou_bind_ret h
    cases h; simp only [coerce_integer_to_int] at hb; cases hb; simp [LeafP, BaseP]
  · obtain ⟨b, hb, h⟩ := Equiv.Whole.RelF4.eou_bind_ret h
    cases h; simp only [coerce_integer_to_int] at hb
    obtain ⟨i, -, hb⟩ := Equiv.Whole.RelF4.eou_bind_ret hb
    cases hb; simp [LeafP, BaseP]
  · cases h; simp [LeafP, BaseP]
  · cases h

theorem leaf6_float {P : Equiv.Bridge.VPtr → Prop} (dt : dtyp) (f : float_syntax) (v : dvalue)
    (h : denote_float_syntax_as_float dt f = raise_ret v) : LeafP P v := by
  unfold denote_float_syntax_as_float at h
  open Equiv.Whole.RelF4 in eou_peel <;> subst h <;> simp [LeafP, BaseP]

mutual
/-- **The value of an F5 atom at the top level, from a state with no locals**: the state is kept,
and every pointer leaf is `null` or a global's value. -/
theorem atomLeaf6 {P : Equiv.Bridge.VPtr → Prop} {gl : List global_id} (hnull : P (Z.ofInt 0, some []))
    {genv : global_env}
    (hglob : ∀ h, gl.contains h = true → ∀ v, Maps.lookup h genv = some v → LeafP P v)
    (dt : dtyp) (e : exp dtyp) (ha : Equiv.Corr.atomD5 gl e = true) (s s' : FusedS) (v : dvalue)
    (hl : ∀ x, Maps.lookup x s.2.1.1.stack_vars = none) (hs : s.2.2 = genv)
    (hev : TopRet (denote_exp (some dt) e) s s' v) : s' = s ∧ LeafP P v := by
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g =>
      simp only [denote_exp, lookup_id] at hev
      obtain ⟨rfl, hlk⟩ := topRet_gread_inv hev
      exact ⟨rfl, hglob g (by simpa [Equiv.Corr.atomD5] using ha) v (hs ▸ hlk)⟩
    | ID_Local x =>
      simp only [denote_exp, lookup_id] at hev
      exact (topRet_lread_none hev (hl x)).elim
  | EXP_Integer n =>
    simp only [denote_exp] at hev
    obtain ⟨hr, rfl⟩ := topRet_eou_inv hev
    exact ⟨rfl, leaf6_int _ _ _ hr⟩
  | EXP_Float f =>
    simp only [denote_exp] at hev
    obtain ⟨hr, rfl⟩ := topRet_eou_inv hev
    exact ⟨rfl, leaf6_float _ _ _ hr⟩
  | EXP_Bool b =>
    cases b <;> simp only [denote_exp, ITree.pure_eq] at hev <;>
      obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev <;> exact ⟨rfl, by simp [LeafP, BaseP]⟩
  | EXP_Null =>
    simp only [denote_exp, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, hnull⟩
  | EXP_Zero_initializer =>
    simp only [denote_exp] at hev
    obtain ⟨hr, rfl⟩ := topRet_eou_inv hev
    exact ⟨rfl, leaf6_default hnull _ _ hr⟩
  | EXP_Undef =>
    simp only [denote_exp, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, leaf6_poison P dt⟩
  | EXP_Poison =>
    simp only [denote_exp, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, leaf6_poison P dt⟩
  | EXP_Struct es =>
    simp only [denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomLeaf6L hnull hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    exact ⟨rfl, leaf6_canon hvs⟩
  | EXP_Array es =>
    simp only [denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomLeaf6L hnull hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    exact ⟨rfl, leaf6_canon hvs⟩
  | EXP_Vector es =>
    simp only [denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomLeaf6L hnull hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    exact ⟨rfl, leaf6_canon hvs⟩
  | EXP_Cstring es =>
    simp only [denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomLeaf6L hnull hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    exact ⟨rfl, (leaf6L_iff P _).2 hvs⟩
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at ha
/-- `atomLeaf6` over a list. -/
theorem atomLeaf6L {P : Equiv.Bridge.VPtr → Prop} {gl : List global_id} (hnull : P (Z.ofInt 0, some []))
    {genv : global_env}
    (hglob : ∀ h, gl.contains h = true → ∀ v, Maps.lookup h genv = some v → LeafP P v)
    (es : List (dtyp × exp dtyp)) (ha : Equiv.Corr.atomD5L gl es = true) (s s' : FusedS) (vs : List dvalue)
    (hl : ∀ x, Maps.lookup x s.2.1.1.stack_vars = none) (hs : s.2.2 = genv)
    (hev : TopRet (map_monad (fun te => denote_exp (some te.1) te.2) es) s s' vs) :
    s' = s ∧ ∀ v ∈ vs, LeafP P v := by
  match es, ha with
  | [], _ =>
    simp only [map_monad, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, by simp⟩
  | (t, e) :: es, ha =>
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at ha
    simp only [map_monad, ITree.bind_eq, ITree.pure_eq] at hev
    obtain ⟨s1, a, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, ha1⟩ := atomLeaf6 hnull hglob t e ha.1.2 s s1 a hl hs h1
    obtain ⟨s2, as, h3, h4⟩ := topRet_bind_inv h2
    obtain ⟨rfl, has⟩ := atomLeaf6L hnull hglob es ha.2 s1 s2 as hl hs h3
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h4
    refine ⟨rfl, fun w hw => ?_⟩
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ha1
    · exact has w hw
end

theorem alias_of_F6 {p : Equiv.Fragment.Prog} (hp : InF6 p) :
    ∀ g ∈ (lower p).m_globals, g.g_alias = false := by
  have hp' := hp
  unfold InF6 f6? f6fr? fxfr? at hp'
  simp only [Bool.and_eq_true, List.all_eq_true] at hp'
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, -⟩, -⟩, -⟩ := hp'
  intro g hg
  rw [Equiv.Corr.LowerF4.lower_globals'] at hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  have hok := htle _ (Equiv.Corr.LowerF4.mem_globals hg0)
  simp only [Equiv.FragX.tleX, Equiv.Fragment.tleOk, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hok
  rcases g0 with ⟨gid, gt, gc, ge, gext, galias, gann⟩
  simp only [Equiv.FragX.globalOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hal, -⟩, -⟩, -⟩, -⟩, -⟩ := hok.2
  simp only [Vellvm.Syntax.Traversal.tfmap]
  exact (by simpa using hal : galias = false)


/-! ## `InitLeaves6Stmt` -/

/-- **The globals' addresses at `@main`'s entry are low**: `GlobalsLow` (`a + 2·size < 2^63` for
each global's address) at the global environment of `VPre`'s final state, for every `InF6`
program. Statement only: at F4 it is `MemInvInitF4`'s `GlobalsLow` from `vpre_split`'s allocation
bounds (`GlobalsSmall`); at F6 the same bound, from `memTyD6`'s sizes. -/
def GlobalsLow6Stmt : Prop :=
  ∀ p : Equiv.Fragment.Prog, InF6 p → ∀ s0 : FusedS, Equiv.Ops.MemInvInitF4.VPre (lower p) s0 →
    Equiv.Ops.MemInvInitF4.GlobalsLow (lower p) s0.2.2

theorem initPtr6_null (q : mcfg dtyp) (genv : rmap dvalue) :
    InitPtr6 q genv (Z.ofInt 0, some []) :=
  ⟨⟨by decide, by decide⟩, by simp, .inl rfl⟩

/-- `InitLeaves6Stmt` at one program: its body after `InF6 p`. -/
def InitLeaves6At (p : Equiv.Fragment.Prog) : Prop :=
  ∀ (s0 : FusedS), Equiv.Ops.MemInvInitF4.VPre (lower p) s0 →
    ∃ (sD sA : Equiv.Bridge.VState) (ysD ysG : List Equiv.Ops.AllocE)
      (ws : List (dtyp × (Z × N) × dvalue)),
      Equiv.Ops.VAllocs Equiv.Ops.MemInvVOnlyExamples.a4 ysD sD ∧ Equiv.Ops.VAllocs sD ysG sA ∧
      Equiv.Ops.MainEntryF4.VStores sA ws s0.1 ∧
      ws = ((lower p).m_globals.zip ysG).map
        (fun gy => (gy.1.g_typ, (gy.2.2.1, gy.2.1), (Equiv.Whole.EntryF6Defs.iniOf6 s0.2.2 gy.1).1)) ∧
      ∀ w ∈ ws, LeafP (InitPtr6 (lower p) s0.2.2) w.2.2

theorem initLeaves6Stmt_iff : InitLeaves6Stmt ↔ ∀ p, InF6 p → InitLeaves6At p := Iff.rfl

/-- **(a) at one program**, from `vpre_split6'` and `atomLeaf6`, given the F6 global clause, the
initialisers' `GInit6` (`GlobInitPtr6`) and the globals' address bound (`GlobalsLow`). -/
theorem initLeaves6At_of {p : Equiv.Fragment.Prog} (hp : InF6 p)
    (hok : ∀ g ∈ (lower p).m_globals, OkF6 ((lower p).m_globals.map (·.g_ident)) g)
    (hgi : GlobInitPtr6 (lower p))
    (hlow : ∀ s0 : FusedS, Equiv.Ops.MemInvInitF4.VPre (lower p) s0 →
      Equiv.Ops.MemInvInitF4.GlobalsLow (lower p) s0.2.2) : InitLeaves6At p := by
  intro s0 hV
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := Equiv.Whole.EntryF6PtrA.vpre_split6'
    (Equiv.Whole.EntryF6.nodup_of_F6 hp) (alias_of_F6 hp)
    (fun g hg => Equiv.Whole.EntryF6PtrA.dtyp_eqb_void_of_memTyD6 (hok g hg).2) hgi
    (Equiv.Whole.BaFX.mcfg_ba_F6 p hp) hV
  refine ⟨sD, sA, ysD, ysG, ws, hS.allocsD, hS.allocsG, hS.stores, hS.ws_eq, ?_⟩
  have hlo := hlow s0 hV
  have hglob : ∀ h, ((lower p).m_globals.map (·.g_ident)).contains h = true → ∀ v,
      Maps.lookup h s0.2.2 = some v → LeafP (InitPtr6 (lower p) s0.2.2) v := by
    intro h hc v hv
    obtain ⟨g, hg, rfl⟩ : ∃ g ∈ (lower p).m_globals, g.g_ident = h := by
      simpa using hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨y, -, hy, -, hpos⟩ := hS.glob j hj
    rw [hy] at hv
    cases hv
    have hb := hlo _ (List.getElem_mem hj) _ _ hy
    simp only [LeafP, BaseP]
    refine ⟨⟨Int.le_of_lt hpos, ?_⟩, by simp, .inr ⟨_, List.getElem_mem hj, hy⟩⟩
    show y.2.1.toInt < 2 ^ 64
    omega
  intro w hw
  rw [hS.ws_eq] at hw
  obtain ⟨gy, hgy, rfl⟩ := List.mem_map.1 hw
  have hg := (List.of_mem_zip hgy).1
  obtain ⟨e, he, hr, -, -⟩ := hS.ginit gy.1 hg
  let s : FusedS := (s0.1, ((Build_stack_frame Maps.empty none none, []), s0.2.2))
  exact (atomLeaf6 (initPtr6_null _ _) hglob gy.1.g_typ e ((hok _ hg).1 e he) s s _
    (fun x => lookup_empty_none x) rfl (hr s rfl)).2

/-- **(a) `InitLeaves6Stmt`**, `initLeaves6At_of` at every `InF6` program, given the F6 global
clause (`GlobalOkD6Stmt`), the initialisers' `GInit6` (`GlobInitPtr6`) and the globals' address
bound (`GlobalsLow6Stmt`). -/
theorem initLeaves6_of (hok : GlobalOkD6Stmt) (hgi : ∀ p, InF6 p → GlobInitPtr6 (lower p))
    (hlow : GlobalsLow6Stmt) : InitLeaves6Stmt :=
  fun p hp => initLeaves6At_of hp (hok p hp) (hgi p hp) (hlow p hp)

end Equiv.Whole.EntryF6PtrLeaves
