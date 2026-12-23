import Equiv.Whole.RunHypF3Calls
import Equiv.Whole.RunHypF3CallPinExamples
import Equiv.Whole.RunHypF3Agg
import Equiv.Sim.InstrF3
import Equiv.Sim.AtomF3
/-!
# Callee frames of the F3 call pairs

`ptr_arg.ll` calls `@inc(ptr %p)` twice and `call_struct.ll` calls `@swap(ptr %p)` once. Each callee
is one block of non-call instructions ending in `ret void`. This file inverts the run of such a
callee frame from its entry, so that the caller side (`RunHypF3Calls`) can step over
the call:

* `inc_callee`: `@inc` is entered with `%p` bound to a pointer into a logged allocation that has
  4 bytes in range at `%p`, with `%p` 4-aligned. Every pinned position reached from the entry is
  either not `Bad`, or lies past the callee's `ret`. In the second case the run passes through the
  `ret` position `incRetFrm va` with the same callers, the same log and the same globals, and the
  rest is one `VStep` out of it (the return, which the caller inverts with `vstep_ret_inv`)
  followed by pinned steps.
* `swap_callee`: the same for `@swap`, with 8 bytes (the `{i32, i32}` load and store).
* `callSt_lookup_p`: the callee's `%p` in `callSt` is the call's one argument.

The memory contents after the callee are left out: after the calls, the two `@main`s only load,
compute and return, and no clause of `Bad` reads memory bytes.

The generic step inversions are `op2_inv` (an `INSTR_Op` step whose operands are bound), and
`RunHypF3Agg`'s `load_inv`/`store_inv` (root namespace; their memory conjunct is dropped here).
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.EOU Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.RunHypF3Reach Equiv.Whole.RunHypF3Ctl
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Equiv.Whole.RunHypF3Callee
open Equiv.Whole.RunHypF3CallPinExamples (paInc paIncB0 pa_facts)
open Equiv.Whole.RunHypF3Pairs (access_bad_ok halK)
open Equiv.Whole.RunHypF3Flags23 (quiet_head hacc4)
open Equiv.Examples.P3dF3 (F3_call_structV)

/-! ## Step inversions -/

/-- A run of an `EOU` result that is not `raise_ret` never returns. -/
theorem vrun_eou_noret (ctx : CallE ~> CFGtop) {X Y : Type} (r : EOU X) (hr : ∀ v, r ≠ raise_ret v)
    (k : X → CFGtop Y) (s : FusedS) (p : FusedS × Y) :
    ¬ TauTo (VRun ctx (ITree.bind (EOU_to_itree r) k) s) (Ret p) := by
  intro h
  cases r with
  | raise_ret v => exact hr v rfl
  | raise_ub m =>
    have := VRun_EOU_ub (VRunner ctx Y) m k s
    simp only [VRunner] at this
    rw [this] at h
    obtain ⟨_, _, _, hv⟩ := Equiv.Whole.GlueExamples.raiseUB_vis (T := FusedS × Y) m
    rw [hv] at h; exact Equiv.Whole.RunHypF3.TauTo.not_vis_ret h
  | raise_error m =>
    simp only [EOU_to_itree, VRun, raise, Vellvm.Utils.ITreeUtil.trigger_cast', bind_vis, interp_mcfg,
      Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_mrec_vis_inr, interp_vis,
      interp_state_vis, subevent, ReSum.resum, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h,
      case_, Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, ITree.bind_eq,
      ITree.pure_eq, bind_ret_l, fused_trigger, ITree.trigger] at h
    exact Equiv.Whole.RunHypF3.TauTo.not_vis_ret h
  | raise_oom m =>
    simp only [EOU_to_itree, VRun, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', bind_vis, interp_mcfg,
      Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_mrec_vis_inr, interp_vis,
      interp_state_vis, subevent, ReSum.resum, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h,
      case_, Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, ITree.bind_eq,
      ITree.pure_eq, bind_ret_l, fused_trigger, ITree.trigger] at h
    exact Equiv.Whole.RunHypF3.TauTo.not_vis_ret h

/-- **An operation step, inverted**: when the operands are bound (`opVal2` is defined), a run of
`%id = op` that returns only writes `%id`. -/
theorem op2_inv {F : FTab} {id : raw_id} {op : exp dtyp} {md : List (metadata dtyp)}
    {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr} {s s' : FusedS} {r : EOU dvalue}
    (hr : Equiv.Sim.InstrF2.opVal2 (locals s) op = some r)
    (h : RunsTo F (denote_instr ((IId id, INSTR_Op op), md) va) s () s') :
    ∃ v, s' = withLocals s (Maps.add id v (locals s)) := by
  have hv := RunsTo.vrun h
  rw [denote_instr_op] at hv
  have hv' := TauTo.ret_of (Equiv.Sim.InstrF2.VRun_op2 (VRunner (mcfg_ctx F) Unit) op _ s r hr) hv
  simp only [VRunner] at hv'
  cases r with
  | raise_ret v =>
    refine ⟨v, ?_⟩
    simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l, lwrite_eq, bind_vis] at hv'
    rw [VRun_write, VRun_ret] at hv'
    have := Equiv.Whole.GlueExamples.TauTo_ret_det hv' (.tau (.tau (.tau (.refl _))))
    simp only [Prod.mk.injEq, and_true] at this
    exact this
  | raise_ub m => exact (vrun_eou_noret _ _ (fun v h => by cases h) _ _ _ hv').elim
  | raise_error m => exact (vrun_eou_noret _ _ (fun v h => by cases h) _ _ _ hv').elim
  | raise_oom m => exact (vrun_eou_noret _ _ (fun v h => by cases h) _ _ _ hv').elim

open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory

/-- **The callee's `%p`**: a definition with the one parameter `%p`, called with one argument,
binds `%p` to it. -/
theorem callSt_lookup_p {df : definition dtyp (cfg dtyp)} (hdf : df_args df = [pId]) (s : FusedS)
    (t : dtyp) (v : dvalue) : Maps.lookup pId (locals (callSt s df [(t, v)])) = some v := by
  simp only [locals, callSt, argFrame, hdf, List.zip, List.zipWith, List.map, List.foldr]
  exact RMLaw.lookup_add_eq _ _ _

/-! ## `@inc` (`ptr_arg.ll`) -/

abbrev xI : raw_id := Name (string% "x")
abbrev yI : raw_id := Name (string% "y")
abbrev opInc : exp dtyp :=
  OP_IBinop (ibinop.Add false false) i32 (EXP_Ident (ID_Local xI)) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5)))

set_option maxRecDepth 10000 in
theorem inc_code : ∃ md1 md2 md3 mdT,
    blk_code paIncB0 = [((IId xI, INSTR_Load i32 (RunHypF3Reach.ptrT, pE) [al4]), md1),
      ((IId yI, INSTR_Op opInc), md2),
      ((IVoid 0, INSTR_Store (i32, EXP_Ident (ID_Local yI)) (RunHypF3Reach.ptrT, pE) [al4]), md3)] ∧
    blk_term paIncB0 = ((IVoid 1, TERM_Ret_void), mdT) ∧ Equiv.Corr.loadMdNone md1 = true := by
  refine ⟨_, _, _, _, rfl, rfl, ?_⟩; rfl

/-- `@inc`'s `%p` in its entry state. -/
theorem inc_lookup_p (s : FusedS) (t : dtyp) (v : dvalue) :
    Maps.lookup pId (locals (callSt s paInc [(t, v)])) = some v :=
  callSt_lookup_p pa_facts.2.2.1 s t v

/-- `@inc`'s frame at its `ret void`. -/
def incRetFrm (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) : VFrm :=
  { entryFrm paInc paIncB0 va with code := [] }

/-- **`@inc`'s frame**: entered with `%p` pointing at 4 in-range, 4-aligned bytes of a logged
allocation, every pinned position is not `Bad`, or lies past the `ret`. -/
theorem inc_callee {q : mcfg dtyp} {F : FTab} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr}
    {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {addr : Z} {aid : N} {le : LogE}
    (hp : Maps.lookup pId (locals s) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hlog : log aid = some le) (h0 : 0 ≤ addr.toInt) (hhi : addr.toInt + 4 ≤ 2 ^ 64)
    (hin : inAlloc (addr.toInt - le.base.toInt) 4 le.size.toNat = true)
    (hal : 4 ∣ le.align.toNat ∧ (4:Int) ∣ addr.toInt - le.base.toInt) (h4 : (4:Int) ∣ addr.toInt)
    {y : VPos} (hy : VStepsN q F ⟨entryFrm paInc paIncB0 va, cs, s, log⟩ y) :
    ¬ Bad F y ∨ ∃ s', globals s' = globals s ∧
      VStepsN q F ⟨entryFrm paInc paIncB0 va, cs, s, log⟩ ⟨incRetFrm va, cs, s', log⟩ ∧
      ∃ w, VStep q F ⟨incRetFrm va, cs, s', log⟩ w ∧ VStepsN q F w y := by
  obtain ⟨md1, md2, md3, mdT, hcode, -, hmd⟩ := inc_code
  have hc0 : (entryFrm paInc paIncB0 va).code = _ := hcode
  have hss : ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat : Int) = 4 := ss_i32
  have hss' : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel
  have hA : ∀ msg, Vellvm.Semantics.Attributes.assert_alignment
      (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) [al4] msg = raise_ret () :=
    fun msg => halK addr _ _ 4 rfl (by simpa using h4) msg
  have hacc : (accAlign i32 [al4]).toNat ∣ le.align.toNat ∧
      ((accAlign i32 [al4]).toNat : Int) ∣ addr.toInt - le.base.toInt := by
    rw [hacc4]; exact_mod_cast hal
  -- position 0: `%x = load i32, ptr %p`
  cases hy with
  | refl =>
    left
    refine access_bad_ok addr aid le ?_ hp hlog h0 (by rw [hss]; exact hhi) (by rw [hss']; exact hin) hacc
    unfold headAccess; dsimp only; rw [hc0]
  | step h1 hy =>
  obtain ⟨s1, log1, rfl, hr1, hl1⟩ := vstep_instr_inv hc0 rfl h1.1
  have e1 : log1 = log := hl1
  subst log1
  obtain ⟨σ1, v1, -, rfl⟩ := _root_.load_inv (e := pE) hmd hp (hA _) hr1
  have hx1 : Maps.lookup xI (locals (withLocals (σ1, s.2) (Maps.add xI v1 (locals s)))) = some v1 :=
    RMLaw.lookup_add_eq _ _ _
  have hp1 : Maps.lookup pId (locals (withLocals (σ1, s.2) (Maps.add xI v1 (locals s)))) =
      some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) := by
    rw [locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hp
  have hg1 : globals (withLocals (σ1, s.2) (Maps.add xI v1 (locals s))) = globals s := rfl
  generalize withLocals (σ1, s.2) (Maps.add xI v1 (locals s)) = s1 at hx1 hp1 hg1 hy h1
  -- position 1: `%y = add i32 %x, 5`
  cases hy with
  | refl => left; exact quiet_head rfl rfl
  | step h2 hy =>
  obtain ⟨s2, log2, rfl, hr2, hl2⟩ := vstep_instr_inv rfl rfl h2.1
  have e2 : log2 = log := hl2
  subst log2
  obtain ⟨r2, hv2⟩ : ∃ r, Equiv.Sim.InstrF2.opVal2 (locals s1) opInc = some r := by
    simp only [Equiv.Sim.InstrF2.opVal2, Equiv.Sim.InstrF2.atomVal2, atomVal, hx1]
    exact ⟨_, rfl⟩
  obtain ⟨v2, rfl⟩ := op2_inv hv2 hr2
  have hy2 : Maps.lookup yI (locals (withLocals s1 (Maps.add yI v2 (locals s1)))) = some v2 :=
    RMLaw.lookup_add_eq _ _ _
  have hp2 : Maps.lookup pId (locals (withLocals s1 (Maps.add yI v2 (locals s1)))) =
      some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) := by
    rw [locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hp1
  have hg2 : globals (withLocals s1 (Maps.add yI v2 (locals s1))) = globals s1 := rfl
  generalize withLocals s1 (Maps.add yI v2 (locals s1)) = s2 at hy2 hp2 hg2 hy h2
  -- position 2: `store i32 %y, ptr %p`
  cases hy with
  | refl =>
    left
    exact access_bad_ok addr aid le rfl hp2 hlog h0 (by rw [hss]; exact hhi) (by rw [hss']; exact hin) hacc
  | step h3 hy =>
  obtain ⟨s3, log3, rfl, hr3, hl3⟩ := vstep_instr_inv rfl rfl h3.1
  have e3 : log3 = log := hl3
  subst log3
  have hs3 := (_root_.store_inv (w := v2) (ve := EXP_Ident (ID_Local yI)) (e := pE) hy2 hp2 (hA _) hr3).2
  -- position 3: `ret void`
  cases hy with
  | refl => left; exact not_bad_of_quiet (fun i c h => by cases h)
  | step h4 hy =>
  right
  refine ⟨s3, ?_, .step h1 (.step h2 (.step h3 (.refl _))), _, h4.1, hy⟩
  rw [hs3]
  exact hg2.trans hg1

/-! ## `@swap` (`call_struct.ll`) -/

def swapDf : definition dtyp (cfg dtyp) := F3_call_structV.m_definitions[0]!
def swapB0 : block dtyp := (blks (df_instrs swapDf))[0]!

abbrev sI : raw_id := Name (string% "s")
abbrev aI : raw_id := Name (string% "a")
abbrev bI : raw_id := Name (string% "b")
abbrev t0I : raw_id := Name (string% "t0")
abbrev t1I : raw_id := Name (string% "t1")
abbrev st2 : dtyp := DTYPE_Struct false [i32, i32]
abbrev ix0 : int_syntax := Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)
abbrev ix1 : int_syntax := Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)
abbrev opA : exp dtyp := OP_ExtractValue (st2, EXP_Ident (ID_Local sI)) [ix0]
abbrev opB : exp dtyp := OP_ExtractValue (st2, EXP_Ident (ID_Local sI)) [ix1]
abbrev opT0 : exp dtyp := OP_InsertValue (st2, EXP_Undef) (i32, EXP_Ident (ID_Local bI)) [ix0]
abbrev opT1 : exp dtyp := OP_InsertValue (st2, EXP_Ident (ID_Local t0I)) (i32, EXP_Ident (ID_Local aI)) [ix1]

set_option maxRecDepth 10000 in
theorem swap_facts :
    dc_name (df_prototype swapDf) = Name (string% "swap") ∧ df_args swapDf = [pId] ∧
    RM.find (init (df_instrs swapDf)) (ocfg_map (blks (df_instrs swapDf))) = some swapB0 ∧
    swapDf ∈ F3_call_structV.m_definitions ∧
    ∃ md1 md2 md3 md4 md5 md6 mdT,
    blk_code swapB0 = [((IId sI, INSTR_Load st2 (RunHypF3Reach.ptrT, pE) [al4]), md1),
      ((IId aI, INSTR_Op opA), md2), ((IId bI, INSTR_Op opB), md3),
      ((IId t0I, INSTR_Op opT0), md4), ((IId t1I, INSTR_Op opT1), md5),
      ((IVoid 0, INSTR_Store (st2, EXP_Ident (ID_Local t1I)) (RunHypF3Reach.ptrT, pE) [al4]), md6)] ∧
    blk_term swapB0 = ((IVoid 1, TERM_Ret_void), mdT) ∧ Equiv.Corr.loadMdNone md1 = true := by
  refine ⟨rfl, rfl, rfl, ?_, _, _, _, _, _, _, _, rfl, rfl, ?_⟩
  · unfold swapDf F3_call_structV; simp
  · rfl

/-- `@swap`'s `%p` in its entry state. -/
theorem swap_lookup_p (s : FusedS) (t : dtyp) (v : dvalue) :
    Maps.lookup pId (locals (callSt s swapDf [(t, v)])) = some v :=
  callSt_lookup_p swap_facts.2.1 s t v

/-- `@swap`'s frame at its `ret void`. -/
def swapRetFrm (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) : VFrm :=
  { entryFrm swapDf swapB0 va with code := [] }

/-- An operation step that writes `id` keeps a bound local `x ≠ id` and the globals. -/
theorem op_keep {F : FTab} {id x : raw_id} {op : exp dtyp} {md : List (metadata dtyp)}
    {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr} {s s' : FusedS} {r : EOU dvalue} {u : dvalue}
    (hr : Equiv.Sim.InstrF2.opVal2 (locals s) op = some r)
    (h : RunsTo F (denote_instr ((IId id, INSTR_Op op), md) va) s () s') (hx : id ≠ x)
    (hu : Maps.lookup x (locals s) = some u) :
    (∃ v, Maps.lookup id (locals s') = some v) ∧ Maps.lookup x (locals s') = some u ∧
      globals s' = globals s := by
  obtain ⟨v, rfl⟩ := op2_inv hr h
  refine ⟨⟨v, RMLaw.lookup_add_eq _ _ _⟩, ?_, rfl⟩
  rw [locals_withLocals, RMLaw.lookup_add_ne _ _ hx]; exact hu

/-- **`@swap`'s frame**: entered with `%p` pointing at 8 in-range, 4-aligned bytes of a logged
allocation, every pinned position is not `Bad`, or lies past the `ret`. -/
theorem swap_callee {q : mcfg dtyp} {F : FTab} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr}
    {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {addr : Z} {aid : N} {le : LogE}
    (hp : Maps.lookup pId (locals s) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hlog : log aid = some le) (h0 : 0 ≤ addr.toInt) (hhi : addr.toInt + 8 ≤ 2 ^ 64)
    (hin : inAlloc (addr.toInt - le.base.toInt) 8 le.size.toNat = true)
    (hal : 4 ∣ le.align.toNat ∧ (4:Int) ∣ addr.toInt - le.base.toInt) (h4 : (4:Int) ∣ addr.toInt)
    {y : VPos} (hy : VStepsN q F ⟨entryFrm swapDf swapB0 va, cs, s, log⟩ y) :
    ¬ Bad F y ∨ ∃ s', globals s' = globals s ∧
      VStepsN q F ⟨entryFrm swapDf swapB0 va, cs, s, log⟩ ⟨swapRetFrm va, cs, s', log⟩ ∧
      ∃ w, VStep q F ⟨swapRetFrm va, cs, s', log⟩ w ∧ VStepsN q F w y := by
  obtain ⟨-, -, -, -, md1, md2, md3, md4, md5, md6, mdT, hcode, -, hmd⟩ := swap_facts
  have hc0 : (entryFrm swapDf swapB0 va).code = _ := hcode
  have hss : ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp st2).toNat : Int) = 8 := by decide +kernel
  have hss' : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp st2).toNat = 8 := by decide +kernel
  have hA : ∀ msg, Vellvm.Semantics.Attributes.assert_alignment
      (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) [al4] msg = raise_ret () :=
    fun msg => halK addr _ _ 4 rfl (by simpa using h4) msg
  have hacc4' : (accAlign st2 [al4]).toNat = 4 := by decide +kernel
  have hacc : (accAlign st2 [al4]).toNat ∣ le.align.toNat ∧
      ((accAlign st2 [al4]).toNat : Int) ∣ addr.toInt - le.base.toInt := by
    rw [hacc4']; exact_mod_cast hal
  -- position 0: `%s = load {i32, i32}, ptr %p`
  cases hy with
  | refl =>
    left
    refine access_bad_ok addr aid le ?_ hp hlog h0 (by rw [hss]; exact hhi) (by rw [hss']; exact hin) hacc
    unfold headAccess; dsimp only; rw [hc0]
  | step h1 hy =>
  obtain ⟨s1, log1, rfl, hr1, hl1⟩ := vstep_instr_inv hc0 rfl h1.1
  have e1 : log1 = log := hl1
  subst log1
  obtain ⟨σ1, v1, -, rfl⟩ := _root_.load_inv (e := pE) hmd hp (hA _) hr1
  have hs1 : Maps.lookup sI (locals (withLocals (σ1, s.2) (Maps.add sI v1 (locals s)))) = some v1 :=
    RMLaw.lookup_add_eq _ _ _
  have hp1 : Maps.lookup pId (locals (withLocals (σ1, s.2) (Maps.add sI v1 (locals s)))) =
      some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) := by
    rw [locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hp
  have hg1 : globals (withLocals (σ1, s.2) (Maps.add sI v1 (locals s))) = globals s := rfl
  generalize withLocals (σ1, s.2) (Maps.add sI v1 (locals s)) = s1 at hs1 hp1 hg1 hy h1
  -- position 1: `%a = extractvalue %s, 0`
  cases hy with
  | refl => left; exact quiet_head rfl rfl
  | step h2 hy =>
  obtain ⟨s2, log2, rfl, hr2, hl2⟩ := vstep_instr_inv rfl rfl h2.1
  have e2 : log2 = log := hl2
  subst log2
  obtain ⟨r2, hv2⟩ : ∃ r, Equiv.Sim.InstrF2.opVal2 (locals s1) opA = some r := by
    simp only [Equiv.Sim.InstrF2.opVal2, Equiv.Sim.InstrF2.atomVal2, atomVal, hs1]; exact ⟨_, rfl⟩
  obtain ⟨⟨va2, ha2⟩, hp2, hg2⟩ := op_keep hv2 hr2 (by decide) hp1
  have hs2 : Maps.lookup sI (locals s2) = some v1 := (op_keep hv2 hr2 (by decide) hs1).2.1
  -- position 2: `%b = extractvalue %s, 1`
  cases hy with
  | refl => left; exact quiet_head rfl rfl
  | step h3 hy =>
  obtain ⟨s3, log3, rfl, hr3, hl3⟩ := vstep_instr_inv rfl rfl h3.1
  have e3 : log3 = log := hl3
  subst log3
  obtain ⟨r3, hv3⟩ : ∃ r, Equiv.Sim.InstrF2.opVal2 (locals s2) opB = some r := by
    simp only [Equiv.Sim.InstrF2.opVal2, Equiv.Sim.InstrF2.atomVal2, atomVal, hs2]; exact ⟨_, rfl⟩
  obtain ⟨⟨vb3, hb3⟩, hp3, hg3⟩ := op_keep hv3 hr3 (by decide) hp2
  have ha3 : Maps.lookup aI (locals s3) = some va2 := (op_keep hv3 hr3 (by decide) ha2).2.1
  -- position 3: `%t0 = insertvalue undef, %b, 0`
  cases hy with
  | refl => left; exact quiet_head rfl rfl
  | step h4 hy =>
  obtain ⟨s4, log4, rfl, hr4, hl4⟩ := vstep_instr_inv rfl rfl h4.1
  have e4 : log4 = log := hl4
  subst log4
  obtain ⟨r4, hv4⟩ : ∃ r, Equiv.Sim.InstrF2.opVal2 (locals s3) opT0 = some r := by
    simp only [Equiv.Sim.InstrF2.opVal2, Equiv.Sim.InstrF2.atomVal2, atomVal, hb3]; exact ⟨_, rfl⟩
  obtain ⟨⟨vt4, ht4⟩, hp4, hg4⟩ := op_keep hv4 hr4 (by decide) hp3
  have ha4 : Maps.lookup aI (locals s4) = some va2 := (op_keep hv4 hr4 (by decide) ha3).2.1
  -- position 4: `%t1 = insertvalue %t0, %a, 1`
  cases hy with
  | refl => left; exact quiet_head rfl rfl
  | step h5 hy =>
  obtain ⟨s5, log5, rfl, hr5, hl5⟩ := vstep_instr_inv rfl rfl h5.1
  have e5 : log5 = log := hl5
  subst log5
  obtain ⟨r5, hv5⟩ : ∃ r, Equiv.Sim.InstrF2.opVal2 (locals s4) opT1 = some r := by
    simp only [Equiv.Sim.InstrF2.opVal2, Equiv.Sim.InstrF2.atomVal2, atomVal, ht4, ha4]; exact ⟨_, rfl⟩
  obtain ⟨⟨vt5, ht5⟩, hp5, hg5⟩ := op_keep hv5 hr5 (by decide) hp4
  -- position 5: `store {i32, i32} %t1, ptr %p`
  cases hy with
  | refl =>
    left
    exact access_bad_ok addr aid le rfl hp5 hlog h0 (by rw [hss]; exact hhi) (by rw [hss']; exact hin) hacc
  | step h6 hy =>
  obtain ⟨s6, log6, rfl, hr6, hl6⟩ := vstep_instr_inv rfl rfl h6.1
  have e6 : log6 = log := hl6
  subst log6
  have hs6 := (_root_.store_inv (w := vt5) (ve := EXP_Ident (ID_Local t1I)) (e := pE) ht5 hp5 (hA _) hr6).2
  -- position 6: `ret void`
  cases hy with
  | refl => left; exact not_bad_of_quiet (fun i c h => by cases h)
  | step h7 hy =>
  right
  refine ⟨s6, ?_, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6 (.refl _)))))), _, h7.1, hy⟩
  rw [hs6]
  exact hg5.trans (hg4.trans (hg3.trans (hg2.trans hg1)))

end Equiv.Whole.RunHypF3Callee
