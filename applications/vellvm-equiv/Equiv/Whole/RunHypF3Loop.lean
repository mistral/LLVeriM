import Equiv.Whole.RunHypF3Agg
/-!
# `RunHypF3` on `loop_sum.ll`

`loop_sum.ll` has a loop: `entry` allocates `%acc` and stores `0`, `loop`
loads, adds `%i`, stores back, increments `%i` and branches back while `%i1 < 5`, `done` loads and
returns. `Reach` is not a straight line, so instead of enumerating positions the proof is an
invariant, `LInv`, preserved by every `VStep` (`linv_step`, `linv_steps`):
- no caller, `%acc` bound to the logged 8-aligned `alloca i32, align 8` block at `addr ≤ 72`;
- the position is the end of `entry`, a suffix `drop k` of `loop`'s code with the locals that the
  rest reads bound (`LB k`), or a suffix of `done`.

The values of the loop's locals are never computed: an operation over bound operands writes some
value or does not return (`op_any`, from `VRun_EOU_noret`), a `br` on a bound condition goes to one
of its targets (`br_any`), and the end of a block with no caller only jumps (`vstep_jump_inv`).
Every access is the 4-byte `%acc` at offset 0 of its block (`acc_ok`), so the trip count does not
matter. `runHypF3_loop_sum` runs the entry's `alloca` and `store` as `store_load` does, then
concludes by `linv_ok`.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.EOU
open Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.RunHypF3Reach Equiv.Whole.RunHypF3Ctl
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory
namespace Equiv.Whole.RunHypF3Loop
open Equiv.Whole.RunHypF3Flags23 (quiet_head)
open Equiv.Whole.RunHypF3Pairs Equiv.Examples.P3dF3 Equiv.Whole.RunHypF3Agg

def lsDf : definition dtyp (cfg dtyp) := F3_loop_sumV.m_definitions[0]!
def lsB0 : block dtyp := (blks (df_instrs lsDf))[0]!
def lsB1 : block dtyp := (blks (df_instrs lsDf))[1]!
def lsB2 : block dtyp := (blks (df_instrs lsDf))[2]!
set_option maxRecDepth 10000 in
theorem ls_defs : F3_loop_sumV.m_definitions = [lsDf] := by unfold lsDf F3_loop_sumV; rfl
theorem ls_decls : F3_loop_sumV.m_declarations = [] := by decide +kernel
theorem ls_globals : F3_loop_sumV.m_globals = [] := by decide +kernel

abbrev accI : raw_id := Name (string% "acc")
abbrev iI : raw_id := Name (string% "i")
abbrev aI : raw_id := Name (string% "a")
abbrev a1I : raw_id := Name (string% "a1")
abbrev i1I : raw_id := Name (string% "i1")
abbrev cI' : raw_id := Name (string% "c")
abbrev entryI : block_id := Name (string% "entry")
abbrev loopI : block_id := Name (string% "loop")
abbrev doneI : block_id := Name (string% "done")
abbrev accE : exp dtyp := EXP_Ident (ID_Local accI)
abbrev lE (x : raw_id) : exp dtyp := EXP_Ident (ID_Local x)
abbrev i1T : dtyp := DTYPE_Base (DTYPE_I 1)
abbrev opA1 : exp dtyp := OP_IBinop (ibinop.Add false false) i32 (lE aI) (lE iI)
abbrev opI1 : exp dtyp := OP_IBinop (ibinop.Add false false) i32 (lE iI) (cI Decimal.Nil.D1)
abbrev opC : exp dtyp := OP_ICmp false Ult i32 (lE i1I) (cI Decimal.Nil.D5)

set_option maxRecDepth 10000 in
theorem ls_facts : RM.find (init (df_instrs lsDf)) (ocfg_map (blks (df_instrs lsDf))) = some lsB0 ∧
    RM.find loopI (ocfg_map (blks (df_instrs lsDf))) = some lsB1 ∧
    RM.find doneI (ocfg_map (blks (df_instrs lsDf))) = some lsB2 ∧
    init (df_instrs lsDf) = entryI ∧
    (df_args lsDf).length = 0 ∧ ∃ mdA mdS mdT0 mdP mdL mdA1 mdS2 mdI1 mdC mdT1 mdR mdT2,
    blk_code lsB0 = [((IId accI, INSTR_Alloca i32 [al8]), mdA),
      ((IVoid 0, INSTR_Store (i32, cI Decimal.Nil.D0) (RunHypF3Pairs.ptrT, accE) [al4]), mdS)] ∧
    blk_term lsB0 = ((IVoid 1, TERM_Br_1 loopI), mdT0) ∧
    blk_phis lsB1 = [((iI, Phi [] i32 [(entryI, cI Decimal.Nil.D0), (loopI, lE i1I)]), mdP)] ∧
    blk_code lsB1 = [((IId aI, INSTR_Load i32 (RunHypF3Pairs.ptrT, accE) [al4]), mdL),
      ((IId a1I, INSTR_Op opA1), mdA1),
      ((IVoid 2, INSTR_Store (i32, lE a1I) (RunHypF3Pairs.ptrT, accE) [al4]), mdS2),
      ((IId i1I, INSTR_Op opI1), mdI1),
      ((IId cI', INSTR_Op opC), mdC)] ∧
    blk_term lsB1 = ((IVoid 3, TERM_Br (i1T, lE cI') loopI doneI), mdT1) ∧
    blk_phis lsB2 = [] ∧
    blk_code lsB2 = [((IId rI, INSTR_Load i32 (RunHypF3Pairs.ptrT, accE) [al4]), mdR)] ∧
    blk_term lsB2 = ((IVoid 4, TERM_Ret (i32, lE rI)), mdT2) ∧
    loadMdNone mdL = true ∧ loadMdNone mdR = true :=
  by refine ⟨rfl, rfl, rfl, rfl, rfl, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> rfl
theorem VRun_EOU_noret (ctx : CallE ~> CFGtop) {X Y : Type} (r : EOU X) (hr : ∀ v, r ≠ raise_ret v)
    (k : X → CFGtop Y) (s : FusedS) (p : FusedS × Y) :
    ¬ TauTo (VRun ctx (ITree.bind (EOU_to_itree r) k) s) (Ret p) := by
  intro h
  cases r with
  | raise_ret v => exact hr v rfl
  | raise_ub m =>
    rw [show (ITree.bind (EOU_to_itree (raise_ub m)) k : CFGtop Y) = raiseUB m from bind_void _ _, VRun_raiseUB] at h
    obtain ⟨X, e, k, he⟩ := Equiv.Whole.GlueExamples.raiseUB_vis (T := FusedS × Y) m
    rw [he] at h; exact TauTo.not_vis_ret h
  | raise_error m =>
    simp only [VRun, EOU_to_itree, raise, Vellvm.Utils.ITreeUtil.trigger_cast', interp_mcfg, interp_intrinsics, interp_mrec_vis_inr,
      interp_vis, interp_state_vis, subevent, ReSum.resum, interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, ITree.bind_eq, ITree.pure_eq, bind_ret_l,
      bind_vis, ITree.stateT_bind_app, ITree.stateT_pure_app, bind_bind, unfold_trigger, interp_mrec_bind,
      fused_trigger, ITree.trigger] at h
    exact TauTo.not_vis_ret h
  | raise_oom m =>
    simp only [VRun, EOU_to_itree, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', interp_mcfg, interp_intrinsics, interp_mrec_vis_inr,
      interp_vis, interp_state_vis, subevent, ReSum.resum, interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, ITree.bind_eq, ITree.pure_eq, bind_ret_l,
      bind_vis, ITree.stateT_bind_app, ITree.stateT_pure_app, bind_bind, unfold_trigger, interp_mrec_bind,
      fused_trigger, ITree.trigger] at h
    exact TauTo.not_vis_ret h

/-- **An operation step whose operands are bound writes its result**, whatever it is. -/
theorem op_any {F : FTab} {id : raw_id} {op : exp dtyp} {md : List (metadata dtyp)} {va : Option _}
    {s s' : FusedS} {r : EOU dvalue} (hv : opVal (locals s) op = some r)
    (h : RunsTo F (denote_instr ((IId id, INSTR_Op op), md) va) s () s') :
    ∃ v, s' = withLocals s (Maps.add id v (locals s)) := by
  cases r with
  | raise_ret v => exact ⟨v, (RunsTo.det h (RunHypF3Flags23.op_run F id op md va s v hv)).2⟩
  | _ =>
    exfalso
    have h1 := RunsTo.vrun h
    rw [denote_instr_op] at h1
    have h2 := TauTo.ret_of (VRun_op (VRunner (mcfg_ctx F) Unit) op _ s _ hv) h1
    exact VRun_EOU_noret _ _ (fun _ h => by cases h) _ _ _ h2

/-- **A conditional branch on a bound operand** jumps to one of its targets, state unchanged. -/
theorem br_any {F : FTab} {iid : instr_id} {dt : dtyp} {op : exp dtyp} {b1 b2 tgt : block_id}
    {md : List (metadata dtyp)} {s s' : FusedS} {v : dvalue} (hv : atomVal (locals s) (some dt) op = some v)
    (h : RunsTo F (denote_terminator ((iid, TERM_Br (dt, op) b1 b2), md)) s (.inl tgt) s') :
    s' = s ∧ (tgt = b1 ∨ tgt = b2) := by
  have h1 := RunsTo.vrun h
  simp only [denote_terminator, ITree.bind_eq] at h1
  have h2 := TauTo.ret_of (VRun_atom (VRunner (mcfg_ctx F) _) _ op _ s v hv) h1
  simp only [VRunner] at h2
  split at h2
  · split at h2
    all_goals
      simp only [ITree.pure_eq, VRun_ret] at h2
      have e := Equiv.Whole.GlueExamples.TauTo_ret_det h2 (.refl _)
      simp at e
      simp [e]
  · exfalso
    obtain ⟨X, e, k, he⟩ := Equiv.Whole.GlueExamples.raiseUB_vis (T := FusedS × (block_id ⊕ dvalue)) _
    rw [VRun_raiseUB, he] at h2; exact TauTo.not_vis_ret h2
  · exfalso
    exact VRun_EOU_noret _ (raise_error _) (fun _ h => by cases h) Ret s _ (by rw [bind_ret_r]; exact h2)


/-- **From the end of a block with no caller, the only step is a jump** (a `ret` needs a caller). -/
theorem vstep_jump_inv {q : mcfg dtyp} {F : FTab} {fr : VFrm} {s : FusedS} {log : N → Option LogE}
    {y : VPos} (hc : fr.code = []) (h : VStep q F ⟨fr, [], s, log⟩ y) :
    ∃ s' s'' tgt b, RunsTo F (denote_terminator fr.term) s (.inl tgt) s' ∧ RM.find tgt fr.bmap = some b ∧
      RunsTo F (denote_phis fr.cur b.blk_phis) s' () s'' ∧
      y = ⟨⟨fr.bmap, fr.va, tgt, b.blk_code, b.blk_term⟩, [], s'', log⟩ := by
  cases h with
  | instr _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
  | call _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
  | jump _ _ _ s' s'' _ tgt b _ ht hb hp => exact ⟨s', s'', tgt, b, ht, hb, hp, rfl⟩

theorem phis_run {F : FTab} {f : block_id} {ps : List ((local_id × phi dtyp) × List (metadata dtyp))}
    {s s' : FusedS} {vs : List (local_id × dvalue)} (hv : phiVals (locals s) f ps = some vs)
    (h : RunsTo F (denote_phis f ps) s () s') : s' = withLocals s (addAll (locals s) vs) :=
  (RunsTo.det h (fun r _ k => VRun_phis r f ps k s vs hv)).2

/-! ## The loop invariant -/

/-- `x` is bound in `l`. -/
def Bd (l : Vellvm.Semantics.Handlers.Local.local_env) (x : raw_id) : Prop := ∃ v, Maps.lookup x l = some v

theorem bd_add {l : Vellvm.Semantics.Handlers.Local.local_env} {x y : raw_id} {v : dvalue} (h : Bd l y) :
    Bd (Maps.add x v l) y := by
  obtain ⟨w, hw⟩ := h; unfold Bd; rw [RMLaw.lookup_add]; split
  · exact ⟨_, rfl⟩
  · exact ⟨w, hw⟩

theorem bd_add_eq (l : Vellvm.Semantics.Handlers.Local.local_env) (x : raw_id) (v : dvalue) :
    Bd (Maps.add x v l) x := ⟨v, RMLaw.lookup_add_eq _ _ _⟩

/-- The locals bound at position `k` of the `loop` block. -/
def LB (k : Nat) (l : Vellvm.Semantics.Handlers.Local.local_env) : Prop :=
  Bd l iI ∧ (1 ≤ k → Bd l aI) ∧ (2 ≤ k → Bd l a1I) ∧ (4 ≤ k → Bd l i1I) ∧ (5 ≤ k → Bd l cI')

theorem lb_add {k : Nat} {l : Vellvm.Semantics.Handlers.Local.local_env} {x : raw_id} {v : dvalue}
    (h : LB k l) : LB k (Maps.add x v l) :=
  ⟨bd_add h.1, fun e => bd_add (h.2.1 e), fun e => bd_add (h.2.2.1 e), fun e => bd_add (h.2.2.2.1 e),
    fun e => bd_add (h.2.2.2.2 e)⟩

abbrev pvA (addr : Z) (aid : N) : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))

/-- **The invariant of `loop_sum`'s run after the entry block's code**: no caller, `%acc` is the
logged 8-aligned block at `addr`, and the position is the end of `entry`, a suffix of `loop` with
the locals it reads bound, or a suffix of `done`. -/
def LInv (addr : Z) (aid : N) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (x : VPos) : Prop :=
  x.callers = [] ∧ x.log aid = some (leP8 addr) ∧ (8:Int) ∣ addr.toInt ∧ 0 < addr.toInt ∧ addr.toInt ≤ 72 ∧
  Maps.lookup accI (locals x.st) = some (pvA addr aid) ∧
  x.top.bmap = ocfg_map (blks (df_instrs lsDf)) ∧ x.top.va = va ∧
  ((x.top.cur = entryI ∧ x.top.code = [] ∧ x.top.term = lsB0.blk_term) ∨
   (∃ k, k ≤ 5 ∧ x.top.cur = loopI ∧ x.top.code = lsB1.blk_code.drop k ∧ x.top.term = lsB1.blk_term ∧
     LB k (locals x.st)) ∨
   (∃ k, k ≤ 1 ∧ x.top.cur = doneI ∧ x.top.code = lsB2.blk_code.drop k ∧ x.top.term = lsB2.blk_term))


theorem phis_entry (l : Vellvm.Semantics.Handlers.Local.local_env) (mdP : List (metadata dtyp)) :
    ∃ v, phiVals l entryI [((iI, Phi [] i32 [(entryI, cI Decimal.Nil.D0), (loopI, lE i1I)]), mdP)] = some [(iI, v)] :=
  ⟨_, rfl⟩

theorem phis_loop (l : Vellvm.Semantics.Handlers.Local.local_env) (mdP : List (metadata dtyp)) (h : Bd l i1I) :
    ∃ v, phiVals l loopI [((iI, Phi [] i32 [(entryI, cI Decimal.Nil.D0), (loopI, lE i1I)]), mdP)] = some [(iI, v)] := by
  obtain ⟨v, hv⟩ := h
  have ha : Vellvm.Utils.Assoc.assoc loopI [(entryI, cI Decimal.Nil.D0), (loopI, lE i1I)] = some (lE i1I) := by
    rfl
  exact ⟨v, by simp only [phiVals, ha, atomVal, hv]⟩


theorem acc_add {l : Vellvm.Semantics.Handlers.Local.local_env} {x : raw_id} {v p : dvalue}
    (h : Maps.lookup accI l = some p) (hx : x ≠ accI) : Maps.lookup accI (Maps.add x v l) = some p := by
  rw [RMLaw.lookup_add_ne _ _ hx]; exact h

theorem lb_next {k : Nat} {l : Vellvm.Semantics.Handlers.Local.local_env} {x : raw_id} {v : dvalue}
    (h : LB k l) (e1 : k + 1 = 1 → x = aI) (e2 : k + 1 = 2 → x = a1I) (e4 : k + 1 = 4 → x = i1I)
    (e5 : k + 1 = 5 → x = cI') : LB (k + 1) (Maps.add x v l) := by
  obtain ⟨h0, h1, h2, h4, h5⟩ := h
  refine ⟨bd_add h0, fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · by_cases hk' : 1 ≤ k
    · exact bd_add (h1 hk')
    · rw [e1 (by omega)]; exact bd_add_eq _ _ _
  · by_cases hk' : 2 ≤ k
    · exact bd_add (h2 hk')
    · rw [e2 (by omega)]; exact bd_add_eq _ _ _
  · by_cases hk' : 4 ≤ k
    · exact bd_add (h4 hk')
    · rw [e4 (by omega)]; exact bd_add_eq _ _ _
  · by_cases hk' : 5 ≤ k
    · exact bd_add (h5 hk')
    · rw [e5 (by omega)]; exact bd_add_eq _ _ _

theorem binop_some {l : Vellvm.Semantics.Handlers.Local.local_env} {iop : ibinop} {dt : dtyp} {a b : exp dtyp}
    {v1 v2 : dvalue} (h1 : atomVal l (some dt) a = some v1) (h2 : atomVal l (some dt) b = some v2) :
    ∃ r, opVal l (OP_IBinop iop dt a b) = some r := ⟨_, by simp only [opVal, h1, h2]; rfl⟩

theorem icmp_some {l : Vellvm.Semantics.Handlers.Local.local_env} {c : icmp} {dt : dtyp} {a b : exp dtyp}
    {v1 v2 : dvalue} (h1 : atomVal l (some dt) a = some v1) (h2 : atomVal l (some dt) b = some v2) :
    ∃ r, opVal l (OP_ICmp false c dt a b) = some r := ⟨_, by simp only [opVal, h1, h2]; rfl⟩

theorem c1_some (l : Vellvm.Semantics.Handlers.Local.local_env) : ∃ v, atomVal l (some i32) (cI Decimal.Nil.D1) = some v :=
  ⟨_, rfl⟩
theorem c5_some (l : Vellvm.Semantics.Handlers.Local.local_env) : ∃ v, atomVal l (some i32) (cI Decimal.Nil.D5) = some v :=
  ⟨_, rfl⟩


/-! ## The invariant is preserved -/

theorem linv_step {F : FTab} {addr : Z} {aid : N} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr}
    {x y : VPos} (hx : LInv addr aid va x) (h : VStep F3_loop_sumV F x y) : LInv addr aid va y := by
  obtain ⟨hfind, hloop, hdone, hinit, -, mdA, mdS, mdT0, mdP, mdL, mdA1, mdS2, mdI1, mdC, mdT1, mdR, mdT2,
    -, hT0, hP1, hC1, hT1, hP2, hC2, hT2, hmdL, hmdR⟩ := ls_facts
  obtain ⟨⟨bm0, va0, cur0, code0, term0⟩, cs, s, log⟩ := x
  obtain ⟨hcs, hlog, hdvd, hpos, h72, hacc, hbm, hva, hpos'⟩ := hx
  simp only at hcs hlog hacc hbm hva hpos'
  subst hcs hbm; subst va0
  have hal : ∀ msg, Vellvm.Semantics.Attributes.assert_alignment (pvA addr aid) [al4] msg = raise_ret () :=
    hal4 addr aid (Int.dvd_trans (by decide) hdvd)
  have keep : ∀ (cur' : block_id) (code' : Vellvm.Syntax.LLVMAst.code dtyp) (term' : VTermT) (s' : FusedS),
      Maps.lookup accI (locals s') = some (pvA addr aid) →
      ((cur' = entryI ∧ code' = [] ∧ term' = lsB0.blk_term) ∨
       (∃ k, k ≤ 5 ∧ cur' = loopI ∧ code' = lsB1.blk_code.drop k ∧ term' = lsB1.blk_term ∧ LB k (locals s')) ∨
       (∃ k, k ≤ 1 ∧ cur' = doneI ∧ code' = lsB2.blk_code.drop k ∧ term' = lsB2.blk_term)) →
      LInv addr aid va ⟨⟨ocfg_map (blks (df_instrs lsDf)), va, cur', code', term'⟩, [], s', log⟩ :=
    fun _ _ _ _ ha hp => ⟨rfl, hlog, hdvd, hpos, h72, ha, rfl, rfl, hp⟩
  rcases hpos' with ⟨rfl, rfl, rfl⟩ | ⟨k, hk, rfl, rfl, rfl, hlb⟩ | ⟨k, hk, rfl, rfl, rfl⟩
  · -- the end of `entry`: `br label %loop`, then `%i`'s phi from `entry`
    obtain ⟨s', s'', tgt, b, ht, hb, hp, rfl⟩ := vstep_jump_inv rfl h
    simp only [hT0] at ht
    cases (RunsTo.det ht (fun r _ k => .of_eq (VRun_term_br1 r _ _ _ k s))).1
    cases (RunsTo.det ht (fun r _ k => .of_eq (VRun_term_br1 r _ _ _ k s))).2
    simp only [hloop, Option.some.injEq] at hb; subst hb
    rw [hP1] at hp
    obtain ⟨v, hv⟩ := phis_entry (locals s) mdP
    cases phis_run hv hp
    refine keep _ _ _ _ (acc_add (x := iI) (v := v) hacc (by decide)) (.inr (.inl ⟨0, by omega, rfl, rfl, rfl, ?_⟩))
    exact ⟨bd_add_eq _ _ _, by omega, by omega, by omega, by omega⟩
  · -- inside `loop`
    obtain ⟨⟨vi, hvi⟩, hb1, hb2, hb4, hb5⟩ := hlb
    rw [hC1] at h
    obtain rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    · -- `%a = load i32, ptr %acc`
      obtain ⟨s', log', rfl, hr, hl⟩ := vstep_instr_inv rfl rfl h
      cases (hl : log' = log)
      obtain ⟨σ', v, -, rfl⟩ := load_inv (e := accE) hmdL hacc (hal _) hr
      refine keep _ _ _ _ (acc_add hacc (by decide)) (.inr (.inl ⟨1, by omega, rfl, by rw [hC1]; rfl, rfl, ?_⟩))
      exact lb_next ⟨⟨vi, hvi⟩, hb1, hb2, hb4, hb5⟩ (fun _ => rfl) (by omega) (by omega) (by omega)
    · -- `%a1 = add i32 %a, %i`
      obtain ⟨s', log', rfl, hr, hl⟩ := vstep_instr_inv rfl rfl h
      cases (hl : log' = log)
      obtain ⟨va1, hva1⟩ := hb1 (by omega)
      obtain ⟨r, hr'⟩ := binop_some (iop := ibinop.Add false false) (l := locals s) (dt := i32) (a := lE aI) (b := lE iI) hva1 hvi
      obtain ⟨v, rfl⟩ := op_any hr' hr
      refine keep _ _ _ _ (acc_add hacc (by decide)) (.inr (.inl ⟨2, by omega, rfl, by rw [hC1]; rfl, rfl, ?_⟩))
      exact lb_next ⟨⟨vi, hvi⟩, hb1, hb2, hb4, hb5⟩ (by omega) (fun _ => rfl) (by omega) (by omega)
    · -- `store i32 %a1, ptr %acc`
      obtain ⟨s', log', rfl, hr, hl⟩ := vstep_instr_inv rfl rfl h
      cases (hl : log' = log)
      obtain ⟨w, hw⟩ := hb2 (by omega)
      obtain ⟨-, hs'⟩ := store_inv (ve := lE a1I) (e := accE) (w := w) hw hacc (hal _) hr
      have hloc : locals s' = locals s := by rw [hs']; rfl
      refine keep _ _ _ _ (hloc ▸ hacc) (.inr (.inl ⟨3, by omega, rfl, by rw [hC1]; rfl, rfl, ?_⟩))
      rw [hloc]; exact ⟨⟨vi, hvi⟩, fun _ => hb1 (by omega), fun _ => hb2 (by omega), fun h => hb4 (by omega),
        fun h => hb5 (by omega)⟩
    · -- `%i1 = add i32 %i, 1`
      obtain ⟨s', log', rfl, hr, hl⟩ := vstep_instr_inv rfl rfl h
      cases (hl : log' = log)
      obtain ⟨c1v, hc1⟩ := c1_some (locals s)
      obtain ⟨r, hr'⟩ := binop_some (iop := ibinop.Add false false) (l := locals s) (dt := i32) (a := lE iI) (b := cI Decimal.Nil.D1) hvi hc1
      obtain ⟨v, rfl⟩ := op_any hr' hr
      refine keep _ _ _ _ (acc_add hacc (by decide)) (.inr (.inl ⟨4, by omega, rfl, by rw [hC1]; rfl, rfl, ?_⟩))
      exact lb_next ⟨⟨vi, hvi⟩, hb1, hb2, hb4, hb5⟩ (by omega) (by omega) (fun _ => rfl) (by omega)
    · -- `%c = icmp ult i32 %i1, 5`
      obtain ⟨s', log', rfl, hr, hl⟩ := vstep_instr_inv rfl rfl h
      cases (hl : log' = log)
      obtain ⟨vi1, hvi1⟩ := hb4 (by omega)
      obtain ⟨c5v, hc5⟩ := c5_some (locals s)
      obtain ⟨r, hr'⟩ := icmp_some (c := Ult) (l := locals s) (dt := i32) (a := lE i1I) (b := cI Decimal.Nil.D5) hvi1 hc5
      obtain ⟨v, rfl⟩ := op_any hr' hr
      refine keep _ _ _ _ (acc_add hacc (by decide)) (.inr (.inl ⟨5, by omega, rfl, by rw [hC1]; rfl, rfl, ?_⟩))
      exact lb_next ⟨⟨vi, hvi⟩, hb1, hb2, hb4, hb5⟩ (by omega) (by omega) (by omega) (fun _ => rfl)
    · -- the end of `loop`: `br i1 %c, label %loop, label %done`, then the phis
      obtain ⟨s', s'', tgt, b, ht, hb, hp, rfl⟩ := vstep_jump_inv rfl h
      simp only [hT1] at ht
      obtain ⟨vc, hvc⟩ := hb5 (by omega)
      obtain ⟨rfl, rfl | rfl⟩ := br_any (op := lE cI') hvc ht
      · simp only [hloop, Option.some.injEq] at hb; subst hb
        rw [hP1] at hp
        obtain ⟨v, hv⟩ := phis_loop (locals s') mdP (hb4 (by omega))
        cases phis_run hv hp
        refine keep _ _ _ _ (acc_add (x := iI) (v := v) hacc (by decide)) (.inr (.inl ⟨0, by omega, rfl, rfl, rfl, ?_⟩))
        exact ⟨bd_add_eq _ _ _, by omega, by omega, by omega, by omega⟩
      · simp only [hdone, Option.some.injEq] at hb; subst hb
        rw [hP2] at hp
        cases phis_run (vs := []) rfl hp
        exact keep _ _ _ _ hacc (.inr (.inr ⟨0, by omega, rfl, rfl, rfl⟩))
  · -- inside `done`
    rw [hC2] at h
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · obtain ⟨s', log', rfl, hr, hl⟩ := vstep_instr_inv rfl rfl h
      cases (hl : log' = log)
      obtain ⟨σ', v, -, rfl⟩ := load_inv (e := accE) hmdR hacc (hal _) hr
      exact keep _ _ _ _ (acc_add hacc (by decide)) (.inr (.inr ⟨1, by omega, rfl, by rw [hC2]; rfl, rfl⟩))
    · exact absurd h (vstep_ret_nil rfl _ _ _ _ hT2)

/-- The `%acc` access of `x` is in range and aligned. -/
theorem acc_ok {F : FTab} {x : VPos} {addr : Z} {aid : N} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr}
    (hx : LInv addr aid va x) (hA : headAccess x = some (i32, accAlign i32 [al4], DTYPE_Base DTYPE_Pointer, accE)) :
    ¬ Bad F x :=
  access_bad_ok addr aid (leP8 addr) hA hx.2.2.2.2.2.1 hx.2.1 (by have := hx.2.2.2.1; omega)
    (by have := hx.2.2.2.2.1; rw [ss_i32]; omega) (by simp only [leP8, Int.sub_self]; decide +kernel)
    (by simp only [leP8, Int.sub_self]; exact ⟨by decide +kernel, Int.dvd_zero _⟩)

/-- **No position of the invariant is `Bad`.** -/
theorem linv_ok {F : FTab} {addr : Z} {aid : N} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr}
    {x : VPos} (hx : LInv addr aid va x) : ¬ Bad F x := by
  obtain ⟨-, -, -, -, -, mdA, mdS, mdT0, mdP, mdL, mdA1, mdS2, mdI1, mdC, mdT1, mdR, mdT2,
    -, -, -, hC1, -, -, hC2, -, -, -⟩ := ls_facts
  rcases hx.2.2.2.2.2.2.2.2 with ⟨-, hc, -⟩ | ⟨k, hk, -, hc, -⟩ | ⟨k, hk, -, hc, -⟩
  · exact not_bad_of_quiet (fun i c h => by rw [hc] at h; cases h)
  · rw [hC1] at hc
    obtain rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    · exact acc_ok hx (by unfold headAccess; rw [hc]; rfl)
    · exact quiet_head hc rfl
    · exact acc_ok hx (by unfold headAccess; rw [hc]; rfl)
    · exact quiet_head hc rfl
    · exact quiet_head hc rfl
    · exact not_bad_of_quiet (fun i c h => by rw [hc] at h; cases h)
  · rw [hC2] at hc
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact acc_ok hx (by unfold headAccess; rw [hc]; rfl)
    · exact not_bad_of_quiet (fun i c h => by rw [hc] at h; cases h)

theorem linv_steps {F : FTab} {addr : Z} {aid : N} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr}
    {x y : VPos} (hx : LInv addr aid va x) (h : VStepsN F3_loop_sumV F x y) : LInv addr aid va y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (linv_step hx h1.1)

/-- **`RunHypF3` holds on `loop_sum.ll`** at every position `Reach` admits. -/
theorem runHypF3_loop_sum : GlueF3.RunHypF3 F3_loop_sumP := by
  have key : ∀ F x, Reach F3_loop_sumP F x → ¬ Bad F x := by
    intro F x hx
    obtain ⟨fv, a, s0, x0, -, hVE, hs, hpin, hpa⟩ := hx
    rw [lower_F3_loop_sum] at hVE hs hpin
    obtain ⟨hfind, -, -, hinit, hlen, mdA, mdS, mdT0, -, -, -, -, -, -, -, -, -, hcode, -⟩ := ls_facts
    obtain ⟨va, s, rfl, hkeys, hlive⟩ := main0_entry ls_defs ls_decls ls_globals hfind hlen hVE hpin hpa
    -- the alloca
    have hAl := alloca_al i32 8 s.1 rfl
    generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 8 = addr at hAl
    have hpos : 0 < addr.toInt := haddr ▸ Equiv.Sim.VMainF1.next_key_pos _ _
    have h72 : addr.toInt ≤ 72 := haddr ▸ nk8_le _ hkeys
    have hdvd : (8:Int) ∣ addr.toInt := haddr ▸ RunHypF3frExamples.nk_dvd8 _
    generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
    generalize Equiv.Bridge.VState.allocStack _ aid addr _ = σ1 at hAl
    let s1 := withLocals (σ1, s.2) (Maps.add accI (pvA addr aid) (locals s))
    have hlp : Maps.lookup accI (locals s1) = some (pvA addr aid) := RMLaw.lookup_add_eq _ _ _
    have hc0 : (entryFrm lsDf lsB0 (some va)).code = ((IId accI, INSTR_Alloca i32 [al8]), mdA) ::
        [((IVoid 0, INSTR_Store (i32, cI Decimal.Nil.D0) (RunHypF3Pairs.ptrT, accE) [al4]), mdS)] := hcode
    -- position 0: the alloca
    cases hs with
    | refl =>
      refine alloca_ok hc0 rfl ?_
      have ha : nextAddr s.1 8 ≤ 72 := by
        unfold nextAddr; rw [show N.ofNat 8 = (8 : N) from rfl, haddr]; exact h72
      rw [show (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 by decide +kernel,
        show (declAlign i32 [al8]).toNat = 8 by decide +kernel]
      show AllocOk (vlive s.1) 4 8 (nextAddr s.1 8)
      unfold AllocOk BV Equiv.Ops.PlaceOk.B; omega
    | step h1 hs =>
    obtain ⟨s1', log1, rfl, hr1, hl1⟩ := vstep_instr_inv hc0 rfl h1.1
    cases (RunsTo.det hr1 (alloca_step F accI i32 [al8] mdA _ rfl s σ1 _ hAl)).2
    have hlog1 : log1 aid = some (leP8 addr) := by
      obtain ⟨n, v, base, aid', hn, hv, hp, rfl⟩ := hl1
      have hn1 : n = 1 := hn
      subst hn1
      rw [hlp] at hv; cases hv; cases hp
      simp [leP8]
    have hal : ∀ msg, Vellvm.Semantics.Attributes.assert_alignment (pvA addr aid) [al4] msg = raise_ret () :=
      hal4 addr aid (Int.dvd_trans (by decide) hdvd)
    -- position 1: the store; after it, the end of `entry` satisfies `LInv`
    cases hs with
    | refl =>
      exact access_bad_ok addr aid (leP8 addr) rfl hlp hlog1 (by omega)
        (by rw [ss_i32]; omega) (by simp only [leP8, Int.sub_self]; decide +kernel)
        (by simp only [leP8, Int.sub_self]; exact ⟨by decide +kernel, Int.dvd_zero _⟩)
    | step h2 hs =>
    obtain ⟨s2, log2, rfl, hr2, hl2⟩ := vstep_instr_inv rfl rfl h2.1
    cases (hl2 : log2 = log1)
    obtain ⟨-, hs2⟩ := store_inv (ve := cI Decimal.Nil.D0) (e := accE) (w := _) rfl hlp (hal _) hr2
    refine linv_ok (linv_steps ⟨rfl, hlog1, hdvd, hpos, h72, ?_, rfl, rfl, .inl ⟨hinit, rfl, rfl⟩⟩ hs)
    rw [hs2]; exact hlp
  exact ⟨fun F x hx hb => key F x hx (.inl hb), fun F x hx hb => key F x hx (.inr (.inl hb)),
    fun F x hx hb => key F x hx (.inr (.inr (.inl hb))), fun F x hx hb => key F x hx (.inr (.inr (.inr hb)))⟩

end Equiv.Whole.RunHypF3Loop
