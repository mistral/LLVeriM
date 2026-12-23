import Equiv.Whole.ArgvSealedOpDeepA
import Equiv.Whole.F6MemKeep

/-!
# The run of an F6 `op` head as a `RunsTo`

`ArgvSealedF6.OpDeepAids` takes a `RunsTo F (denote_exp' none op) x.st v s'`, which quantifies over
every runner. A `VStep6` at a head `%id = op` gives only the run under `VRun (mcfg_ctx F)`. This
file rebuilds the `RunsTo` from that run, for `ArgvSealedStepF6.locals_op`:

* `OpRun F t`: every returning `VRun (mcfg_ctx F)` of `t` keeps the state, and is a `RunsTo` (to
  the same state). It is closed under `bind` (`OpRun.bind`) and holds for `Ret`, `EOU_to_itree`,
  an F5 atom (`OpRun.atom5`: `keepS_atom5`, `atomVal5_of_run`, `OpdF5.VRun_atom5`), a list of them
  (`OpRun.mapM`) and a memory event whose handler keeps the state (`OpRun.mem`, used at
  `inttoptr`/`ptrtoint` through `F6MemKeep.keepsSame_conv`).
* **`runsTo_of_vrun_op5`**: at a reached head `%id = op` of an F6 program, a returning run of `op`
  keeps the state and is a `RunsTo`. The operands are F5 atoms (`opd_atomD5`); an operation that
  no F6 head lowers to (`freeze`, splat, the constants) is excluded by `head_opX6`.
* `vstep6_op`: a `VStep6` at an `op` head is `VStep.instr` (as `ArgvSealedF6.vstep6_load`).
-/

namespace Equiv.Whole.OpRunsToF6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.EOU
open Equiv.Whole.RunHypF3 (FTab VPos RunsTo isCall)
open Equiv.Whole.F6 (Reach6 VStep6)
open Equiv.Sim.VInstr
open Equiv.Whole.RelF4 (vrun_bind_ret vrun_ret_ret vrun_eou_ret KeepsSame)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- Every returning run of `t` under `VRun (mcfg_ctx F)` keeps the state and is a `RunsTo`. -/
def OpRun (F : FTab) {X : Type} (t : CFGtop X) : Prop :=
  ∀ s s1 v, TauTo (VRun (mcfg_ctx F) t s) (Ret (s1, v)) → s1 = s ∧ RunsTo F t s v s

theorem OpRun.ret (F : FTab) {X : Type} (x : X) : OpRun F (Ret x : CFGtop X) := by
  intro s s1 v h
  obtain ⟨rfl, rfl⟩ := vrun_ret_ret h
  exact ⟨rfl, fun r _ k => by rw [bind_ret_l]; exact .refl _⟩

theorem OpRun.eou (F : FTab) {X : Type} (e : EOU X) : OpRun F (EOU_to_itree e : CFGtop X) := by
  intro s s1 v h
  obtain ⟨rfl, hs⟩ := vrun_eou_ret h
  exact ⟨hs, fun r _ k => TauTo.of_eq (VRun_EOU_ret r v k s)⟩

theorem OpRun.bind {F : FTab} {X Y : Type} {t : CFGtop X} {k : X → CFGtop Y} (ht : OpRun F t)
    (hk : ∀ a, OpRun F (k a)) : OpRun F (ITree.bind t k) := by
  intro s s1 v h
  obtain ⟨s', a, h1, h2⟩ := vrun_bind_ret h
  obtain ⟨rfl, R1⟩ := ht s s' a h1
  obtain ⟨rfl, R2⟩ := hk a s' s1 v h2
  exact ⟨rfl, fun r hr k' => by
    rw [bind_bind]; exact (R1 r hr (fun a => ITree.bind (k a) k')).trans (R2 r hr k')⟩

/-- **An F5 atom** keeps the state (`keepS_atom5`) and runs to its `atomVal5` under any runner. -/
theorem OpRun.atom5 {F : FTab} {gl : List global_id} {dt : dtyp} {e : exp dtyp}
    (h : Equiv.Corr.atomD5 gl e = true) : OpRun F (denote_exp' (some dt) e) := by
  intro s s1 v hev
  have hval := ArgvSealedF6.atomVal5_of_run _ gl dt e h s s1 v hev
  exact ⟨ArgvSealedF6.keepS_atom5 _ gl dt e h s s1 v hev,
    fun r _ k => Equiv.Sim.OpdF5.VRun_atom5 r _ e k s v hval⟩

theorem OpRun.mapM {F : FTab} (es : List (dtyp × exp dtyp))
    (h : ∀ te ∈ es, OpRun F (denote_exp' (some te.1) te.2)) :
    OpRun F (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) := by
  induction es with
  | nil => simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]; exact OpRun.ret F _
  | cons a es ih =>
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact (h a (by simp)).bind fun _ =>
      (ih fun te hte => h te (by simp [hte])).bind fun _ => OpRun.ret F _

/-- **A memory event whose handler keeps Vellvm's memory state** (`KeepsSame`). -/
theorem OpRun.mem {F : FTab} {X : Type} (e : MemoryE X) (he : KeepsSame (handle_memoryM e)) :
    OpRun F (Vis (memE e) Ret : CFGtop X) := by
  intro s s1 v h
  rw [Equiv.Whole.RunHypF3.VRun_mem_bind, Equiv.Ops.memM_interp_eq_runMemE] at h
  generalize hR : Equiv.Ops.runMemE (handle_memoryM e) s.1 = R at h
  cases R with
  | raise_ret q =>
    obtain ⟨σ', w⟩ := q
    simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l, VRun_ret] at h
    cases Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.tau_inv
      (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv h)))
    have hσ := he _ _ _ hR
    subst hσ
    refine ⟨rfl, fun r _ k => ?_⟩
    rw [bind_vis]
    simp only [bind_ret_l]
    exact r.mem e k s s.1 _ (by rw [Equiv.Ops.memM_interp_eq_runMemE, hR]; rfl)
  | _ =>
    simp only [EOU_to_itree, raise, raiseUB, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, bind_vis, bind_bind] at h
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h).elim

section Op
open Equiv.Sim.InstrF2
open Equiv.FragX Equiv.Fragment Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.TypToDtyp
set_option linter.unusedSimpArgs false

/-- **The run of a reached F6 `op` head is a `RunsTo`** (helper for
`locals_op`): a returning `VRun (mcfg_ctx F)` of `op` from any state `s` keeps `s` and gives
`RunsTo F (denote_exp' none op) s v s`, the premise of `OpDeepAids`. -/
theorem runsTo_of_vrun_op5 {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {id : raw_id}
    {op : exp dtyp} {md : List (metadata dtyp)} {c : code dtyp} (hp : Equiv.Fragment.InF6 p) (hx : Reach6 p F x)
    (hc : x.top.code = ((IId id, INSTR_Op op), md) :: c) {s s1 : FusedS} {v : dvalue}
    (hev : TauTo (VRun (mcfg_ctx F) (denote_exp' none op) s) (Ret (s1, v))) :
    s1 = s ∧ RunsTo F (denote_exp' none op) s v s := by
  refine (?_ : OpRun F (denote_exp' none op)) s s1 v hev
  have A : ∀ o ∈ Equiv.Corr.opOpdsD op, OpRun F (denote_exp' (some o.1) o.2) :=
    fun o ho => OpRun.atom5 (ArgvSealedF6.opd_atomD5 hp hx hc ho)
  cases op with
  | OP_IBinop iop t a b =>
    rw [denote_exp'_ibinop]
    exact (A (t, a) (by simp [Equiv.Corr.opOpdsD])).bind fun _ =>
      (A (t, b) (by simp [Equiv.Corr.opOpdsD])).bind fun _ => OpRun.eou F _
  | OP_ICmp ss cmp t a b =>
    rw [denote_exp'_icmp]
    exact (A (t, a) (by simp [Equiv.Corr.opOpdsD])).bind fun _ =>
      (A (t, b) (by simp [Equiv.Corr.opOpdsD])).bind fun _ => OpRun.eou F _
  | OP_FBinop fop fm t a b =>
    rw [Equiv.Sim.VInstrFloat.denote_exp'_fbinop]
    exact (A (t, a) (by simp [Equiv.Corr.opOpdsD])).bind fun _ =>
      (A (t, b) (by simp [Equiv.Corr.opOpdsD])).bind fun _ => OpRun.eou F _
  | OP_FCmp cmp fm t a b =>
    rw [Equiv.Sim.VInstrFloat.denote_exp'_fcmp]
    exact (A (t, a) (by simp [Equiv.Corr.opOpdsD])).bind fun _ =>
      (A (t, b) (by simp [Equiv.Corr.opOpdsD])).bind fun _ => OpRun.eou F _
  | OP_Fneg fm ta =>
    obtain ⟨t, a⟩ := ta
    rw [Equiv.Sim.VInstrFloat.denote_exp'_fneg]
    exact (A (t, a) (by simp [Equiv.Corr.opOpdsD])).bind fun _ => OpRun.eou F _
  | OP_Select fm cc xx yy =>
    obtain ⟨tc, cc⟩ := cc; obtain ⟨tx, xx⟩ := xx; obtain ⟨ty, yy⟩ := yy
    rw [denote_exp'_select]
    exact (A (tc, cc) (by simp [Equiv.Corr.opOpdsD])).bind fun _ =>
      (A (tx, xx) (by simp [Equiv.Corr.opOpdsD])).bind fun _ =>
      (A (ty, yy) (by simp [Equiv.Corr.opOpdsD])).bind fun _ => OpRun.eou F _
  | OP_ShuffleVector a b m =>
    obtain ⟨ta, a⟩ := a; obtain ⟨tb, b⟩ := b; obtain ⟨tm, m⟩ := m
    rw [denote_exp'_shuffle]
    exact (A (ta, a) (by simp [Equiv.Corr.opOpdsD])).bind fun _ =>
      (A (tb, b) (by simp [Equiv.Corr.opOpdsD])).bind fun _ =>
      (A (tm, m) (by simp [Equiv.Corr.opOpdsD])).bind fun _ => OpRun.eou F _
  | OP_Conversion cv t a t' =>
    have ha := A (t, a) (by simp [Equiv.Corr.opOpdsD])
    cases cv with
    | CONV_Pure cp =>
      rw [denote_exp'_conv]; exact ha.bind fun _ => OpRun.eou F _
    | CONV_Bitcast =>
      rw [Equiv.Sim.VInstrFloat.denote_exp'_bitcast]; exact ha.bind fun _ => OpRun.eou F _
    | CONV_Impure ct =>
      rw [Equiv.Sim.InstrF6Ptr.denote_exp'_convImpure]
      exact ha.bind fun w => OpRun.mem _ (Equiv.Whole.F6MemKeep.keepsSame_conv ct t w t')
  | OP_GetElementPtr fl dt a idxs =>
    obtain ⟨dt2, a⟩ := a
    rw [Equiv.Sim.InstrF3.denote_exp'_gep]
    exact (A (dt2, a) (by simp [Equiv.Corr.opOpdsD])).bind fun _ =>
      (OpRun.mapM idxs fun te hte => A te (by simp [Equiv.Corr.opOpdsD, hte])).bind fun _ =>
        OpRun.eou F _
  | OP_ExtractValue a idxs =>
    obtain ⟨ta, a⟩ := a
    rw [denote_exp'_extractvalue]
    exact (A (ta, a) (by simp [Equiv.Corr.opOpdsD])).bind fun _ => OpRun.eou F _
  | OP_InsertValue a b idxs =>
    obtain ⟨ta, a⟩ := a; obtain ⟨tb, b⟩ := b
    rw [denote_exp'_insertvalue]
    exact (A (ta, a) (by simp [Equiv.Corr.opOpdsD])).bind fun _ =>
      (A (tb, b) (by simp [Equiv.Corr.opOpdsD])).bind fun _ => OpRun.eou F _
  | OP_ExtractElement a b =>
    obtain ⟨ta, a⟩ := a; obtain ⟨tb, b⟩ := b
    rw [denote_exp'_extractelement]
    exact (A (ta, a) (by simp [Equiv.Corr.opOpdsD])).bind fun _ =>
      (A (tb, b) (by simp [Equiv.Corr.opOpdsD])).bind fun _ => OpRun.eou F _
  | OP_InsertElement a b i =>
    obtain ⟨ta, a⟩ := a; obtain ⟨tb, b⟩ := b; obtain ⟨ti, i⟩ := i
    rw [denote_exp'_insertelement]
    exact (A (ta, a) (by simp [Equiv.Corr.opOpdsD])).bind fun _ =>
      (A (tb, b) (by simp [Equiv.Corr.opOpdsD])).bind fun _ =>
      (OpRun.eou F _).bind fun _ =>
      (A (ti, i) (by simp [Equiv.Corr.opOpdsD])).bind fun _ => OpRun.eou F _
  | _ =>
    exfalso
    obtain ⟨id0, op0, ha, hop, hX⟩ := ArgvSealedF6.head_opX6 hp hx hc
    cases op0 <;> simp [ft_exp] at hop
    all_goals cases id0 <;> simp [instrX, instrOk, opOk, opX, opF2, opF3, opF5, opF6, instrF3] at hX

end Op

/-! ## The step -/

section Step
open Equiv.Whole.GlueF4 (libIntr? libIO?)

/-- **A `VStep6` at an `op` head** is `VStep.instr`: the operation's run from `x.st` to `y.st`, the
top frame's code advanced past it, the callers kept (as `ArgvSealedF6.vstep6_load`). -/
theorem vstep6_op {q : mcfg dtyp} {F : FTab} {x y : VPos} {id : raw_id} {op : exp dtyp}
    {md : List (metadata dtyp)} {c : code dtyp} (hxy : VStep6 q F x y)
    (hcode : x.top.code = ((.IId id, INSTR_Op op), md) :: c) :
    RunsTo F (denote_instr ((.IId id, INSTR_Op op), md) x.top.va) x.st () y.st ∧
      y.top = { x.top with code := c } ∧ y.callers = x.callers := by
  obtain ⟨⟨hS, -, -⟩ | ⟨hL, hLH⟩, -⟩ := hxy
  · cases hS with
    | instr fr i c' cs s s' log log' hc _ hrun _ =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj (hc.symm.trans hcode)
      exact ⟨hrun, rfl, rfl⟩
    | call fr i c' cs s s1 log dt cc fv args kV dfg b0 hc hcall =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj (hc.symm.trans hcode)
      simp [isCall] at hcall
    | jump fr cs s s' s'' log tgt b hc => exact absurd (hc.symm.trans hcode) (by simp)
    | ret fr c0 cs s s2 s3 log v fm hc => exact absurd (hc.symm.trans hcode) (by simp)
  · cases hL with
    | intr fr i c' cs s s' log log' n hc hn =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj (hc.symm.trans hcode)
      simp [libIntr?] at hn
    | io fr i c' cs s s1 s' log dt cc fv args kV ld bs hc =>
      have := hLH _ _ hcode (by simp [libIntr?])
      simp [libIO?] at this

/-- **The run of a reached `op` head** writes the operation's value into the frame and keeps the
rest of the state; that value comes with a `RunsTo` (`runsTo_of_vrun_op5`). -/
theorem op_step_run {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos} {id : raw_id}
    {op : exp dtyp} {md : List (metadata dtyp)} {c : code dtyp} (hp : Equiv.Fragment.InF6 p) (hx : Reach6 p F x)
    (hc : x.top.code = ((IId id, INSTR_Op op), md) :: c)
    (hrun : RunsTo F (denote_instr ((IId id, INSTR_Op op), md) x.top.va) x.st () y.st) :
    ∃ v, RunsTo F (denote_exp' none op) x.st v x.st ∧
      y.st = withLocals x.st (Maps.add id v (locals x.st)) := by
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  simp only [VRunner, VRun_ret] at h0
  rw [denote_instr_op, bind_bind, VRun_bind] at h0
  obtain ⟨⟨s1, v⟩, hev, hk⟩ := Equiv.Whole.RelF4.tauTo_bind_ret_inv4 h0
  simp only [lwrite_eq, bind_vis, bind_ret_l, VRun_write, VRun_ret] at hk
  have hst := Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.tau_inv
    (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv hk)))
  simp only [Prod.mk.injEq, and_true] at hst
  obtain ⟨rfl, hR⟩ := runsTo_of_vrun_op5 hp hx hc hev
  exact ⟨v, hR, hst.symm⟩

end Step

end Equiv.Whole.OpRunsToF6
