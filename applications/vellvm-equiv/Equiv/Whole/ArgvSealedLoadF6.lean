import Equiv.Whole.ArgvSealedF6
import Equiv.Whole.F6MemTypingAidsDeep
import Equiv.Sim.MemTransferKept
import Equiv.Whole.F6MemTypingStep

/-!
# `ArgvSealed` at a `load`

The load locals case of `argvSealed_step'`: the value a `load` binds carries no `ArgvHolder` deep id.

* `load_aids_src`: a returning Vellvm `load` keeps the state, and each deep id of its value is carried
  by a byte of the memory whose owner the address's provenance may access (`read_bytes_src`, then
  `deser_aidsDeep`).
* `load_sealed`: at a sealed position, through an address of one allocation id that is not an
  `ArgvHolder` (`NoWildAccess`, `argvSealed_eval`), such a byte is owned by that id or by nobody, so
  `ArgvSealed`'s memory clause excludes every `ArgvHolder` id from the value.
* The run side, for `ArgvSealedStepF6.locals_load`: `vstep6_load` (a `VStep6` at a `load` head is
  `VStep.instr`: the instruction's run, the frame's code advanced, the callers kept), `instrMd_of_inF6`
  (an instruction of `lower p` has positional metadata, so `loadMdNone`) and `load_run5` (a returning
  `load` at an F5 address atom: the address's `atomVal5`, the memory event and the new local).
-/

namespace Equiv.Whole.ArgvSealedF6

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.MemoryBytes (memory_byte)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.AidsDeep (dvAidsDeep)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **A returning `load` reads old bytes**: it keeps Vellvm's state, and each deep id of its value is
carried by a byte of the memory whose owner the address's provenance may access. -/
theorem load_aids_src (dt : dtyp) (p : ptr) (σ σ' : Equiv.Bridge.VState) (v : dvalue)
    (h : Equiv.Ops.runMemE (handle_memoryM (Load dt (DVALUE_Base (DVALUE_Pointer p)))) σ = .raise_ret (σ', v)) :
    σ' = σ ∧ ∀ k ∈ dvAidsDeep v, ∃ z mb o, read_byte_raw_mem (Equiv.Ops.memV σ) z = some (mb, o) ∧
      Vellvm.Semantics.Interfaces.Provenance.access_allowed p.2 o = true ∧ k ∈ Equiv.Whole.GlueF4.mbAids mb := by
  simp only [handle_memoryM, read_dvalue, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind,
    Equiv.Ops.runMemE_lift] at h
  obtain ⟨⟨σ1, bs⟩, hb, h2⟩ := Equiv.Whole.RelF4.eou_bind_ret h
  obtain ⟨rfl, hsrc⟩ := Equiv.Sim.MemTransferKept.read_bytes_src σ p.1 p.2 _ hb
  cases hm : Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue bs dt with
  | raise_ret w =>
    rw [hm] at h2; cases h2
    refine ⟨rfl, fun k hk => ?_⟩
    obtain ⟨mb, hmb, hk'⟩ := Equiv.Whole.F6MemTyping.deser_aidsDeep hm k hk
    obtain ⟨z, o, hz, ho⟩ := hsrc mb hmb
    exact ⟨z, mb, o, hz, ho, hk'⟩
  | _ => rw [hm] at h2; cases h2

/-- Provenance `some [aid]` accesses only bytes owned by `aid` or by nobody. -/
theorem access_one {aid : N} {o : Option N}
    (h : Vellvm.Semantics.Interfaces.Provenance.access_allowed (some [aid]) o = true) :
    ∀ k, o = some k → k = aid := by
  rintro k rfl
  have : (N.eqb k aid || false) = true := h
  rw [Bool.or_false] at this
  exact (Vellvm.Semantics.Interfaces.Sizeof.N_eqb_iff k aid).1 this

/-- **The loaded value is sealed**: at a sealed position, a `load` through a pointer of one
allocation id that is not an `ArgvHolder` returns a value with no `ArgvHolder` deep id, and keeps
Vellvm's state. -/
theorem load_sealed {q : Vellvm.Syntax.CFG.mcfg dtyp} {x : VPos} (hS : ArgvSealed q x) (dt : dtyp)
    (a : Z) (aid : N) (hna : ¬ ArgvHolder x aid) {σ' : Equiv.Bridge.VState} {v : dvalue}
    (h : Equiv.Ops.runMemE (handle_memoryM (Load dt (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))) x.st.1 =
      .raise_ret (σ', v)) :
    σ' = x.st.1 ∧ ∀ k ∈ dvAidsDeep v, ¬ ArgvHolder x k := by
  obtain ⟨rfl, hsrc⟩ := load_aids_src dt _ _ _ v h
  refine ⟨rfl, fun k hk => ?_⟩
  obtain ⟨z, mb, o, hz, ho, hk'⟩ := hsrc k hk
  have hone := access_one ho
  exact hS.2.1 z mb o hz (fun k' hk'' => by rw [hone k' hk'']; exact hna) k hk'

/-- **`load_sealed` at any address value**: a returning `load` at a sealed position, whose address is
(if a pointer) of one allocation id that is not an `ArgvHolder`, keeps Vellvm's state and returns a
value with no `ArgvHolder` deep id. A non-pointer address does not return (`mub`). -/
theorem load_sealed' {q : Vellvm.Syntax.CFG.mcfg dtyp} {x : VPos} (hS : ArgvSealed q x) (dt : dtyp)
    (a : dvalue) (ha : ∀ p, a = DVALUE_Base (DVALUE_Pointer p) →
      ∃ aid, Equiv.Bridge.VPtr.aid? p = some aid ∧ ¬ ArgvHolder x aid)
    {σ' : Equiv.Bridge.VState} {v : dvalue}
    (h : Equiv.Ops.runMemE (handle_memoryM (Load dt a)) x.st.1 = .raise_ret (σ', v)) :
    σ' = x.st.1 ∧ ∀ k ∈ dvAidsDeep v, ¬ ArgvHolder x k := by
  have h' := h
  simp only [handle_memoryM] at h'
  split at h'
  · rename_i pa
    obtain ⟨aid, hid, hna⟩ := ha pa rfl
    obtain ⟨z, pr⟩ := pa
    match pr, hid with
    | some [_], rfl => exact load_sealed hS dt z aid hna h
  · cases h'

/-! ## The run side -/

section Run
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.CFG Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Denotation Vellvm.Syntax.RawIdMaps Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (FTab RunsTo isCall TauTo.not_vis_ret TauTo.ret_ret TauTo.tau_inv
  VRun_mem_bind)
open Equiv.Whole.GlueF4 (libIntr? libIO?)
open Equiv.Whole.F6 (VStep6)

/-- **A `VStep6` at a `load` head** is `VStep.instr`: the load's run from `x.st` to `y.st`, the top
frame's code advanced past it, the callers kept. (`call` needs `isCall`, `jump`/`ret` an empty code,
`LibCallStep.intr` a `libIntr?` callee, and `.io` `LibHeadOK`'s `libIO?`; a `load` has none.) -/
theorem vstep6_load {q : mcfg dtyp} {F : FTab} {x y : VPos} {id : raw_id} {t : dtyp}
    {pa : dtyp × exp dtyp} {anns : List (annotation dtyp)} {md : List (metadata dtyp)}
    {c : code dtyp} (hxy : VStep6 q F x y)
    (hcode : x.top.code = ((.IId id, INSTR_Load t pa anns), md) :: c) :
    RunsTo F (denote_instr ((.IId id, INSTR_Load t pa anns), md) x.top.va) x.st () y.st ∧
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

/-- **An instruction of a block of `lower p` has positional metadata**, for `p` in F6
(`blockX`'s `mdOk`, through `Lower.md_ok`). -/
theorem instrMd_of_inF6 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {d : Equiv.Corr.VDef}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions) {vb : block dtyp} (hvb : vb ∈ d.df_instrs.blks)
    {i : instr_id × instr dtyp} {md : Equiv.Corr.VMd} (hi : (i, md) ∈ vb.blk_code) :
    Equiv.Corr.mdPosOnly md = true := by
  obtain ⟨d0, hd0, rfl⟩ := Equiv.Corr.FactsF6.lower_def_mem hd
  obtain ⟨rt, -, hbs, -⟩ := Equiv.Corr.FactsF6.defX6_parts (Equiv.Corr.FactsF6.defX6_of_inF6 hp hd0)
  rw [Equiv.Corr.LowerF4.lowerDef_blks, List.mem_map] at hvb
  obtain ⟨b, hb, rfl⟩ := hvb
  rw [Equiv.Corr.LowerF4.lowB_code, List.mem_map] at hi
  obtain ⟨⟨⟨id0, i0⟩, md0⟩, hm, he⟩ := hi
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  have hbx := hbs b hb
  simp only [Equiv.FragX.blockX, Bool.and_eq_true, List.all_eq_true] at hbx
  exact Equiv.Corr.Lower.md_ok _ _ _ (hbx.1.2 _ hm).2

/-- **A returning `load` at an F5 address atom** (`UBFreeF4VecPadOnly.MemStep.load_run` at
`atomD5`, through `F6MemTyping.atom5_step`): the address is its `atomVal5`, the memory event returns,
and the result is bound to `id`. -/
theorem load_run5 (F : FTab) (gl : List global_id) (id : raw_id) (t pt : dtyp) (e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (s s' : FusedS)
    (hmd : Equiv.Corr.loadMdNone md = true) (he : Equiv.Corr.atomD5 gl e = true)
    (hrun : RunsTo F (denote_instr ((IId id, INSTR_Load t (pt, e) anns), md) va) s () s') :
    ∃ a σ' v, Equiv.Sim.OpdF5.atomVal5 (locals s) (globals s) (some pt) e = some a ∧
      Equiv.Ops.runMemE (handle_memoryM (Load t a)) s.1 = .raise_ret (σ', v) ∧
      s' = withLocals (σ', s.2) (Maps.add id v (locals s)) := by
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  rw [Equiv.Sim.InstrF3.denote_instr_load id t pt e anns md va hmd, bind_bind] at h0
  obtain ⟨a, hav, h2⟩ := Equiv.Whole.F6MemTyping.atom5_step gl pt e he _ s s' ()
    (by simpa only [VRunner, VRun_ret] using h0)
  refine ⟨a, ?_⟩
  rcases Equiv.Sim.InstrF3.assert_alignment_cases a anns (Equiv.Sim.InstrF3.loadAlignMsg md) with hal | hal <;>
    rw [hal, bind_bind] at h2
  · rw [VRun_EOU_ret] at h2
    simp only [VRunner] at h2
    rw [bind_bind, Equiv.Sim.InstrF3.load_eq, bind_vis, VRun_mem_bind, Equiv.Ops.memM_interp_eq_runMemE] at h2
    generalize hR : Equiv.Ops.runMemE (handle_memoryM (Load t a)) s.1 = R at h2
    cases R with
    | raise_ret r =>
      obtain ⟨σ', v⟩ := r
      simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l, lwrite_eq, bind_vis] at h2
      have h3 := TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h2))
      rw [VRun_write] at h3
      simp only [VRun_ret] at h3
      have := TauTo.ret_ret (TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h3)))
      cases this
      exact ⟨σ', v, hav, rfl, rfl⟩
    | _ =>
      simp only [EOU_to_itree, raise, raiseUB, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis, bind_bind] at h2
      exact (TauTo.not_vis_ret h2).elim
  · rw [VRun_EOU_ub] at h2
    simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h2
    exact (TauTo.not_vis_ret h2).elim

end Run

end Equiv.Whole.ArgvSealedF6
