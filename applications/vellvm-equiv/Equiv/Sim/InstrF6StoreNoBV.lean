import Equiv.Sim.InstrF6Mem

/-!
# `R_F6` gives `StoreNoBVAt` (the store-value premise of memptrs' step)

`MemPtrsStepF6.storeOk_of` needs, at a reached `store`
head, that the stored value has no `DVALUE_B` leaf. The shared per-position statement is
`F6Typing.StoreNoBVAt F x`. This file proves it from the F6 relation:

* `StoreNoBVAt F x`: a **local bridge**, `F6Typing.StoreNoBVAt`'s text with `InstrF6Store.noBV`
  (the two `noBV` definitions are identical copies).
* `storeNoBVAt_of_rel`: `R_F6 (lower p) ws m F genv o μ x cv cl` (with `CorrWith`, `InF6`) gives
  `StoreNoBVAt F x`. At a `store` head the relation's `CodeRel` relates the stored operand
  (`InstRel.store`); `StoreNoBVF6W.opd_valW` evaluates it to a `ValRel`-related value, and
  `InstrF6Store.noBV_of_valRel` gives `noBV`. The operand's Vellvm value is unique (`EvalTo.det`).
  A non-`store` head makes the statement vacuous. No run hypothesis is used.
* `StoreNoBVF6W.opd_valW` and `StoreNoBVF6W.storeNoBVAt_of_relW {wild}` are stated in this file,
  and `storeNoBVAt_of_rel` is `storeNoBVAt_of_relW` at `wild := false`.
* Rule 6 is in `InstrF6StoreNoBVExamples`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (MemMap)
open Equiv.Whole.RunHypF3 (FTab VPos EvalTo)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Sim.InstrF6StoreNoBV

/-- **Every value stored at `x`'s head has no `DVALUE_B` leaf** (local bridge of
`F6Typing.StoreNoBVAt` with `InstrF6Store.noBV`). -/
def StoreNoBVAt (F : FTab) (x : VPos) : Prop :=
  ∀ (id : instr_id) (t : dtyp) (ev : exp dtyp) (pa : dtyp × exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp) (v : dvalue),
    x.top.code = ((id, INSTR_Store (t, ev) pa anns), md) :: c → EvalTo F (some t) ev x.st v →
    Equiv.Sim.InstrF6Store.noBV v = true

end Equiv.Sim.InstrF6StoreNoBV

/-! ## The `{wild}` form (`storeNoBVAt_of_rel` is its `false` instance; the names stay in
`Equiv.Whole.StoreNoBVF6W`) -/

namespace Equiv.Whole.StoreNoBVF6W

open Equiv.Bridge (TyRel ValRel)
open Equiv.Sim.InstrF6Mem (memTyD6)
open Equiv.Sim.OpdF5 (atomVal5)

/-- **A stored operand evaluates to a `ValRel`-related value, with no locals invariant**
(`InstrF6Mem.opd_val6` without `hL`/`hxv`, and without its pointer-provenance conclusions). -/
theorem opd_valW {μ : MemMap} {m : LLVM2Lean.IR.Module} {sc : Equiv.Corr.Scope} {Γ : LLVM2Lean.IR.Ctx}
    {l : Vellvm.Semantics.Handlers.local_env} {ρ : LLVM2Lean.IR.Env} {s : LLVM2Lean.IR.St}
    {dt : dtyp} {v : exp dtyp} {vo : LLVM2Lean.IR.Opd} {t : LLVM2Lean.IR.Ty} (o : FVM.Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc dt v vo)
    (ha : Equiv.Corr.atomD5 gl v = true) (hd : memTyD6 dt = true)
    (hk : Equiv.Corr.isLocalD v = true ∨ dt = .DTYPE_Base .DTYPE_Pointer ∨ Equiv.Corr.ptrFreeD dt = true)
    (ht : TyRel dt t) (hc : LLVM2Lean.IR.Opd.check m Γ vo t = .ok ())
    (hG : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s) (hgo : Equiv.Sim.InstrF4Mem.GlobalOpd m v) :
    ∃ (dv : dvalue) (w : LLVM2Lean.IR.Val), atomVal5 l genv (some dt) v = some dv ∧
      ValRel μ.ι dt dv w := by
  letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv, w, t', hl, -, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hx
    have htt : t' = t := by
      simp only [LLVM2Lean.IR.Opd.check, hΓ] at hc
      have hc' : t' = t ∧ t.sized = true := by simpa [LLVM2Lean.IR.req] using hc
      exact hc'.1
    subst htt
    obtain rfl := Equiv.Sim.Instr.TyRel.inj ht' ht
    exact ⟨dv, w, by simp [atomVal5, Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2,
      Equiv.Sim.VInstr.atomVal, hl], hv⟩
  | const hK =>
    rcases hk with hk | rfl | hpf
    · cases hK <;> simp [Equiv.Corr.isLocalD] at hk
    · cases ht
      obtain ⟨a, w, h1, -, h3⟩ := Equiv.Sim.AddrOpdF6W.opd_ptr_val6W o hE (.const hK)
        (Equiv.Sim.InstrF5Mem.atomD4_of_opdRel_ptr5 (.const (sc := sc) hK) ha) hG hgo hc
      exact ⟨a, .ptr w, Equiv.Sim.OpdF5.atomVal5_of_atomVal4 h1, h3⟩
    · obtain ⟨dv, w, h1, -, h3⟩ := Equiv.Sim.OpdF5.opd_sim5_pf (H := LLVM2Lean.IR.Mem) (genv := genv)
        (gl := gl) hE (.const (sc := sc) hK)
        (by simp [Equiv.Corr.tatomD5, Equiv.Sim.InstrF6Mem.memTyD6_tyD5 _ hd, ha]) hpf ht hc
      exact ⟨dv, w, h1, h3⟩

/-- **`R_F6 … wild` gives `StoreNoBVAt`** at its position, at every `wild` and every request map `Rq`.
The proof uses `opd_valW` in place of the `opd_val6` used by
`InstrF6StoreNoBV.storeNoBVAt_of_rel`. The oracle conjunct of `R_F6` is never read, so the proof is
uniform in `Rq`; nor is `MemF6`'s address conjunct, so it is uniform in `Ad`. -/
theorem storeNoBVAt_of_relW (p : Equiv.Fragment.Prog) (ws : List Equiv.Corr.FnWit) (m : LLVM2Lean.IR.Module)
    (F : FTab) (genv : Vellvm.Syntax.RawIdMaps.rmap dvalue) (o : FVM.Orc)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) {wild : Bool}
    {Rq : VPos → List Equiv.Whole.F6.Req6} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    {μ : MemMap} {x : VPos} {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL}
    (hR : Equiv.Whole.RelF6.R_F6 (Equiv.Corr.lower p) ws m F genv o μ x cv cl wild (Rq := Rq) (Ad := Ad)) :
    Equiv.Sim.InstrF6StoreNoBV.StoreNoBVAt F x := by
  letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
  intro id0 t0 ev0 pa0 anns0 md0 c0 v0 hcode hev
  obtain ⟨-, d, w, hH, -, -, -, hAM⟩ := hR
  have hM : Equiv.Whole.RelF6.MidBlockF6 (Equiv.Corr.lower p) μ F m o genv w d
      (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (Equiv.Whole.F6.OracleFrom6 (Equiv.Whole.F6.VStep6 (Equiv.Corr.lower p) F) Rq o x)
      (fun ρ mem => Equiv.Whole.RelF6.InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem wild) (some x) wild Ad := by
    rcases hAM with hA | hM
    · exact Equiv.Whole.RelF6Lock.atBlock_mid6 _ ws m F genv o hH hA.toAt
    · exact hM.toMid
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, -, -, hcodeV, hins, hCR, hE6, -,
    hFV, -, -, hGL, -, -, -, -, -, hpos, -⟩ := hM
  have hE := hE6.toEnvRel
  obtain ⟨-, hrest, -, hst⟩ := hpos x rfl
  rw [hcode] at hrest
  subst hrest
  cases hCR with
  | cons hI _ hCR' =>
  cases hI with
  | store ht hann hvo hO hal =>
  rename_i isr' hna n e t vo pL a
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
      Equiv.Corr.instrMentionsD y (.INSTR_Store (t0, ev0) (.DTYPE_Base .DTYPE_Pointer, e) anns0) = false := by
    intro y hy
    have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h)
    (Equiv.Corr.InstRel.store (n := n) (md := md0) ht hann hvo hO hal)
  have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
  cases hIm with
  | store ht' hann' hvo' hO' hal' =>
  obtain ⟨hdt, hv5, -, -, -⟩ := Equiv.Sim.InstrF6Mem.store_facts6 hp hdm hbm him
  have hwf := Equiv.Sim.Instr.Inst.wf_ok hw
  have hcv : LLVM2Lean.IR.Opd.check m _ vo t = .ok () :=
    hwf.1 (vo, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hgv : Equiv.Sim.InstrF4Mem.GlobalOpd m ev0 := by
    cases ev0
    case EXP_Ident i =>
      cases i
      case ID_Global g =>
        exact Equiv.Sim.TermF4Edge.globalOpd_of_mem hC (by simpa [Equiv.Corr.atomD5] using hv5)
      all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
    all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
  have hk := Equiv.Sim.InstrF6Mem.store_opdPtrOk6 hp hdm hbm him
  obtain ⟨dv0, w0, hdv0, hrel0⟩ := opd_valW (s := s) o hE hvo' hv5 hdt hk ht' hcv hGL hgv
  have hev0 : EvalTo F (some t0) ev0 x.st dv0 := fun r _ k =>
    Equiv.Sim.OpdF5.VRun_atom5 r _ _ k _ _ (by rw [hst, hFV.2.1]; exact hdv0)
  obtain rfl := Equiv.Whole.RunHypF3Reach.EvalTo.det hev hev0
  exact Equiv.Sim.InstrF6Store.noBV_of_valRel hrel0

end Equiv.Whole.StoreNoBVF6W

namespace Equiv.Sim.InstrF6StoreNoBV

/-- **`R_F6` gives `StoreNoBVAt`** at its position: the stored operand of a `store` head is related
by the relation's `CodeRel`, so its value is `ValRel`-related (`StoreNoBVF6W.opd_valW`) and has no
`DVALUE_B` leaf (`InstrF6Store.noBV_of_valRel`). It is `StoreNoBVF6W.storeNoBVAt_of_relW` at
`wild := false`. -/
theorem storeNoBVAt_of_rel (p : Equiv.Fragment.Prog) (ws : List Equiv.Corr.FnWit) (m : LLVM2Lean.IR.Module)
    (F : FTab) (genv : Vellvm.Syntax.RawIdMaps.rmap dvalue) (o : FVM.Orc)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {μ : MemMap} {x : VPos} {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL}
    (hR : Equiv.Whole.RelF6.R_F6 (Equiv.Corr.lower p) ws m F genv o μ x cv cl) :
    StoreNoBVAt F x :=
  Equiv.Whole.StoreNoBVF6W.storeNoBVAt_of_relW (wild := false) p ws m F genv o hC hp hR

end Equiv.Sim.InstrF6StoreNoBV
