import Equiv.Whole.GlueF4
import Equiv.Whole.RunHypF3NoMem

/-!
# Every F3 program satisfies `NoIntrReach`

`noIntrReach_of_inF3D`: on a program whose lowering is in F3 (`InF3D`), no position of Vellvm's
F3 run (`RunHypF3.Reach`) has an intrinsic call at its head (`GlueF4.NoIntrHead`). That
discharges the `NoIntrReach` premise of `GlueF4.VSteps4.of_vsteps`.

The reason is syntactic. F3's only calls are `callOkD3`'s, whose callee is `@f` with `f` a defined
name (`defs.contains f`, `FragmentF3.lean`). `f3frD?` asks every defined name to be
`!is_intrinsic`. `libIntr?` reads the callee through `intrinsic_exp`, which uses the same
`lookup_intrinsic` as `is_intrinsic`, so `libIntr? i = none` for every instruction of every block
of every definition (`libIntr_none_of_inF3D`). The rest is the frame invariant of
`RunHypF3NoMem` (`FrmQ`/`Inv`): every frame of a reachable position, the top one and the callers',
takes its code and its block map from the definitions of the module.
-/

set_option autoImplicit false

namespace Equiv.Whole.NoIntrReachF3

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 Equiv.Corr
open Equiv.Whole.GlueF4 (libIntr? NoIntrHead NoIntrReach NoIntrReach.of_noIntr)

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- An F3 instruction calls no intrinsic: `callOkD3`'s callee is a defined name, and no defined
name is an intrinsic. -/
theorem libIntr_none_of_instrOk {fr : Bool} {defs : List function_id} {ha : Bool}
    (hni : ∀ n ∈ defs, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n = false)
    {i : VInstrT} (h : instrOkD3 fr defs ha i.1 = true) : libIntr? i = none := by
  obtain ⟨⟨id, ins⟩, md⟩ := i
  unfold libIntr?
  cases ins with
  | INSTR_Call tf args anns obs =>
    obtain ⟨t, f⟩ := tf
    simp only
    have hc : callOkD3 defs ha id (INSTR_Call (t, f) args anns obs) = true := by
      simpa only [instrOkD3] using h
    unfold callOkD3 at hc
    split at hc
    · rename_i _ g _ _ _ heq
      cases heq
      simp only [Bool.and_eq_true] at hc
      have hg := hni g (List.contains_iff_mem.1 hc.1.1.1.1)
      cases g with
      | Name s =>
        simp only [Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic] at hg
        simp only [Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp]
        split at hg <;> simp_all
      | _ => simp [Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp]
    · cases hc
  | _ => rfl

/-- **No instruction of an F3 module calls an intrinsic.** -/
theorem libIntr_none_of_inF3D {q : VProg} (hq : InF3D q) {df : definition dtyp (cfg dtyp)}
    (hdf : df ∈ q.m_definitions) {b : block dtyp} (hb : b ∈ blks (df_instrs df))
    {i : VInstrT} (hi : i ∈ b.blk_code) : libIntr? i = none := by
  unfold InF3D f3frD? at hq
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hq
  have hd := hq.1.2 df hdf
  simp only [defOkD3, Bool.and_eq_true, List.all_eq_true] at hd
  have hbk := hd.2 b hb
  simp only [blockOkD3, Bool.and_eq_true, List.all_eq_true] at hbk
  exact libIntr_none_of_instrOk hq.2.1 (hbk.1.2 i hi).1

/-- A frame whose code, and the code of every block of its block map, has no intrinsic call. -/
def FrmQ (fr : VFrm) : Prop :=
  (∀ i ∈ fr.code, libIntr? i = none) ∧
    ∀ tgt b, RM.find tgt fr.bmap = some b → ∀ i ∈ b.blk_code, libIntr? i = none

/-- The invariant: the top frame and every caller's frame are `FrmQ`. -/
def Inv (x : VPos) : Prop := FrmQ x.top ∧ ∀ c ∈ x.callers, FrmQ c.frm

/-- The entry frame of a definition of an F3 module is `FrmQ`. -/
theorem frmQ_entry {q : VProg} (hq : InF3D q) {df : definition dtyp (cfg dtyp)}
    (hdf : df ∈ q.m_definitions) {b0 : block dtyp}
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) : FrmQ (entryFrm df b0 va) :=
  ⟨fun _ hi => libIntr_none_of_inF3D hq hdf (RunHypF3NoMem.mem_of_find_ocfg_map hb0) hi,
   fun _ _ h _ hi => libIntr_none_of_inF3D hq hdf (RunHypF3NoMem.mem_of_find_ocfg_map h) hi⟩

theorem inv_step {q : VProg} {F : FTab} (hq : InF3D q) {x y : VPos}
    (hx : Inv x) (h : VStep q F x y) : Inv y := by
  obtain ⟨⟨hc0, hm0⟩, hcs⟩ := hx
  cases h with
  | instr fr i c cs s s' log log' hc _ _ _ =>
    simp only at hc0 hm0 hcs ⊢
    rw [hc] at hc0
    exact ⟨⟨fun j hj => hc0 j (List.mem_cons_of_mem _ hj), hm0⟩, hcs⟩
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc _ _ _ hdf _ hb0 =>
    simp only at hc0 hm0 hcs ⊢
    rw [hc] at hc0
    refine ⟨frmQ_entry hq hdf hb0 _, ?_⟩
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact ⟨fun j hj => hc0 j (List.mem_cons_of_mem _ hj), hm0⟩
    · exact hcs c' hc'
  | jump fr cs s s' s'' log tgt b _ _ hf _ =>
    simp only at hc0 hm0 hcs ⊢
    exact ⟨⟨hm0 tgt b hf, hm0⟩, hcs⟩
  | ret fr c cs s s2 s3 log v fm _ _ _ _ =>
    simp only at hcs ⊢
    exact ⟨hcs c List.mem_cons_self, fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')⟩

theorem inv_steps {q : VProg} {F : FTab} (hq : InF3D q) {x y : VPos}
    (hx : Inv x) (h : VSteps q F x y) : Inv y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (inv_step hq hx h1)

/-- **Every F3 program satisfies `NoIntrReach`**: no position of its F3
run has an intrinsic call at its head. -/
theorem noIntrReach_of_inF3D {p : Equiv.Fragment.Prog} (hq : InF3D (Equiv.Corr.lower p))
    (F : FTab) : NoIntrReach p F := by
  have hd : (Equiv.Corr.lower p).m_declarations = [] := by
    have h := hq
    unfold InF3D f3frD? at h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact h.1.1.1.1.2
  refine NoIntrReach.of_noIntr hd ?_
  intro x h
  obtain ⟨fv, a, s0, x0, -, ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, hb, -, -, -, rfl⟩, hs, -, -⟩ := h
  have hi := inv_steps hq ⟨frmQ_entry hq hdf hb _, by simp⟩ hs.vsteps
  intro i c hc
  exact hi.1.1 i (by rw [hc]; exact List.mem_cons_self)

end Equiv.Whole.NoIntrReachF3
