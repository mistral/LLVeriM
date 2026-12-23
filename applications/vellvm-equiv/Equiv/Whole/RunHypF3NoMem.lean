import Equiv.Whole.RunHypF3Reach
import Equiv.Whole.CallGlue

/-!
# `RunHypF3` on programs without memory instructions

`runHypF3_noMem`: if no block of any definition of `lower p` has a `load`, `store`, `alloca` or
`getelementptr` (`memFreeD`, a `Bool` the kernel decides), then `GlueF3.RunHypF3 p` holds in
full. Calls, jumps and returns are allowed: every position of Vellvm's run machine reachable from
`@main`'s entry has, in its top frame and in every caller's frame, code and a block map drawn from
the definitions of `lower p` (`FrmQ`), so its head instruction is never one of the four, and none
of the four `Bad` clauses can hold there (`not_bad_of_noMem`).

This generalises `RunHypF3Reach.runHypF3_quiet` (one definition, one block, no call) to the
memory-free part of the corpus (`ExamplesRunF3Corpus`).
-/

set_option autoImplicit false

namespace Equiv.Whole.RunHypF3NoMem

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `i` is not a memory instruction: no `load`, `store`, `alloca` or `getelementptr`
(calls are allowed). -/
def noMemI (i : VInstrT) : Bool :=
  match i.1.2 with
  | INSTR_Load _ _ _ | INSTR_Store _ _ _ | INSTR_Alloca _ _ => false
  | INSTR_Op (OP_GetElementPtr _ _ _ _) => false
  | _ => true

/-- **The decider**: no block of any definition of `q` has a memory instruction. -/
def memFreeD (q : mcfg dtyp) : Bool :=
  q.m_definitions.all fun df => (blks (df_instrs df)).all fun b => b.blk_code.all noMemI

/-- A frame whose code, and the code of every block of whose block map, is memory-free. -/
def FrmQ (fr : VFrm) : Prop :=
  (∀ i ∈ fr.code, noMemI i = true) ∧
    ∀ tgt b, RM.find tgt fr.bmap = some b → ∀ i ∈ b.blk_code, noMemI i = true

/-- The invariant: the top frame and every caller's frame are `FrmQ`. -/
def Inv (x : VPos) : Prop := FrmQ x.top ∧ ∀ c ∈ x.callers, FrmQ c.frm

theorem mem_of_find_ocfg_map {bs : List (block dtyp)} {tgt : block_id} {b : block dtyp}
    (h : RM.find tgt (ocfg_map bs) = some b) : b ∈ bs := by
  rw [Equiv.Whole.CallGlue.findBlock_ocfg_map] at h
  exact List.mem_of_find?_eq_some h

/-- The entry frame of a definition of a memory-free module is `FrmQ`. -/
theorem frmQ_entry {q : mcfg dtyp} (hq : memFreeD q = true) {df : definition dtyp (cfg dtyp)}
    (hdf : df ∈ q.m_definitions) {b0 : block dtyp}
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (fr : VFrm) (hfr : fr = entryFrm df b0 fr.va) : FrmQ fr := by
  rw [hfr]
  have hdf' := List.all_eq_true.1 hq df hdf
  have hb : ∀ b ∈ blks (df_instrs df), ∀ i ∈ b.blk_code, noMemI i = true :=
    fun b hb i hi => List.all_eq_true.1 (List.all_eq_true.1 hdf' b hb) i hi
  exact ⟨hb b0 (mem_of_find_ocfg_map hb0), fun tgt b h => hb b (mem_of_find_ocfg_map h)⟩

theorem inv_step {q : mcfg dtyp} {F : FTab} (hq : memFreeD q = true) {x y : VPos}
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
    refine ⟨frmQ_entry hq hdf hb0 _ rfl, ?_⟩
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

theorem inv_steps {q : mcfg dtyp} {F : FTab} (hq : memFreeD q = true) {x y : VPos}
    (hx : Inv x) (h : VSteps q F x y) : Inv y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (inv_step hq hx h1)

/-- Every reachable position of a memory-free program satisfies `Inv`. -/
theorem reach_inv {p : Equiv.Fragment.Prog} (hq : memFreeD (Equiv.Corr.lower p) = true)
    {F : FTab} {x : VPos} (h : Reach p F x) : Inv x := by
  obtain ⟨fv, a, s0, x0, -, ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, hb, -, -, -, rfl⟩, hs, -, -⟩ := h
  exact inv_steps hq ⟨frmQ_entry hq hdf hb _ rfl, by simp⟩ hs.vsteps

/-- A position whose head instruction is not a memory instruction (or that has none) is not
`Bad`. -/
theorem not_bad_of_noMem {F : FTab} {x : VPos}
    (hq : ∀ i c, x.top.code = i :: c → noMemI i = true) : ¬ Bad F x := by
  have hacc : headAccess x = none := by
    unfold headAccess
    split
    · rename_i h; have := hq _ _ h; simp [noMemI] at this
    · rename_i h; have := hq _ _ h; simp [noMemI] at this
    · rfl
  rintro ((⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩) |
    hI | ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩)
  · simp [hacc] at h
  · simp [hacc] at h
  · obtain ⟨_, _, _, _, _, _, _, _, h⟩ := badInbounds_head hI
    have := hq _ _ h; simp [noMemI] at this
  · simp [hacc] at h
  · have := hq _ _ h; simp [noMemI] at this

/-- **`RunHypF3` on a memory-free program**: all four clauses hold when no definition of
`lower p` has a `load`, `store`, `alloca` or `getelementptr`. -/
theorem runHypF3_noMem {p : Equiv.Fragment.Prog} (hq : memFreeD (Equiv.Corr.lower p) = true) :
    GlueF3.RunHypF3 p := by
  have key : ∀ F x, Reach p F x → ¬ Bad F x := by
    intro F x hx
    have hi := reach_inv hq hx
    exact not_bad_of_noMem fun i c h => hi.1.1 i (by rw [h]; exact List.mem_cons_self)
  exact ⟨fun F x hx hb => key F x hx (.inl hb), fun F x hx hb => key F x hx (.inr (.inl hb)),
    fun F x hx hb => key F x hx (.inr (.inr (.inl hb))), fun F x hx hb => key F x hx (.inr (.inr (.inr hb)))⟩

/-- `runHypF3_noMem` through a computed lowering `lower p = q`. -/
theorem runHypF3_noMem' {p : Equiv.Fragment.Prog} {q : mcfg dtyp} (hl : Equiv.Corr.lower p = q)
    (hq : memFreeD q = true) : GlueF3.RunHypF3 p := runHypF3_noMem (hl ▸ hq)

end Equiv.Whole.RunHypF3NoMem
