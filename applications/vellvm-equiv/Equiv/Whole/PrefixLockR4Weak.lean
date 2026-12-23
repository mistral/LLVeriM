import Equiv.Whole.PrefixLockInvXFrame

/-!
# `R_F4X` weakens to `R_F4`

`UBFreePrefixLockProofF4.R_F4X` is `RelF4.R_F4` with the block invariant widened from `InvF4` to
`InvX = InvF4 ∧ LogExact ∧ ConstExact ∧ HeapAlivePos ∧ IntrUnbound`. Every other conjunct is the
same text, so projecting the invariant's first component gives `R_F4`.

This lets a segment reached through the X-lifts (for instance the callee entry of
`PrefixLockCallStepX.call_step4_defX_alt4_st`) be handed to the `R_F4`-based machinery
(`RelF4Lock.blockLockF4_of_sim`), whose `logK` is `HeapRetLog4`.

* `AtBlockF4.mono_inv`: `AtBlockF4` is monotone in its invariant (`MidBlockF4.mono_inv` is in
  `UBFreeF4Converse4`).
* `r_F4_of_r_F4X`: the weakening.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockR4Weak

open Equiv.Bridge (MemMap)
open Equiv.Corr (FnWit VDef)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF4 (AtBlockF4 MidBlockF4 R_F4)
open Equiv.Whole.UBFreePrefixLockProofF4 (R_F4X InvX)
open LLVM2Lean.IR (Module Mem)

/-- `AtBlockF4` is monotone in its invariant (the invariant is one conjunct, read at the block's
`ρ` and memory). -/
theorem _root_.Equiv.Whole.RelF4.AtBlockF4.mono_inv {q : mcfg dtyp} {μ : MemMap} {m : Module}
    {o : FVM.Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV}
    {cl : SegL} {I J : LLVM2Lean.IR.Env → Mem → Prop} {x? : Option VPos}
    (h : AtBlockF4 q μ m o genv w d dead cv cl I x?) (hIJ : ∀ ρ mem, I ρ mem → J ρ mem) :
    AtBlockF4 q μ m o genv w d dead cv cl J x? := by
  obtain ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hinv,
    h15, h16, h17, h18, h19, h20, h21⟩ := h
  exact ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    hIJ _ _ hinv, h15, h16, h17, h18, h19, h20, h21⟩

/-- **`R_F4X` weakens to `R_F4`**: project `InvX` onto its `InvF4`. -/
theorem r_F4_of_r_F4X {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : FVM.Orc}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : R_F4X q ws m F genv o μ x cv cl) : R_F4 q ws m F genv o μ x cv cl := by
  obtain ⟨hS, d, w, hH, hG, hGL, hLib, hAM⟩ := h
  refine ⟨hS, d, w, hH, hG, hGL, hLib, ?_⟩
  rcases hAM with ⟨lb, b, ρ, s, ⟨vb, sc0, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      hinv, h15, h16, h17, h18, h19, h20, h21⟩, hos⟩ |
    ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12, h13, h14, h15, hinv, h16, h17, h18, h19, h20, h21, h22⟩, hos⟩
  · exact .inl ⟨lb, b, ρ, s, ⟨vb, sc0, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      hinv.1, h15, h16, h17, h18, h19, h20, h21⟩, hos⟩
  · exact .inr ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, h11, h12, h13, h14, h15, hinv.1, h16, h17, h18, h19, h20, h21, h22⟩, hos⟩

end Equiv.Whole.PrefixLockR4Weak
