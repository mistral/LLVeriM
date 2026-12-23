import Equiv.Whole.RelF4frLock

/-!
# re-segmenting Vellvm's segment at a mid-block position

`reseg cv x` is Vellvm's segment from the position `x` (its code, then the terminator, from `x.st`).
It is `SegAt` `x` for every runner (`segAt_reseg`), and `MidBlockF4Fr` at `cv` gives `MidBlockF4` at
`reseg cv x` (`midBlock4_reseg`). So F4's steps (proved for every runner with the right context) apply at
`reseg cv x`, and their results come back to `cv` through `SegAtFr F cv x` (`segAtFr_of_reseg`,
`midBlock4Fr_of_reseg`). Used by `RelF4frWalk` (the walk) and `RelF4frCall` (the call step).
-/

namespace Equiv.Whole.RelF4frWalk


open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4frD InF4frL)
open Equiv.Ops (MemF3)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RunHypF3fr (SegAtFr segAt_fr)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (R_F4 InvF4 MidBlockF4 MidBlockF4Os AtTermF4 isUCall nUCalls)
open Equiv.Whole.RelF4frLock (MidBlockF4Fr AtTermF4Fr)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## Re-segmenting at a mid-block position -/

/-- Vellvm's segment from the position `x`: `x`'s code, then its terminator, from `x.st`. -/
def reseg (cv : SegV) (x : VPos) : SegV :=
  { cv with seg := ITree.bind (denote_code x.top.code x.top.va) (fun _ => denote_terminator x.top.term),
            st := x.st }

theorem segAt_reseg {F : Equiv.Whole.RunHypF3.FTab} {cv : SegV} {x : VPos} (hS : SegAtFr F cv x) :
    SegAt F (reseg cv x) x :=
  ⟨hS.1, hS.2.1, fun _ _ _ => .refl _⟩

theorem segAtFr_of_reseg {F : Equiv.Whole.RunHypF3.FTab} {cv : SegV} {x y : VPos} (hS : SegAtFr F cv x)
    (h : SegAt F (reseg cv x) y) : SegAtFr F cv y :=
  ⟨h.1, h.2.1, fun r hr k => (hS.2.2 r hr k).trans (h.2.2 r hr.1 k)⟩

theorem midBlock4_reseg {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id}
    {cv : SegV} {cl : SegL} {inv : Env → Mem → Prop} {x : VPos} (hS : SegAtFr F cv x)
    (hM : MidBlockF4Fr q μ F m o genv w d dead cv cl inv (some x)) :
    MidBlockF4Os q μ F m o genv w d dead (reseg cv x) cl inv (some x) := by
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, -, a1, a2, a3,
    a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, hos⟩ := hM
  obtain ⟨-, hc, ht, hst⟩ := a10 x rfl
  refine ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, h1, h2, h3, h4, h5, h6, h7, h8,
    fun r _ k => ?_, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩, hos⟩
  simp only [reseg]
  rw [hc, ht, hst, ← hS.2.1]
  exact .refl _

theorem midBlock4Fr_of_reseg {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id}
    {cv : SegV} {cl : SegL} {inv : Env → Mem → Prop} {x : VPos} {x? : Option VPos} (hS : SegAtFr F cv x)
    (hM : MidBlockF4Os q μ F m o genv w d dead (reseg cv x) cl inv x?) :
    MidBlockF4Fr q μ F m o genv w d dead cv cl inv x? := by
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, h1, h2, h3, h4, h5, h6, h7, h8, hV, a1, a2, a3,
    a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩, hos⟩ := hM
  exact ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8,
    fun r hr k => (hS.2.2 r hr k).trans (hV r hr.1 k), a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
    a13, a14, hos⟩

end Equiv.Whole.RelF4frWalk
