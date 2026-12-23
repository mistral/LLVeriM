import Equiv.Whole.PrefixLockGenJumpLeg
import Equiv.Whole.PrefixLockLegEntry

/-!
# Leg E at `LkJ J`

`PrefixLockLegEntry.leg_entry` over an abstract position invariant `J`: `leg_entry_gen` proves
`PrefixLockGen.leg_entry_gen_stmt Kp J` from an `ExactThread` for `J`. The lock at the entry is
`PrefixLockLegEntry.leg_entry_core`'s `Lk` (which needs no `Kept`). Its `Exact3` at the entry
position `x0` becomes `J` by `ExactThread.entry`: `x0` is `Reach4` (the entry itself, with the
statement's pins) and has no callers. `invX_to_J` moves `R_F4X` to `R_F4XJ J` through
`AtBlockF4`/`MidBlockF4`'s invariant argument (`atBlockF4_inv_imp`, `midBlockF4_inv_imp`); the
resume stack is empty.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockGenLegEntry

open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.TopLevel Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 (FTab VPos VMainEntry)
open Equiv.Whole.GlueF4 (Reach4 VSteps4)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF4 (AtBlockF4 MidBlockF4)
open Equiv.Whole.UBFreePrefixLockProofF4 (InvX R_F4X)
open Equiv.Whole.PrefixLockL4 (Lk)
open Equiv.Whole.PrefixLockExactThread (ExactThread)
open Equiv.Whole.PrefixLockGen (PosInv InvXJ R_F4XJ LkJ leg_entry_gen_stmt)
open LLVM2Lean.IR (Module Env Mem)
open FVM (Orc)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `AtBlockF4` is monotone in its invariant argument. -/
theorem atBlockF4_inv_imp {q : mcfg dtyp} {μ : MemMap} {m : Module} {o : Orc} {genv : rmap dvalue}
    {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
    {inv inv' : Env → Mem → Prop} {x? : Option VPos} (hi : ∀ ρ mem, inv ρ mem → inv' ρ mem)
    (h : AtBlockF4 q μ m o genv w d dead cv cl inv x?) : AtBlockF4 q μ m o genv w d dead cv cl inv' x? := by
  obtain ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hinv,
    h15, h16, h17, h18, h19, h20, h21⟩ := h
  exact ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hi _ _ hinv,
    h15, h16, h17, h18, h19, h20, h21⟩

/-- `MidBlockF4` is monotone in its invariant argument. -/
theorem midBlockF4_inv_imp {q : mcfg dtyp} {μ : MemMap} {F : FTab} {m : Module} {o : Orc}
    {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
    {inv inv' : Env → Mem → Prop} {x? : Option VPos} (hi : ∀ ρ mem, inv ρ mem → inv' ρ mem)
    (h : MidBlockF4 q μ F m o genv w d dead cv cl inv x?) :
    MidBlockF4 q μ F m o genv w d dead cv cl inv' x? := by
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, hinv, h17, h18, h19, h20, h21, h22, h23⟩ := h
  exact ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, hi _ _ hinv, h17, h18, h19, h20, h21, h22, h23⟩

/-- `AtBlockF4Os` is monotone in its invariant argument (the OS pin is kept). -/
theorem atBlockF4Os_inv_imp {q : mcfg dtyp} {μ : MemMap} {m : Module} {o : Orc} {genv : rmap dvalue}
    {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
    {inv inv' : Env → Mem → Prop} {x? : Option VPos} (hi : ∀ ρ mem, inv ρ mem → inv' ρ mem)
    (h : Equiv.Whole.RelF4.AtBlockF4Os q μ m o genv w d dead cv cl inv x?) :
    Equiv.Whole.RelF4.AtBlockF4Os q μ m o genv w d dead cv cl inv' x? := by
  obtain ⟨lb, b, ρ, s, ⟨vb, sc0, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hinv,
    h15, h16, h17, h18, h19, h20, h21⟩, hos⟩ := h
  exact ⟨lb, b, ρ, s, ⟨vb, sc0, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hi _ _ hinv,
    h15, h16, h17, h18, h19, h20, h21⟩, hos⟩

/-- `MidBlockF4Os` is monotone in its invariant argument (the OS pin is kept). -/
theorem midBlockF4Os_inv_imp {q : mcfg dtyp} {μ : MemMap} {F : FTab} {m : Module} {o : Orc}
    {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
    {inv inv' : Env → Mem → Prop} {x? : Option VPos} (hi : ∀ ρ mem, inv ρ mem → inv' ρ mem)
    (h : Equiv.Whole.RelF4.MidBlockF4Os q μ F m o genv w d dead cv cl inv x?) :
    Equiv.Whole.RelF4.MidBlockF4Os q μ F m o genv w d dead cv cl inv' x? := by
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, hinv, h17, h18, h19, h20, h21, h22, h23⟩, hos⟩ := h
  exact ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, hi _ _ hinv, h17, h18, h19, h20, h21, h22, h23⟩, hos⟩

/-- `R_F4X` gives `R_F4XJ J` at a position where `Exact3` gives `J`. -/
theorem invX_to_J {J : PosInv} {q : mcfg dtyp} {ws : List FnWit} {m : Module} {F : FTab}
    {genv : rmap dvalue} {o : Orc} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (hJ : ∀ mem, Equiv.Whole.UBFreeF4Converse4.Exact3 q μ x mem → J q μ x mem)
    (h : R_F4X q ws m F genv o μ x cv cl) : R_F4XJ J q ws m F genv o μ x cv cl := by
  obtain ⟨hS, d, w, hH, hG, hGL, hLib, hA⟩ := h
  have hi : ∀ ρ mem, InvX q genv μ d x cl ρ mem → InvXJ J q genv μ d x cl ρ mem :=
    fun _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, hJ _ ⟨h2, h3, h4⟩, h5⟩
  exact ⟨hS, d, w, hH, hG, hGL, hLib, hA.imp (atBlockF4Os_inv_imp hi) (midBlockF4Os_inv_imp hi)⟩

/-- **Leg E at `LkJ J`** (`leg_entry_gen_stmt`), from an `ExactThread` for `J` (its `entry`). -/
theorem leg_entry_gen {Kp : Equiv.Fragment.Prog → Prop} {J : PosInv}
    {Ctx : mcfg dtyp → FTab → VPos → Prop}
    (hT : ∀ p F, ExactThread p F (Ctx (Equiv.Corr.lower p) F) (J (Equiv.Corr.lower p))) :
    leg_entry_gen_stmt Kp J := by
  intro p m file hS _hKp
  obtain ⟨f, args, hst, h⟩ := Equiv.Whole.PrefixLockLegEntry.leg_entry_core p m file hS
  refine ⟨f, args, hst, fun ws o hctx F fv a s0 x0 hTau he hpin hgp hap hP => .inr ?_⟩
  have hx0 : Reach4 p F x0 := ⟨fv, a, s0, x0, hTau, he, .refl _, hpin, hgp, hap, hP⟩
  have hc0 : x0.callers = [] := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := he
    rfl
  obtain ⟨μ, cv, cl, evs, K, hR, hK0, hrun, -, hGB⟩ := h ws o hctx.2.2.1 F fv a s0 x0 he hP
  refine ⟨μ, cv, cl, evs, K, invX_to_J (fun mem hE => (hT p F).entry hx0 hc0 hGB hE) hR, hK0, hrun, ?_⟩
  rw [hc0]; trivial

end Equiv.Whole.PrefixLockGenLegEntry
