import LLVM2Lean.IR.Own.LoadCheck
import LLVM2Lean.IR.Spec.Call

/-!
# The return of a call entered with roots, keeping the caller's state

A body that only reads keeps the state inside its call (`InCallKept`: inside the call, the new frame
owning no block, the caller's blocks and bytes) to its `ret`, whose frame pop gives the caller its
stack, blocks and bytes back (`St.KeptR`, `InCallKept.exit`). `ltripleL_popFrame_kept` is the frame
pop as a local triple that carries that relation: the owned frame passes it (`lspec_popFrame`), and
the relation to the caller's state `s₀` is a pure fact of the state after it.

The facts a reader's body carries on the global part move with the blocks: `RangeOK.congr`.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable {w : Who}

/-- The access guard reads the blocks of the global part only. -/
theorem AccessOK.congr {g g' : Glob} {q : Ptr} {n a : Nat} {acc : Mem.Access}
    (h : AccessOK g q n a acc) (hb : g'.blocks = g.blocks) : AccessOK g' q n a acc := by
  unfold AccessOK at *; rw [hb]; exact h

/-- A readable range stays readable in a memory with the same blocks. -/
theorem RangeOK.congr {m m' : Mem} {q : Ptr} {n : Nat} (h : RangeOK (globOf m) q n)
    (hb : m'.blocks = m.blocks) : RangeOK (globOf m') q n :=
  ⟨AccessOK.congr h.1 (by simp only [globOf, hb]), h.2⟩

/-- The frame pop of a call whose body kept the state inside it gives the caller its state back
(`InCallKept.exit`). -/
theorem triple_popFrame_kept {f : FnId} (s₀ : St) (D : DivPost Event) :
    Triple (IR.popFrame : M Unit) (fun _ s _ => InCallKept f s₀ s)
      (fun _ _ s _ => St.KeptR s₀ s) (fun _ _ _ => True, D) := by
  refine ⟨fun o s h hs => ?_⟩
  obtain ⟨m', hm⟩ := popFrame_ok_of_empty hs.frame
  apply (Spec.popFrame (fun _ _ s _ => St.KeptR s₀ s) (fun _ _ _ => True, D)).le_wp
  show wp (liftExcept s.mem.popFrame >>= setMem) _ _ o s h
  rw [hm, M.wp_of_run (s' := s.setMem m') (a := ()) rfl]
  exact hs.exit hm

/-- **The `ret`'s frame pop of a call entered with roots, as a local triple** (`llvm_lvcgen`'s
form): from a state where a fact `Φ` gives the state inside the call from `s₀`
(`InCallKept`), the owned frame `F` passes the pop and the caller's state comes back
(`St.KeptR s₀`); never fails. -/
theorem ltripleL_popFrame_kept {f : FnId} (s₀ : St) (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → InCallKept f s₀ s) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (IR.popFrame : M Unit) (fun _ s _ r => Φ s ∧ F r)
      (fun _ _ s _ r => St.KeptR s₀ s ∧ F r) QE D :=
  ((lspec_popFrame F QE D).andTriple (D' := D) (triple_popFrame_kept (f := f) s₀ D)).conseq
    (fun _ s _ _ ⟨hΦ', hF⟩ => ⟨⟨(hΦ s hΦ').frame, hF⟩, hΦ s hΦ'⟩)
    (fun _ _ _ _ _ ⟨hF, hk⟩ => ⟨hk, hF⟩) (fun _ _ _ _ h => h)

end

end LLVM2Lean.IR.Own
