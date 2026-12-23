import LLVM2Lean.Tests.IR.Own.Body.OneBlock
import LLVM2Lean.IR.Own.BodyCalls
import LLVM2Lean.IR.Own.Rec
import LLVM2Lean.Frontend.LLDef

/-!
# Calls in body mode: a caller using its callee's contract twice

`quad x = double (double x)`. The callee
`double` is proved alone: its block in body mode, its call contract over owned memory
(`double_call`, a `CallSpec`, total). The caller `quad`'s block is walked in body mode with
`double_call` at both call sites (`body_call_keepE`, `LTriple.bodySpecCallAtLit`): the second call's
argument is the first call's answer, and the caller's facts come back after each call by the
contract's `St.Kept`. The callee owns nothing; the caller's body carries one empty atom (`emp`)
for the callee's resource. `quad`'s contract is read back as whole-state statements, total and
partial, with `Mem.Wf` at the call. Each contract applies at a concrete state (`Applies`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace LLVM2Lean.Tests.IR.Own.Body.Calls

open OneBlock

ll_def quadMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @double(i32 noundef %y) {
  %r = add i32 %y, %y
  ret i32 %r
}
define i32 @quad(i32 noundef %x) {
  %a = call i32 @double(i32 noundef %x)
  %b = call i32 @double(i32 noundef %a)
  ret i32 %b
}"

/-- The caller's facts inside its call from `s₀`: an innermost frame owning no block, the active
functions the module's (what the callee's contract asks). -/
abbrev QFr (s₀ s : St) : Prop := Fr s₀ s ∧ activeOK quadMod s

/-- The result of `quad x`. -/
abbrev quadV (x : BitVec 32) : Val := .int 32 (.val (x + x + (x + x)))

section
variable [Who]

/-- The cut map of `quad`: its entry only, the body's state over the callee's empty atom. -/
abbrev cutQ (x : BitVec 32) (s₀ : St) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.int 32 (.val x)]) ∧ Body stL R [MProp.emp] (QFr s₀) s

/-- **`quad`'s block in body mode** at the frame `R`: from the body's state over the empty atom,
inside the call from `s₀`, it returns `4x` and gives the caller its state back. -/
abbrev QB (x : BitVec 32) (s₀ : St) (R : LProp) : Prop :=
  ⦃fun _ s _ => Body stL R [MProp.emp] (QFr s₀) s⦄
    fnBody {} quadMod (Module.call {} quadMod) 1 quadMod.f1 (0, #[.int 32 (.val x)])
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret (quadV x) ∧ St.Kept s₀ s) ∧ MProp.emp r) (stL.get s);
    (fun j' => ⌜μ j' < μ (0, #[.int 32 (.val x)])⌝ ⊓ cutQ x s₀ R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}

/-! ## The callee -/

/-- `double`'s block. -/
theorem double_blk (y : BitVec 32) (s₀ : St) (call : CallTarget → M Ret) (R : LProp) :
    BB1 quadMod 0 quadMod.f0 s₀ #[.int 32 (.val y)] (.int 32 (.val (y + y))) call R := by
  llvm_bwalk [LTriple.bodySpec0 (body_popFrame_keptU s₀ (Fr s₀) (fun _ h => h) DivPost.total)
    R []]
  rename_i hb
  exact hb.toPost rfl

/-- **`double` over owned memory, total correctness**: from a caller state whose active functions
are the module's, the call returns `y + y` and gives the caller its state back; it owns nothing,
so any owned memory passes it. -/
theorem double_call (y : BitVec 32) (tys : List Ty) :
    CallSpec (Module.call {} quadMod ⟨.fn 0, [.int 32 (.val y)], tys, {}⟩)
      (fun s => activeOK quadMod s) (fun v => v = .ret (.int 32 (.val (y + y))))
      St.Kept MProp.emp (fun _ => MProp.emp) DivPost.total := fun s₀ =>
  ltripleL_call_of_body (cfg := {}) (f := 0) (fn := quadMod.f0) rfl rfl
    (A := fun s => s = s₀ ∧ activeOK quadMod s)
    (fun _ hs => ⟨NorecOK.of_module rfl hs.2, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
    fun s₁ ⟨hs₁, _⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ rfl]
      exact (body1 fun R => double_blk y s₁ _ R).pre fun _ _ _ _ ⟨hs, he⟩ =>
        ⟨hs ▸ fr_enter 0 {} s₁, he⟩

/-! ## The caller -/

/-- `QFr s₀` is kept by a call that keeps the state. -/
theorem QFr.kept {s₀ s s' : St} (h : QFr s₀ s) (hk : St.Kept s s') : QFr s₀ s' :=
  ⟨⟨h.1.1.kept hk, by obtain ⟨fr, frs, hf, hb⟩ := h.1.2; exact ⟨fr, frs, hk.frames ▸ hf, hb⟩⟩,
    fun g hg => h.2 g (hk.active ▸ hg)⟩

theorem quad_blk (x : BitVec 32) (s₀ : St) (R : LProp) : QB x s₀ R := by
  -- The callee makes no claim about its result that its caller judges (`CalleeLate`).
  have hl0 : ∀ vs, CalleeLate.of quadMod vs false (.fn 0) = {} := fun _ => rfl
  llvm_bwalk [LTriple.bodySpecCallAtLit (body_call_keepE (Φ := QFr s₀) (fun _ h => h.2)
      (fun _ _ h hk => h.kept hk) (fun s₀' => double_call (w := w) x _ s₀'))
      R [MProp.emp] [MProp.emp] [] [] rfl rfl _ (fun _ _ _ _ => False) (fun _ _ _ _ h => h),
    LTriple.bodySpecCallAtLit (body_call_keepE (Φ := QFr s₀) (fun _ h => h.2)
      (fun _ _ h hk => h.kept hk) (fun s₀' => double_call (w := w) (x + x) _ s₀'))
      R [MProp.emp] [MProp.emp] [] [] rfl rfl _ (fun _ _ _ _ => False) (fun _ _ _ _ h => h),
    LTriple.bodySpec0 (body_popFrame_keptU s₀ (QFr s₀) (fun _ h => h.1) DivPost.total) R
      [MProp.emp]]
    using hl0
  rename_i hb
  exact hb.toPost1 rfl

/-- **`quad`'s body inside the call from `s₀`**, in body mode: `4x`, the caller's state back. -/
theorem quad_body (x : BitVec 32) (s₀ : St) :
    LTriple stL (runBM (fnBody {} quadMod (Module.call {} quadMod) 1 quadMod.f1)
        (0, #[.int 32 (.val x)]))
      (fun _ s _ r => QFr s₀ s ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (quadV x) ∧ St.Kept s₀ s) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (cutQ x s₀) μ _ (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩)
    fun R ⟨l, ρ'⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (quad_blk x s₀ R).le_wp o s hi hb

/-- Entering `quad` keeps the active functions the module's. -/
theorem activeOK_enter {s : St} (ha : activeOK quadMod s) :
    activeOK quadMod (enterSt {} 1 {} s) := fun g hg => by
  simp only [enterSt_active, List.mem_cons] at hg
  rcases hg with rfl | hg
  · decide
  · exact ha g hg

/-- **`quad` over owned memory, total correctness**, proved without unfolding the callee: from a
caller state whose active functions are the module's, `quad x = 4x`, the caller's state back. -/
theorem quad_call (x : BitVec 32) (tys : List Ty) :
    CallSpec (Module.call {} quadMod ⟨.fn 1, [.int 32 (.val x)], tys, {}⟩)
      (fun s => activeOK quadMod s) (fun v => v = .ret (quadV x)) St.Kept MProp.emp
      (fun _ => MProp.emp) DivPost.total := fun s₀ =>
  ltripleL_call_of_body (cfg := {}) (f := 1) (fn := quadMod.f1) rfl rfl
    (A := fun s => s = s₀ ∧ activeOK quadMod s)
    (fun _ hs => ⟨NorecOK.of_module rfl hs.2, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
    fun s₁ ⟨hs₁, ha⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ rfl]
      exact (quad_body x s₁).pre fun _ _ _ _ ⟨hs, he⟩ =>
        ⟨hs ▸ ⟨fr_enter 1 {} s₁, activeOK_enter ha⟩, he⟩

/-! ## The whole-state statements, read back -/

/-- The state facts of the whole-state statements: a caller's frame, the module's functions
active. -/
def Ok (s : St) : Prop := s.mem.frames ≠ [] ∧ activeOK quadMod s

/-- **`double`'s contract** (whole-state, with `Mem.Wf`): `y + y`, the state facts
kept, total. -/
theorem double_total (y : BitVec 32) (tys : List Ty) :
    ⦃fun _ s _ => Ok s ∧ s.mem.Wf⦄ Module.call {} quadMod ⟨.fn 0, [.int 32 (.val y)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (y + y))) ∧ Ok s; ET⦄ :=
  triple_of_ltripleL_at (Φ := fun _ s _ => Ok s ∧ s.mem.Wf) (double_call y tys)
    fun _ s _ ⟨hok, hw⟩ => ⟨s, ⟨hw, ⟨rfl, hok.2⟩, own_emp _⟩, fun _ _ _ _ ⟨hv, hk⟩ =>
      ⟨hv, hk.frames ▸ hok.1, fun g hg => hok.2 g (hk.active ▸ hg)⟩⟩

/-- **`double`'s contract, partial** (whole-state, with `Mem.Wf`). -/
theorem double_partial (y : BitVec 32) (tys : List Ty) :
    ⦃fun _ s _ => Ok s ∧ s.mem.Wf⦄ Module.call {} quadMod ⟨.fn 0, [.int 32 (.val y)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (y + y))) ∧ Ok s; EF⦄ :=
  triple_partial_of_total (double_total y tys)

/-- **`quad x = 4x`, total** (whole-state, with `Mem.Wf`), from the native contract,
proved without unfolding the callee. -/
theorem quad_total (x : BitVec 32) :
    ⦃fun _ s _ => Ok s ∧ s.mem.Wf⦄ Module.call {} quadMod ⟨.fn 1, [.int 32 (.val x)], [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val (x + x + (x + x)))); ET⦄ :=
  triple_of_ltripleL_at (quad_call x []) fun _ s _ ⟨hok, hw⟩ =>
    ⟨s, ⟨hw, ⟨rfl, hok.2⟩, own_emp _⟩, fun _ _ _ _ h => h.1⟩

/-- **`quad x = 4x`, partial** (whole-state, with `Mem.Wf`). -/
theorem quad_partial (x : BitVec 32) :
    ⦃fun _ s _ => Ok s ∧ s.mem.Wf⦄ Module.call {} quadMod ⟨.fn 1, [.int 32 (.val x)], [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val (x + x + (x + x)))); EF⦄ :=
  triple_partial_of_total (quad_total x)

/-- `double_call`'s precondition holds at the empty memory with nothing active. -/
example (tys : List Ty) :
    Applies (double_call (w := w) 3#32 tys { mem := Mem.empty }) { mem := Mem.empty } :=
  fun _ _ => ⟨Mem.Wf.empty, own_mono (fun _ h => ⟨⟨rfl, fun _ hg => by simp at hg⟩, h⟩)
    (own_emp _)⟩

/-- `quad_call`'s precondition holds at the empty memory with nothing active. -/
example (tys : List Ty) :
    Applies (quad_call (w := w) 3#32 tys { mem := Mem.empty }) { mem := Mem.empty } :=
  fun _ _ => ⟨Mem.Wf.empty, own_mono (fun _ h => ⟨⟨rfl, fun _ hg => by simp at hg⟩, h⟩)
    (own_emp _)⟩

/-- `quad_body`'s precondition holds at the state entering `quad(3)` from the empty memory. -/
example :
    Applies (quad_body (w := w) 3#32 { mem := Mem.empty }) (enterSt {} 1 {} { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨⟨fr_enter .., activeOK_enter fun _ hg => by simp at hg⟩, h⟩)
      (own_emp _)⟩

end

end LLVM2Lean.Tests.IR.Own.Body.Calls
