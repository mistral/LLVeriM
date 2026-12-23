-- Embeds IR compiled from libfixmath (MIT License); see THIRD-PARTY.md.
import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Own.CallUnrooted
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.Tests.Bench.OwnTests.Concrete

/-!
# Benchmark B1, `libfixmath-pr-26`: `fix16_abs`

`fix16_abs(x) = x < 0 ? -x : x`. The buggy version negates with `sub nsw`, so `INT32_MIN` gives
poison; the fix negates as `uint32_t` (no flag), which wraps to `INT32_MIN`.

The case's property: on every defined 32-bit input, the result is a defined
32-bit value and execution does not fail.

Each body is proved over owned memory, as a local triple through the lens `stL`, by `llvm_lvcgen`
block by block (one cut map for both versions); the call from the body by the entry rule of a
function that roots no argument (`ltripleL_call_unrooted`). The fixed contract carries the
caller's state (`St.Kept s₀`) as a pure fact of its postcondition (`fixed_spec_local`). The
whole-state statements follow through `IR/Own/Bridge.lean`, with `Mem.Wf` at the call
(`fixed_spec`, `buggy_spec` and their corollaries); the bug theorem from the native contract
(`ltripleL_forces`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open BenchProofs.OwnTests.Concrete (Applies)

-- `ll_def` declares `<name>.f<i>` without the current namespace: give the full name.
ll_def BenchProofs.B1.Libfixmath26.fixed "; ModuleID = 'libfixmath-pr-26__fixed.ll'
source_filename = \"libfixmath/fix16.h\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

; Function Attrs: noinline nounwind uwtable
define hidden i32 @fix16_abs(i32 noundef %0) #0 {
  %2 = icmp slt i32 %0, 0
  br i1 %2, label %3, label %5

3:                                                ; preds = %1
  %4 = sub i32 0, %0
  br label %6

5:                                                ; preds = %1
  br label %6

6:                                                ; preds = %5, %3
  %7 = phi i32 [ %4, %3 ], [ %0, %5 ]
  ret i32 %7
}

; Function Attrs: nofree nosync nounwind readnone speculatable willreturn
declare void @llvm.dbg.value(metadata, metadata, metadata) #1

attributes #0 = { noinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { nofree nosync nounwind readnone speculatable willreturn }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6}
!llvm.ident = !{!7}

!0 = !{i32 7, !\"Dwarf Version\", i32 5}
!1 = !{i32 2, !\"Debug Info Version\", i32 3}
!2 = !{i32 1, !\"wchar_size\", i32 4}
!3 = !{i32 7, !\"PIC Level\", i32 2}
!4 = !{i32 7, !\"PIE Level\", i32 2}
!5 = !{i32 7, !\"uwtable\", i32 1}
!6 = !{i32 7, !\"frame-pointer\", i32 2}
!7 = !{!\"Ubuntu clang version 14.0.0-1ubuntu1.1\"}
"

namespace BenchProofs.B1.Libfixmath26

section
variable [Who]

def fixedResult (x : BitVec 32) : BitVec 32 := if x.slt 0#32 then 0#32 - x else x

/-- The cut map of either version, for a fact `A` on the state and the joined value `v`: label 1
is block `%5` (`x ≥ 0`), label 2 is block `%3` (`x < 0`), label 3 the join; no owned memory. -/
def cut (A : St → Prop) (x : BitVec 32) (v : PVal 32) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.int 32 (.val x)] ∧ A s ∧ MProp.emp r
  | (1, ρ), _, s, _, r => (∃ c, ρ = #[.int 32 (.val x), c]) ∧ x.slt 0#32 = false ∧ A s ∧
      MProp.emp r
  | (2, ρ), _, s, _, r => (∃ c, ρ = #[.int 32 (.val x), c]) ∧ x.slt 0#32 = true ∧ A s ∧
      MProp.emp r
  | (3, ρ), _, s, _, r => (∃ c, ρ = #[.int 32 (.val x), c, .int 32 v]) ∧ A s ∧ MProp.emp r
  | _, _, _, _, _ => False

def μ (j : Label × Env) : Nat := 3 - j.1

/-- The state inside the call from `s₀`, the innermost frame owning no block. -/
abbrev InK (s₀ s : St) : Prop := InCall s₀ s ∧ TopFrameEmpty s.mem

end

section
variable {w : Who}

/-- **The fixed body, keeping the caller's state**: from inside the call from `s₀`, both branches
and the join return `fixedResult x` and give the caller its state back. -/
theorem fixed_body_kept (s₀ : St) (mdl : Module) (g : FnId) (x : BitVec 32)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g fixed.f0) (0, #[.int 32 (.val x)]))
      (fun _ s _ r => InK s₀ s ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (fixedResult x))) ∧ St.Kept s₀ s) ∧
        MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cut (InK s₀) x (.val (fixedResult x))) μ _
    (fun ⟨l, ρ⟩ => ?_) _).pre fun _ _ _ _ ⟨ht, he⟩ => ⟨rfl, ht, he⟩
  match l with
  | 0 =>
    llvm_lvcgen [cut, InK]
    vcs_eq 2
    all_goals simp_all [μ]
  | 1 =>
    llvm_lvcgen [cut, InK]
    vcs_eq 2
    all_goals simp_all [μ, fixedResult]
  | 2 =>
    llvm_lvcgen [cut, InK]
    vcs_eq 2
    all_goals simp_all [μ, fixedResult]
  | 3 =>
    llvm_lvcgen [cut] specs [ltripleL_popFrame_keptU s₀ (InK s₀) (fun _ h => h)]
  | _ + 4 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **The call contract over owned memory**, in any containing module: from a caller state `s₀`
where `g` is not active, the call returns `fixedResult x` and gives the caller its state back
(`St.Kept s₀`); any owned memory passes it. -/
theorem fixed_spec_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (x : BitVec 32) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.int 32 (.val x)], tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active) ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (fixedResult x))) ∧ St.Kept s₀ s) ∧
        MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_unrooted (cfg := {}) hg rfl rfl (A := fun s => s = s₀ ∧ g ∉ s.active)
    (fun _ hs => ⟨NorecOK.of_not_mem hs.2, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
    fun _ ⟨hs, _⟩ => by subst hs; exact fixed_body_kept _ mdl g x _

/-- Total correctness on every input in any containing module, preserving arbitrary caller
state through both branches and the join, provided the callee is not active and the memory is
well formed. -/
theorem fixed_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (x : BitVec 32) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, [.int 32 (.val x)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (fixedResult x))) ∧ St.Kept s₀ s; ET⦄ := by
  llvm_from_native (fixed_spec_local mdl g hg x tys s₀)

/-- **The case's property** (fixed): a defined 32-bit result, termination, no UB, and
preservation of arbitrary caller state. -/
theorem fixed_property (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (x : BitVec 32) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, [.int 32 (.val x)], tys, {}⟩
    ⦃fun r _ s _ => (∃ v : BitVec 32, r = .ret (.int 32 (.val v))) ∧ St.Kept s₀ s; ET⦄ := by
  exact ⟨Triple.entails_wp_of_post (fixed_spec mdl g hg x tys s₀)
    (fun _ _ _ _ h => ⟨⟨_, h.1⟩, h.2⟩)⟩

/-- The total contract as a continuation-style call rule. -/
theorem fixed_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (x : BitVec 32) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, [.int 32 (.val x)], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ s.mem.Wf) ⊓ fun o s _ => ∀ s' h', St.Kept s s' →
        Q (.ret (.int 32 (.val (fixedResult x)))) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_rel_total (fun s₀ => fixed_spec mdl g hg x tys s₀) Q EU

/-- Callers using only definedness may continue at any defined 32-bit result. -/
theorem fixed_property_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (x : BitVec 32) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, [.int 32 (.val x)], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ s.mem.Wf) ⊓ fun o s _ => ∀ (v : BitVec 32) s' h',
        St.Kept s s' → Q (.ret (.int 32 (.val v))) o s' h')
      Q (EU, DivPost.total) :=
  ⟨fun o s hist hp => by
    simp only [meet_apply_3] at hp
    apply (fixed_call mdl g hg x tys Q EU).le_wp o s hist
    simp only [meet_apply_3]
    exact ⟨hp.1, hp.2 (fixedResult x)⟩⟩

/-- The call rule applies with a live caller frame and activation over a well-formed memory,
keeping its contents and active stack. Slot 1 embeds the compiled callee away from its original
module's slot 0. -/
example (x : BitVec 32) (s₀ : St) (hw : s₀.mem.Wf) :
    ⦃fun _ s _ => s = enterSt {} 0 {} s₀ ∧ 1 ∉ s.active⦄
      Module.call {} { fixed with funcs := #[{ fixed.f0 with attrs := { fixed.f0.attrs with norecurse := true } }, fixed.f0] }
        ⟨.fn 1, [.int 32 (.val x)], [.int 32], {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (fixedResult x))) ∧
      s.mem.contents = s₀.mem.contents ∧ s.active = 0 :: s₀.active ∧
      s.mem.frames ≠ []; ET⦄ := by
  refine ⟨fun o s hist ⟨hs, ha⟩ => ?_⟩
  have hC := fixed_call (w := w) { fixed with funcs := #[{ fixed.f0 with attrs := { fixed.f0.attrs with norecurse := true } }, fixed.f0] } 1 rfl
    x [.int 32]
  apply (hC _ (fun _ _ _ => False)).le_wp o s hist
  simp only [meet_apply_3]
  subst hs
  refine ⟨⟨ha, Mem.Wf.pushFrameB hw (pushFrameB_of_room trivial)⟩, fun s' h' hk => ?_⟩
  exact ⟨trivial, hk.contents, hk.active, by simp [hk.frames]⟩

/-! ### The native contracts apply at a concrete state

The fixed body inside the call from the empty state (`s₁`, one frame pushed), and the call from
the empty state, meet their preconditions with a well-formed memory. -/

example (x : BitVec 32) (call : CallTarget → M Ret) :
    Applies (fixed_body_kept (w := w) stEmpty fixed 0 x call) s₁ := by
  concrete_applies

example (x : BitVec 32) :
    Applies (fixed_spec_local (w := w) fixed 0 rfl x [] stEmpty) stEmpty := by
  concrete_applies

end

/-! ## The buggy `fix16_abs`: `sub nsw i32 0, %0` -/

end BenchProofs.B1.Libfixmath26

-- `ll_def` declares `<name>.f<i>` without the current namespace: give the full name.
ll_def BenchProofs.B1.Libfixmath26.buggy "; ModuleID = 'libfixmath-pr-26__buggy.ll'
source_filename = \"libfixmath/fix16.h\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

; Function Attrs: noinline nounwind uwtable
define hidden i32 @fix16_abs(i32 noundef %0) #0 {
  %2 = icmp slt i32 %0, 0
  br i1 %2, label %3, label %5

3:                                                ; preds = %1
  %4 = sub nsw i32 0, %0
  br label %6

5:                                                ; preds = %1
  br label %6

6:                                                ; preds = %5, %3
  %7 = phi i32 [ %4, %3 ], [ %0, %5 ]
  ret i32 %7
}

; Function Attrs: nofree nosync nounwind readnone speculatable willreturn
declare void @llvm.dbg.value(metadata, metadata, metadata) #1

attributes #0 = { noinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { nofree nosync nounwind readnone speculatable willreturn }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6}
!llvm.ident = !{!7}

!0 = !{i32 7, !\"Dwarf Version\", i32 5}
!1 = !{i32 2, !\"Debug Info Version\", i32 3}
!2 = !{i32 1, !\"wchar_size\", i32 4}
!3 = !{i32 7, !\"PIC Level\", i32 2}
!4 = !{i32 7, !\"PIE Level\", i32 2}
!5 = !{i32 7, !\"uwtable\", i32 1}
!6 = !{i32 7, !\"frame-pointer\", i32 2}
!7 = !{!\"Ubuntu clang version 14.0.0-1ubuntu1.1\"}
"

namespace BenchProofs.B1.Libfixmath26

variable {w : Who}

/-- The buggy result, poison on `INT32_MIN`. -/
def buggyResult (x : BitVec 32) : PVal 32 :=
  if x.slt 0#32 then PVal.poisonIf ((0#32).ssubOverflow x) (0#32 - x) else .val x

/-- The buggy body over owned memory: both branches and the join return `buggyResult x`. -/
theorem buggy_body (x : BitVec 32) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} buggy call 0 buggy.f0) (0, #[.int 32 (.val x)]))
      (fun _ s _ r => TopFrameEmpty s.mem ∧ MProp.emp r)
      (fun v _ _ _ r => v = .ret (.int 32 (buggyResult x)) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cut (fun s => TopFrameEmpty s.mem) x (buggyResult x)) μ _
    (fun ⟨l, ρ⟩ => ?_) _).pre fun _ _ _ _ ⟨ht, he⟩ => ⟨rfl, ht, he⟩
  match l with
  | 0 =>
    llvm_lvcgen [cut]
    vcs_eq 2
    all_goals simp_all [μ]
  | 1 =>
    llvm_lvcgen [cut]
    vcs_eq 2
    all_goals simp_all [μ, buggyResult]
  | 2 =>
    llvm_lvcgen [cut]
    vcs_eq 2
    all_goals simp_all [μ, buggyResult]
  | 3 =>
    llvm_lvcgen [cut]
  | _ + 4 => exact LTriple.of_false fun _ _ _ _ h => h

/-- The buggy call over owned memory, from a state with nothing active. -/
theorem buggy_spec_local (x : BitVec 32) :
    LTriple stL (Module.call {} buggy ⟨.fn 0, [.int 32 (.val x)], [], {}⟩ : M Ret)
      (fun _ s _ r => s.active = [] ∧ MProp.emp r)
      (fun v _ _ _ r => v = .ret (.int 32 (buggyResult x)) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_unrooted (cfg := {}) buggy.get_f0 rfl rfl
    (fun _ hs => ⟨NorecOK.of_not_mem (by simp [hs]), .cons (Or.inl rfl) (.nil _ _), trivial⟩)
    fun _ _ => (buggy_body x _).pre fun _ _ _ _ ⟨⟨_, ht⟩, he⟩ => ⟨ht, he⟩

/-- **The buggy `fix16_abs`, total correctness on every input**: no UB inside the function
(no `noundef` on its return), and the result `buggyResult x`, which is poison on `INT32_MIN`. -/
theorem buggy_spec (x : BitVec 32) :
    ⦃fun _ s _ => s.active = [] ∧ s.mem.Wf⦄
      Module.call {} buggy ⟨.fn 0, [.int 32 (.val x)], [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 32 (buggyResult x)); ET⦄ := by
  llvm_from_native (buggy_spec_local x)

/-- **The case's property fails for the buggy function**: on `INT32_MIN` the result is poison. -/
theorem buggy_violates_property :
    ¬ (∀ x : BitVec 32,
      ⦃fun _ s _ => s.active = []⦄ Module.call {} buggy ⟨.fn 0, [.int 32 (.val x)], [], {}⟩
      ⦃fun r _ _ _ => ∃ v : BitVec 32, r = .ret (.int 32 (.val v)); EF⦄) := by
  intro H
  have := ltripleL_forces (A := fun s => s.active = []) stEmpty Mem.Wf.empty rfl
    (buggy_spec_local (BitVec.intMin 32)) (H (BitVec.intMin 32))
  have h : buggyResult (BitVec.intMin 32) = .poison := by decide
  rw [h] at this
  simp at this

/-! ### The native contracts apply at a concrete state -/

example (x : BitVec 32) (call : CallTarget → M Ret) :
    Applies (buggy_body (w := w) x call) s₁ := by
  concrete_applies

example (x : BitVec 32) : Applies (buggy_spec_local (w := w) x) stEmpty := by
  concrete_applies

end BenchProofs.B1.Libfixmath26
