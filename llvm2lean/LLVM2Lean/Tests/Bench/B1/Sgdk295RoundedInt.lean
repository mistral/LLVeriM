-- Embeds IR compiled from SGDK (MIT License); see THIRD-PARTY.md.
import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Own.CallUnrooted
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.Tests.Bench.OwnTests.Concrete

/-!
# Benchmark B1, `sgdk-pr-295-rounded-int`: `fix16ToRoundedInt`

SGDK's `fix16` is a 10.6 fixed-point `s16`. `fix16ToRoundedInt(v)` returns `v >> 6`, plus one
when the fraction exceeds one half. The buggy test `FIX16(v) > FIX16(0.5)` multiplies the whole
value by 64 instead of masking the six fraction bits. Structure as in `Sgdk295.lean` (the
`sgdk-pr-295` case).

The case's property: for every `v` whose six fraction bits (of the
sign-extended value) are at most 32, the result is the 16-bit truncation of `(sext v) >>ₛ 6`,
without failure.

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
ll_def BenchProofs.B1.Sgdk295RoundedInt.fixed "; ModuleID = 'sgdk-pr-295-rounded-int__fixed.ll'
source_filename = \"src/maths.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

; Function Attrs: alwaysinline nounwind uwtable
define dso_local signext i16 @fix16ToRoundedInt(i16 noundef signext %0) #0 {
  %2 = sext i16 %0 to i32
  %3 = and i32 %2, 63
  %4 = trunc i32 %3 to i16
  %5 = sext i16 %4 to i32
  %6 = icmp sgt i32 %5, 32
  br i1 %6, label %7, label %14

7:                                                ; preds = %1
  %8 = sext i16 %0 to i32
  %9 = ashr i32 %8, 6
  %10 = trunc i32 %9 to i16
  %11 = sext i16 %10 to i32
  %12 = add nsw i32 %11, 1
  %13 = trunc i32 %12 to i16
  br label %18

14:                                               ; preds = %1
  %15 = sext i16 %0 to i32
  %16 = ashr i32 %15, 6
  %17 = trunc i32 %16 to i16
  br label %18

18:                                               ; preds = %14, %7
  %.0 = phi i16 [ %13, %7 ], [ %17, %14 ]
  ret i16 %.0
}

attributes #0 = { alwaysinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2, !3, !4}
!llvm.ident = !{!5}

!0 = !{i32 1, !\"wchar_size\", i32 4}
!1 = !{i32 7, !\"PIC Level\", i32 2}
!2 = !{i32 7, !\"PIE Level\", i32 2}
!3 = !{i32 7, !\"uwtable\", i32 1}
!4 = !{i32 7, !\"frame-pointer\", i32 2}
!5 = !{!\"Ubuntu clang version 14.0.0-1ubuntu1.1\"}
"

namespace BenchProofs.B1.Sgdk295RoundedInt

section
variable [Who]

def sx (x : BitVec 16) : BitVec 32 := x.signExtend 32

/-- The branch condition: the six fraction bits exceed one half. -/
def cond (x : BitVec 16) : Bool := (32#32).slt (((sx x &&& 63#32).setWidth 16).signExtend 32)

/-- The integer part (`%17`) and the integer part plus one (`%13`). -/
def down (x : BitVec 16) : BitVec 16 := ((sx x).sshiftRight 6).setWidth 16
def up (x : BitVec 16) : BitVec 16 := ((down x).signExtend 32 + 1#32).setWidth 16

def fixedResult (x : BitVec 16) : BitVec 16 := if cond x then up x else down x

end

section
variable {w : Who}

/-- `add nsw i32 (sext (trunc (x >>ₛ 6))), 1` does not overflow. -/
theorem no_overflow (x : BitVec 16) :
    ((((x.signExtend 32).sshiftRight 6).setWidth 16).signExtend 32).saddOverflow 1#32 = false := by
  bv_decide

end

section
variable [Who]

/-- The cut map of either version, for a fact `A` on the state, the branch condition `k` and the
joined value `v`: label 1 is block `%14` (no rounding), label 2 is block `%7`, label 3 the join;
no owned memory. -/
def cut (A : St → Prop) (x : BitVec 16) (k : Bool) (v : BitVec 16) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.int 16 (.val x)] ∧ A s ∧ MProp.emp r
  | (1, ρ), _, s, _, r => (∃ a b c d e, ρ = #[.int 16 (.val x), a, b, c, d, e]) ∧ k = false ∧
      A s ∧ MProp.emp r
  | (2, ρ), _, s, _, r => (∃ a b c d e, ρ = #[.int 16 (.val x), a, b, c, d, e]) ∧ k = true ∧
      A s ∧ MProp.emp r
  | (3, ρ), _, s, _, r => (∃ a b c d e, ρ = #[.int 16 (.val x), a, b, c, d, e, .int 16 (.val v)]) ∧
      A s ∧ MProp.emp r
  | _, _, _, _, _ => False

def μ (j : Label × Env) : Nat := 3 - j.1

/-- The state inside the call from `s₀`, the innermost frame owning no block. -/
abbrev InK (s₀ s : St) : Prop := InCall s₀ s ∧ TopFrameEmpty s.mem

end

section
variable {w : Who}

/-- **The fixed body, keeping the caller's state**: from inside the call from `s₀`, both branches
and the join return `fixedResult x` and give the caller its state back. -/
theorem fixed_body_kept (s₀ : St) (mdl : Module) (g : FnId) (x : BitVec 16)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g fixed.f0) (0, #[.int 16 (.val x)]))
      (fun _ s _ r => InK s₀ s ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 16 (.val (fixedResult x))) ∧ St.Kept s₀ s) ∧
        MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cut (InK s₀) x (cond x) (fixedResult x)) μ _
    (fun ⟨l, ρ⟩ => ?_) _).pre fun _ _ _ _ ⟨ht, he⟩ => ⟨rfl, ht, he⟩
  match l with
  | 0 =>
    llvm_lvcgen [cut, InK]
    vcs_eq 3
    all_goals simp_all [μ, cond, sx]
  | 1 =>
    llvm_lvcgen [cut, InK]
    vcs_eq 2
    all_goals simp_all [μ, cond, sx, fixedResult, down]
  | 2 =>
    llvm_lvcgen [cut, InK]
    vcs_eq 2
    all_goals llvm_simp [μ, cond, sx, fixedResult, up, down, no_overflow x]
  | 3 =>
    llvm_lvcgen [cut] specs [ltripleL_popFrame_keptU s₀ (InK s₀) (fun _ h => h)]
  | _ + 4 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **The call contract over owned memory**, in any containing module: from a caller state `s₀`
where `g` is not active, the call returns `fixedResult x` and gives the caller its state back
(`St.Kept s₀`); any owned memory passes it. -/
theorem fixed_spec_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (x : BitVec 16) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.int 16 (.val x)], tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active) ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 16 (.val (fixedResult x))) ∧ St.Kept s₀ s) ∧
        MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_unrooted (cfg := {}) hg rfl rfl (A := fun s => s = s₀ ∧ g ∉ s.active)
    (fun _ hs => ⟨NorecOK.of_not_mem hs.2, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
    fun _ ⟨hs, _⟩ => by subst hs; exact fixed_body_kept _ mdl g x _

/-- Total correctness on every input, preserving arbitrary caller state when the callee is
not active and the memory is well formed. Unrelated `norecurse` functions in the containing
module are allowed. -/
theorem fixed_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (x : BitVec 16) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, [.int 16 (.val x)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 16 (.val (fixedResult x))) ∧ St.Kept s₀ s; ET⦄ := by
  llvm_from_native (fixed_spec_local mdl g hg x tys s₀)

/-- Fraction bits at most one half: the branch is not taken. -/
theorem cond_false (x : BitVec 16) (h : (sx x &&& 63#32).toNat ≤ 32) : cond x = false := by
  have h' : (sx x &&& 63#32) ≤ 32#32 := by rw [BitVec.le_def]; simpa using h
  simp only [cond, sx] at *
  bv_decide

/-- **The case's property** (fixed): for every input whose fraction is at most one half, no UB,
termination, and the result `(sext v) >>ₛ 6` truncated to 16 bits. -/
theorem fixed_property (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (x : BitVec 16) (hfrac : (sx x &&& 63#32).toNat ≤ 32) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, [.int 16 (.val x)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 16 (.val (((sx x).sshiftRight 6).setWidth 16))) ∧
      St.Kept s₀ s; ET⦄ := by
  have := fixed_spec (w := w) mdl g hg x tys s₀
  simp only [fixedResult, cond_false x hfrac, down] at this
  exact this

/-- Callers use the result and retain their state without unfolding the fixed body. -/
theorem fixed_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (x : BitVec 16) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, [.int 16 (.val x)], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ s.mem.Wf) ⊓ fun o s _ => ∀ s' h', St.Kept s s' →
        Q (.ret (.int 16 (.val (fixedResult x)))) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_rel_total (fun s₀ => fixed_spec mdl g hg x tys s₀) Q EU

/-- The fraction hypothesis stays explicit at the call site. -/
theorem fixed_property_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (x : BitVec 16) (hfrac : (sx x &&& 63#32).toNat ≤ 32) (tys : List Ty)
    (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, [.int 16 (.val x)], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ s.mem.Wf) ⊓ fun o s _ => ∀ s' h', St.Kept s s' →
        Q (.ret (.int 16 (.val (((sx x).sshiftRight 6).setWidth 16)))) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_rel_total (fun s₀ => fixed_property mdl g hg x hfrac tys s₀) Q EU

/-- A relocated callee preserves arbitrary well-formed contents and the already-active caller at
slot 0. -/
example (mem : Mem) (hw : mem.Wf) (x : BitVec 16) (hfrac : (sx x &&& 63#32).toNat ≤ 32) :
    ⦃fun _ s _ => s = enterSt {} 0 {} { mem := mem }⦄
      Module.call {} { fixed with funcs := #[{ fixed.f0 with attrs := { fixed.f0.attrs with norecurse := true } }, fixed.f0] }
        ⟨.fn 1, [.int 16 (.val x)], [.int 16], {}⟩
    ⦃fun r _ s _ => r = .ret (.int 16 (.val (((sx x).sshiftRight 6).setWidth 16))) ∧
      s.mem.contents = mem.contents ∧ s.active = [0]; ET⦄ := by
  have hC := fixed_property_call (w := w) { fixed with funcs := #[{ fixed.f0 with attrs := { fixed.f0.attrs with norecurse := true } }, fixed.f0] }
    1 rfl x hfrac [.int 16]
    (fun r _ s _ => r = .ret (.int 16 (.val (((sx x).sshiftRight 6).setWidth 16))) ∧
      s.mem.contents = mem.contents ∧ s.active = [0]) (fun _ _ _ => False)
  refine ⟨fun o s h hs => ?_⟩
  subst hs
  apply hC.le_wp o _ h
  simp only [meet_apply_3]
  refine ⟨⟨?_, Mem.Wf.pushFrameB hw (pushFrameB_of_room trivial)⟩, ?_⟩
  · simp [enterSt]
  · intro s' h' hk
    change True ∧ s'.mem.contents = mem.contents ∧ s'.active = [0]
    exact ⟨True.intro, hk.contents, hk.active⟩

/-! ### The native contracts apply at a concrete state

The fixed body inside the call from the empty state (`s₁`, one frame pushed), and the call from
the empty state, meet their preconditions with a well-formed memory. -/

example (x : BitVec 16) (call : CallTarget → M Ret) :
    Applies (fixed_body_kept (w := w) stEmpty fixed 0 x call) s₁ := by
  concrete_applies

example (x : BitVec 16) :
    Applies (fixed_spec_local (w := w) fixed 0 rfl x [] stEmpty) stEmpty := by
  concrete_applies

end

/-! ## The buggy `fix16ToRoundedInt`: `%3 = mul nsw i32 %2, 64` instead of `and i32 %2, 63` -/

end BenchProofs.B1.Sgdk295RoundedInt

-- `ll_def` declares `<name>.f<i>` without the current namespace: give the full name.
ll_def BenchProofs.B1.Sgdk295RoundedInt.buggy "; ModuleID = 'sgdk-pr-295-rounded-int__buggy.ll'
source_filename = \"src/maths.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

; Function Attrs: alwaysinline nounwind uwtable
define dso_local signext i16 @fix16ToRoundedInt(i16 noundef signext %0) #0 {
  %2 = sext i16 %0 to i32
  %3 = mul nsw i32 %2, 64
  %4 = trunc i32 %3 to i16
  %5 = sext i16 %4 to i32
  %6 = icmp sgt i32 %5, 32
  br i1 %6, label %7, label %14

7:                                                ; preds = %1
  %8 = sext i16 %0 to i32
  %9 = ashr i32 %8, 6
  %10 = trunc i32 %9 to i16
  %11 = sext i16 %10 to i32
  %12 = add nsw i32 %11, 1
  %13 = trunc i32 %12 to i16
  br label %18

14:                                               ; preds = %1
  %15 = sext i16 %0 to i32
  %16 = ashr i32 %15, 6
  %17 = trunc i32 %16 to i16
  br label %18

18:                                               ; preds = %14, %7
  %.0 = phi i16 [ %13, %7 ], [ %17, %14 ]
  ret i16 %.0
}

attributes #0 = { alwaysinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2, !3, !4}
!llvm.ident = !{!5}

!0 = !{i32 1, !\"wchar_size\", i32 4}
!1 = !{i32 7, !\"PIC Level\", i32 2}
!2 = !{i32 7, !\"PIE Level\", i32 2}
!3 = !{i32 7, !\"uwtable\", i32 1}
!4 = !{i32 7, !\"frame-pointer\", i32 2}
!5 = !{!\"Ubuntu clang version 14.0.0-1ubuntu1.1\"}
"

namespace BenchProofs.B1.Sgdk295RoundedInt

variable {w : Who}

def condB (x : BitVec 16) : Bool := (32#32).slt (((sx x * 64#32).setWidth 16).signExtend 32)

def buggyResult (x : BitVec 16) : BitVec 16 := if condB x then up x else down x

theorem no_overflow_mul (x : BitVec 16) : (x.signExtend 32).smulOverflow 64#32 = false := by
  bv_decide

/-- The buggy body over owned memory: both branches and the join return `buggyResult x`. -/
theorem buggy_body (x : BitVec 16) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} buggy call 0 buggy.f0) (0, #[.int 16 (.val x)]))
      (fun _ s _ r => TopFrameEmpty s.mem ∧ MProp.emp r)
      (fun v _ _ _ r => v = .ret (.int 16 (.val (buggyResult x))) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cut (fun s => TopFrameEmpty s.mem) x (condB x) (buggyResult x)) μ
    _ (fun ⟨l, ρ⟩ => ?_) _).pre fun _ _ _ _ ⟨ht, he⟩ => ⟨rfl, ht, he⟩
  match l with
  | 0 =>
    have hnm := no_overflow_mul x
    llvm_lvcgen [cut, hnm]
    vcs_eq 3
    all_goals simp_all [μ, condB, sx]
  | 1 =>
    llvm_lvcgen [cut]
    vcs_eq 2
    all_goals simp_all [μ, condB, sx, buggyResult, down]
  | 2 =>
    llvm_lvcgen [cut]
    vcs_eq 2
    all_goals llvm_simp [μ, condB, sx, buggyResult, up, down, no_overflow x]
  | 3 =>
    llvm_lvcgen [cut]
  | _ + 4 => exact LTriple.of_false fun _ _ _ _ h => h

/-- The buggy call over owned memory, from a state with nothing active. -/
theorem buggy_spec_local (x : BitVec 16) :
    LTriple stL (Module.call {} buggy ⟨.fn 0, [.int 16 (.val x)], [], {}⟩ : M Ret)
      (fun _ s _ r => s.active = [] ∧ MProp.emp r)
      (fun v _ _ _ r => v = .ret (.int 16 (.val (buggyResult x))) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_unrooted (cfg := {}) buggy.get_f0 rfl rfl
    (fun _ hs => ⟨NorecOK.of_not_mem (by simp [hs]), .cons (Or.inl rfl) (.nil _ _), trivial⟩)
    fun _ _ => (buggy_body x _).pre fun _ _ _ _ ⟨⟨_, ht⟩, he⟩ => ⟨ht, he⟩

/-- **The buggy `fix16ToRoundedInt`, total correctness on every input.** -/
theorem buggy_spec (x : BitVec 16) :
    ⦃fun _ s _ => s.active = [] ∧ s.mem.Wf⦄
      Module.call {} buggy ⟨.fn 0, [.int 16 (.val x)], [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 16 (.val (buggyResult x))); ET⦄ := by
  llvm_from_native (buggy_spec_local x)

/-- **The case's property fails for the buggy function**: `v = 1` (1/64) rounds up to `1`; the
property demands `0`. -/
theorem buggy_violates_property :
    ¬ (∀ x : BitVec 16, (sx x &&& 63#32).toNat ≤ 32 →
      ⦃fun _ s _ => s.active = []⦄ Module.call {} buggy ⟨.fn 0, [.int 16 (.val x)], [], {}⟩
      ⦃fun r _ _ _ => r = .ret (.int 16 (.val (((sx x).sshiftRight 6).setWidth 16))); EF⦄) := by
  intro H
  have := ltripleL_forces (A := fun s => s.active = []) stEmpty Mem.Wf.empty rfl
    (buggy_spec_local 1) (H 1 (by decide))
  have h1 : buggyResult 1 = 1 := by decide
  have h0 : ((sx 1).sshiftRight 6).setWidth 16 = 0#16 := by decide
  rw [h1, h0] at this
  simp at this

/-! ### The native contracts apply at a concrete state -/

example (x : BitVec 16) (call : CallTarget → M Ret) :
    Applies (buggy_body (w := w) x call) s₁ := by
  concrete_applies

example (x : BitVec 16) : Applies (buggy_spec_local (w := w) x) stEmpty := by
  concrete_applies

end BenchProofs.B1.Sgdk295RoundedInt
