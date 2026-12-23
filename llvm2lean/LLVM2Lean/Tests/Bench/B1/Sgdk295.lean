-- Embeds IR compiled from SGDK (MIT License); see THIRD-PARTY.md.
import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Own.CallUnrooted
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.Tests.Bench.OwnTests.Concrete

/-!
# Benchmark B1, `sgdk-pr-295`: `fix16Round`

SGDK's `fix16` is a 10.6 fixed-point `s16`. `fix16Round(v)` rounds `v` to an integral `fix16`: it
masks the six fraction bits off, after adding one (`64`) when the fraction exceeds one half. The
buggy test `FIX16(v) > FIX16(0.5)` multiplies the whole value by 64 instead of masking the six
fraction bits. The same shape as `Sgdk295RoundedInt.lean` (the case `sgdk-pr-295-rounded-int`).

The case's property: for every `v` whose six fraction bits (of the
sign-extended value) are at most 32, the result is the masked integer part `trunc₁₆ (sext v & ~63)`,
without failure.

Each body is proved over owned memory, as a local triple through the lens `stL`, by `llvm_lvcgen`
block by block (one cut map for both versions); the call by the entry rule of a function that roots
no argument (`ltripleL_call_unrooted`). The whole-state statements follow through
`IR/Own/Bridge.lean`, with `Mem.Wf` at the call: `fixed_spec`, `fixed_property` (any containing
module, total), the statements in the case's own module (`fix16Round_spec`, `fix16Round_property`,
partial; `buggy_spec`, total); the bug theorem from the native contract (`ltripleL_forces`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open BenchProofs.OwnTests.Concrete (Applies)

-- `ll_def` declares `<name>.f<i>` without the current namespace: give the full name.
ll_def BenchProofs.B1.Sgdk295.fixed "; ModuleID = 'sgdk-pr-295__fixed.ll'
source_filename = \"src/maths.c\"
; Normalized scalar verification fixture; the original target directives were:
; target datalayout = \"E-m:e-p:32:16:32-i8:8:8-i16:16:16-i32:16:32-n8:16:32-a:0:16-S16\"
; target triple = \"m68k-unknown-unknown-elf\"
; This function uses only target-independent fixed-width integer operations and
; LLVM2Lean rejects big-endian layouts, so the fixture states instead the
; x86-64 Linux target that proofs require (`ll_def`, `IR.llOptions`).
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: alwaysinline nounwind
define dso_local signext i16 @fix16Round(i16 noundef signext %0) #0 {
  %2 = sext i16 %0 to i32
  %3 = and i32 %2, 63
  %4 = trunc i32 %3 to i16
  %5 = sext i16 %4 to i32
  %6 = icmp sgt i32 %5, 32
  br i1 %6, label %7, label %14

7:                                                ; preds = %1
  %8 = sext i16 %0 to i32
  %9 = add nsw i32 %8, 64
  %10 = trunc i32 %9 to i16
  %11 = sext i16 %10 to i32
  %12 = and i32 %11, 65472
  %13 = trunc i32 %12 to i16
  br label %18

14:                                               ; preds = %1
  %15 = sext i16 %0 to i32
  %16 = and i32 %15, 65472
  %17 = trunc i32 %16 to i16
  br label %18

18:                                               ; preds = %14, %7
  %.0 = phi i16 [ %13, %7 ], [ %17, %14 ]
  ret i16 %.0
}

attributes #0 = { alwaysinline nounwind \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" }

!llvm.module.flags = !{!0, !1}
!llvm.ident = !{!2}

!0 = !{i32 1, !\"wchar_size\", i32 4}
!1 = !{i32 7, !\"frame-pointer\", i32 2}
!2 = !{!\"Ubuntu clang version 14.0.0-1ubuntu1.1\"}
"

namespace BenchProofs.B1.Sgdk295

section
variable [Who]

/-- `sext i16 → i32` of the argument. -/
def sx (x : BitVec 16) : BitVec 32 := x.signExtend 32

/-- The branch condition: the six fraction bits exceed one half. -/
def cond (x : BitVec 16) : Bool := (32#32).slt (((sx x &&& 63#32).setWidth 16).signExtend 32)

/-- The rounded-up value (`%13`) and the truncated one (`%17`). -/
def up (x : BitVec 16) : BitVec 16 :=
  ((((sx x + 64#32).setWidth 16).signExtend 32) &&& 65472#32).setWidth 16
def down (x : BitVec 16) : BitVec 16 := (sx x &&& 65472#32).setWidth 16

/-- The result of the fixed `fix16Round`. -/
def fixedResult (x : BitVec 16) : BitVec 16 := if cond x then up x else down x

end

section
variable {w : Who}

/-- `add nsw i32 (sext x), 64` does not overflow: no poison on the rounding path. -/
theorem no_overflow (x : BitVec 16) : (x.signExtend 32).saddOverflow 64#32 = false := by
  have h1 := BitVec.toInt_lt (x := x)
  have h2 := BitVec.le_toInt (x := x)
  have h3 : (x.signExtend 32).toInt = x.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have h4 : (64#32).toInt = 64 := by decide
  simp only [BitVec.saddOverflow, h3, h4, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  simp only [show (2 : Int) ^ (16 - 1) = 32768 by decide,
    show (2 : Int) ^ (32 - 1) = 2147483648 by decide] at *
  omega

/-- A total triple is a partial one (`DivPost.total` refuses every divergence). -/
theorem partial_of_total {α : Type} {x : M α} {P : SemM.Assn St Event}
    {Q : α → SemM.Assn St Event} {EU : Outcome → St → List Event → Prop}
    (h : Triple x P Q (EU, DivPost.total)) : Triple x P Q (EU, DivPost.partial) :=
  ⟨fun o s hi hp => by
    have := h.le_wp o s hi hp
    revert this
    rw [SemM.wp_eq, SemM.wp_eq]
    cases x.run o s with
    | ret l p => obtain ⟨r, s'⟩ := p; cases r <;> exact id
    | div t => exact fun _ => trivial⟩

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

/-- The measure: the blocks left. -/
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

/-- Total correctness on every input, preserving the caller's state when the callee is not
active and the memory is well formed. -/
theorem fixed_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (x : BitVec 16) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, [.int 16 (.val x)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 16 (.val (fixedResult x))) ∧ St.Kept s₀ s; ET⦄ := by
  llvm_from_native (fixed_spec_local mdl g hg x tys s₀)

/-- A value of at most 32, truncated to `i16` and sign-extended back, is not above 32. -/
theorem slt_small (v : BitVec 32) (h : v.toNat ≤ 32) :
    (32#32).slt ((v.setWidth 16).signExtend 32) = false := by
  have hw : (v.setWidth 16).toNat = v.toNat := by simp [BitVec.toNat_setWidth]; omega
  have hm : (v.setWidth 16).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hw]; omega
  have hs : ((v.setWidth 16).signExtend 32).toNat = v.toNat := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]; simp [BitVec.toNat_setWidth]; omega
  simp only [BitVec.slt, decide_eq_false_iff_not, Int.not_lt]
  rw [BitVec.toInt_eq_toNat_of_lt (x := (v.setWidth 16).signExtend 32) (by rw [hs]; omega),
    BitVec.toInt_eq_toNat_of_lt (x := 32#32) (by decide), hs]
  simp; omega

/-- Fraction bits at most one half: the branch is not taken. -/
theorem cond_false (x : BitVec 16) (h : (sx x &&& 63#32).toNat ≤ 32) : cond x = false :=
  slt_small _ h

/-- **The case's property** (fixed), in any containing module: for every input whose fraction is
at most one half, no UB, termination, and the masked integer part `trunc₁₆ (sext v & ~63)`. -/
theorem fixed_property (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (x : BitVec 16) (hfrac : (sx x &&& 63#32).toNat ≤ 32) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, [.int 16 (.val x)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 16 (.val ((sx x &&& 65472#32).setWidth 16))) ∧
      St.Kept s₀ s; ET⦄ := by
  have := fixed_spec (w := w) mdl g hg x tys s₀
  simp only [fixedResult, cond_false x hfrac, down] at this
  exact this

/-- **The fixed `fix16Round`** (in the case's own module, with `Mem.Wf`):
no UB (no outcome at all) and the rounded value, for every input (partial correctness, as in the
example). -/
theorem fix16Round_spec (x : BitVec 16) :
    ⦃fun _ s _ => s.active = [] ∧ s.mem.Wf⦄
      Module.call {} fixed ⟨.fn 0, [.int 16 (.val x)], [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 16 (.val (fixedResult x))); EF⦄ :=
  ⟨fun o s h ⟨ha, hw⟩ =>
    Triple.entails_wp_of_post (partial_of_total (fixed_spec fixed 0 rfl x [] s))
      (fun _ _ _ _ hr => hr.1) o s h ⟨rfl, by simp [ha], hw⟩⟩

/-- **The case's property** (with `Mem.Wf`): for every input
whose six fraction bits encode at most one half, `fix16Round` returns the masked integer part,
without failure. -/
theorem fix16Round_property (x : BitVec 16) (hfrac : (sx x &&& 63#32).toNat ≤ 32) :
    ⦃fun _ s _ => s.active = [] ∧ s.mem.Wf⦄
      Module.call {} fixed ⟨.fn 0, [.int 16 (.val x)], [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 16 (.val ((sx x &&& 65472#32).setWidth 16))); EF⦄ := by
  have := fix16Round_spec (w := w) x
  simpa [fixedResult, cond_false x hfrac, down] using this

/-! ### The native contracts apply at a concrete state -/

example (x : BitVec 16) (call : CallTarget → M Ret) :
    Applies (fixed_body_kept (w := w) stEmpty fixed 0 x call) s₁ :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨⟨InCall.enter .., enterSt_topFrameEmpty ..⟩, h⟩) (own_emp _)⟩

example (x : BitVec 16) :
    Applies (fixed_spec_local (w := w) fixed 0 rfl x [] stEmpty) stEmpty :=
  fun _ _ => ⟨Mem.Wf.empty, own_mono (fun _ h => ⟨⟨rfl, by simp [stEmpty]⟩, h⟩) (own_emp _)⟩

end

end BenchProofs.B1.Sgdk295

-- `ll_def` declares `<name>.f<i>` without the current namespace: give the full name.
ll_def BenchProofs.B1.Sgdk295.buggy "; ModuleID = 'sgdk-pr-295__buggy.ll'
source_filename = \"src/maths.c\"
; Normalized scalar verification fixture; the original target directives were:
; target datalayout = \"E-m:e-p:32:16:32-i8:8:8-i16:16:16-i32:16:32-n8:16:32-a:0:16-S16\"
; target triple = \"m68k-unknown-unknown-elf\"
; This function uses only target-independent fixed-width integer operations and
; LLVM2Lean rejects big-endian layouts, so the fixture states instead the
; x86-64 Linux target that proofs require (`ll_def`, `IR.llOptions`).
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: alwaysinline nounwind
define dso_local signext i16 @fix16Round(i16 noundef signext %0) #0 {
  %2 = sext i16 %0 to i32
  %3 = mul nsw i32 %2, 64
  %4 = trunc i32 %3 to i16
  %5 = sext i16 %4 to i32
  %6 = icmp sgt i32 %5, 32
  br i1 %6, label %7, label %14

7:                                                ; preds = %1
  %8 = sext i16 %0 to i32
  %9 = add nsw i32 %8, 64
  %10 = trunc i32 %9 to i16
  %11 = sext i16 %10 to i32
  %12 = and i32 %11, 65472
  %13 = trunc i32 %12 to i16
  br label %18

14:                                               ; preds = %1
  %15 = sext i16 %0 to i32
  %16 = and i32 %15, 65472
  %17 = trunc i32 %16 to i16
  br label %18

18:                                               ; preds = %14, %7
  %.0 = phi i16 [ %13, %7 ], [ %17, %14 ]
  ret i16 %.0
}

attributes #0 = { alwaysinline nounwind \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" }

!llvm.module.flags = !{!0, !1}
!llvm.ident = !{!2}

!0 = !{i32 1, !\"wchar_size\", i32 4}
!1 = !{i32 7, !\"frame-pointer\", i32 2}
!2 = !{!\"Ubuntu clang version 14.0.0-1ubuntu1.1\"}
"

namespace BenchProofs.B1.Sgdk295

variable {w : Who}

/-- The buggy branch condition: the "fraction" is the whole value times 64. -/
def condB (x : BitVec 16) : Bool := (32#32).slt (((sx x * 64#32).setWidth 16).signExtend 32)

/-- The result of the buggy `fix16Round`. -/
def buggyResult (x : BitVec 16) : BitVec 16 := if condB x then up x else down x

/-- `mul nsw i32 (sext x), 64` does not overflow: the buggy function has no poison either. -/
theorem no_overflow_mul (x : BitVec 16) : (x.signExtend 32).smulOverflow 64#32 = false := by
  have h1 := BitVec.toInt_lt (x := x)
  have h2 := BitVec.le_toInt (x := x)
  have h3 : (x.signExtend 32).toInt = x.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have h4 : (64#32).toInt = 64 := by decide
  simp only [BitVec.smulOverflow, h3, h4, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  simp only [show (2 : Int) ^ (16 - 1) = 32768 by decide,
    show (2 : Int) ^ (32 - 1) = 2147483648 by decide] at *
  omega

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

/-- **The buggy `fix16Round`, total correctness** (with `Mem.Wf`): it
terminates, has no UB, and returns `buggyResult x`. -/
theorem buggy_spec (x : BitVec 16) :
    ⦃fun _ s _ => s.active = [] ∧ s.mem.Wf⦄
      Module.call {} buggy ⟨.fn 0, [.int 16 (.val x)], [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 16 (.val (buggyResult x))); ET⦄ := by
  llvm_from_native (buggy_spec_local x)

/-- On `80` (`1.25` in 10.6 fixed point, fraction `16/64` ≤ one half) the buggy function rounds up
to `128` (`2.0`); the property demands `64` (`1.0`). -/
theorem buggy_80 : buggyResult 80 = 128 ∧ (sx 80 &&& 63#32).toNat ≤ 32 ∧
    (sx 80 &&& 65472#32).setWidth 16 = 64 := by decide

/-- **The case's property fails for the buggy function**: the native total contract pins the run's
result to `128` at the empty state, while the property would pin it to `64` (`ltripleL_forces`). -/
theorem buggy_violates_property :
    ¬ (∀ x : BitVec 16, (sx x &&& 63#32).toNat ≤ 32 →
      ⦃fun _ s _ => s.active = []⦄ Module.call {} buggy ⟨.fn 0, [.int 16 (.val x)], [], {}⟩
      ⦃fun r _ _ _ => r = .ret (.int 16 (.val ((sx x &&& 65472#32).setWidth 16))); EF⦄) := by
  intro H
  obtain ⟨h128, hfrac, h64⟩ := buggy_80
  have := ltripleL_forces (A := fun s => s.active = []) stEmpty Mem.Wf.empty rfl
    (buggy_spec_local 80) (H 80 hfrac)
  rw [h128, h64] at this
  simp at this

/-! ### The native contracts apply at a concrete state -/

example (x : BitVec 16) (call : CallTarget → M Ret) :
    Applies (buggy_body (w := w) x call) s₁ :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨enterSt_topFrameEmpty .., h⟩) (own_emp _)⟩

example (x : BitVec 16) : Applies (buggy_spec_local (w := w) x) stEmpty :=
  fun _ _ => ⟨Mem.Wf.empty, own_mono (fun _ h => ⟨rfl, h⟩) (own_emp _)⟩

end BenchProofs.B1.Sgdk295
