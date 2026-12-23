-- Embeds IR compiled from libass (ISC License); see THIRD-PARTY.md.
import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Own.CallUnrooted
import LLVM2Lean.IR.Own.CallBody
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.Tests.Bench.OwnTests.Concrete

/-!
# Benchmark B1, `libass-pr-261`: `mult_alpha`

The buggy `mult_alpha(a, b) = 0xFF - (0xFF - a)·(0xFF - b)/0xFF` in `u32` wraps once an operand
exceeds `0xFF`. The fix computes `a - (a·b + 0x7F)/0xFF + b` in 64 bits.

The case's property: for every 32-bit `b`, `mult_alpha(0, b) = b`, without
failure. The fixed contract holds in any containing module and preserves arbitrary caller state when
the callee is not active; `fixed_call` and `fixed_property_call` expose it to the caller's
verification conditions.

Each body is proved over owned memory, as a local triple through the lens `stL`, by `llvm_lvcgen`
on its one block (`LTriple.runBM_one`); the call from the body by the entry rule of a function
that roots no argument (`ltripleL_call_unrooted`). The fixed contract carries the caller's state
(`St.Kept s₀`) as a pure fact of its postcondition (`fixed_spec_local`); a caller's block uses it
at each call site, its own facts kept (`ltripleL_call_keep`). The whole-state statements follow
through `IR/Own/Bridge.lean`, with `Mem.Wf` at the call; the bug theorem from the native contract
(`ltripleL_forces`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open BenchProofs.OwnTests.Concrete (Applies)

-- `ll_def` declares `<name>.f<i>` without the current namespace: give the full name.
ll_def BenchProofs.B1.Libass261.fixed "; ModuleID = 'libass-pr-261__fixed.ll'
source_filename = \"libass/ass_parse.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @mult_alpha(i32 noundef %0, i32 noundef %1) #0 {
  %3 = zext i32 %0 to i64
  %4 = zext i32 %0 to i64
  %5 = zext i32 %1 to i64
  %6 = mul i64 %4, %5
  %7 = add i64 %6, 127
  %8 = udiv i64 %7, 255
  %9 = sub i64 %3, %8
  %10 = zext i32 %1 to i64
  %11 = add i64 %9, %10
  %12 = trunc i64 %11 to i32
  ret i32 %12
}

attributes #0 = { noinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2, !3, !4}
!llvm.ident = !{!5}

!0 = !{i32 1, !\"wchar_size\", i32 4}
!1 = !{i32 7, !\"PIC Level\", i32 2}
!2 = !{i32 7, !\"PIE Level\", i32 2}
!3 = !{i32 7, !\"uwtable\", i32 1}
!4 = !{i32 7, !\"frame-pointer\", i32 2}
!5 = !{!\"Ubuntu clang version 14.0.0-1ubuntu1.1\"}
"

namespace BenchProofs.B1.Libass261

section
variable [Who]

def zx (a : BitVec 32) : BitVec 64 := a.setWidth 64

/-- The result of the fixed `mult_alpha`. -/
def fixedResult (a b : BitVec 32) : BitVec 32 :=
  (zx a - (zx a * zx b + 127#64).udiv 255#64 + zx b).setWidth 32

def args (a b : BitVec 32) : List Val := [.int 32 (.val a), .int 32 (.val b)]

/-- The state inside the call from `s₀`, the innermost frame owning no block. -/
abbrev InK (s₀ s : St) : Prop := InCall s₀ s ∧ TopFrameEmpty s.mem

end

section
variable {w : Who}

/-- **The fixed body, keeping the caller's state**: from inside the call from `s₀`, it returns
`fixedResult a b` and gives the caller its state back. -/
theorem fixed_body_kept (s₀ : St) (mdl : Module) (g : FnId) (a b : BitVec 32)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g fixed.f0) (0, (args a b).toArray))
      (fun _ s _ r => InK s₀ s ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (fixedResult a b))) ∧ St.Kept s₀ s) ∧
        MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_one ?_
  simp only [args]
  llvm_lvcgen [fixedResult, zx] specs [ltripleL_popFrame_keptU s₀ (InK s₀) (fun _ h => h)]

/-- **The call contract over owned memory**, in any containing module: from a caller state `s₀`
where `g` is not active, the call returns `fixedResult a b` and gives the caller its state back
(`St.Kept s₀`); any owned memory passes it. -/
theorem fixed_spec_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (a b : BitVec 32) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args a b, tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active) ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (fixedResult a b))) ∧ St.Kept s₀ s) ∧
        MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_unrooted (cfg := {}) hg rfl rfl (A := fun s => s = s₀ ∧ g ∉ s.active)
    (fun _ hs => ⟨NorecOK.of_not_mem hs.2, .cons (Or.inl rfl) (.cons (Or.inl rfl) (.nil _ _)),
      trivial⟩)
    fun _ ⟨hs, _⟩ => by subst hs; exact fixed_body_kept _ mdl g a b _

/-- `mult_alpha(0, b) = b`. -/
theorem fixedResult_zero (b : BitVec 32) : fixedResult 0 b = b := by
  simp only [fixedResult, zx]
  bv_decide

/-- **The case's identity property over owned memory**, the caller's state given back. -/
theorem fixed_property_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (b : BitVec 32) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args 0 b, tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active) ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val b)) ∧ St.Kept s₀ s) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  have := fixed_spec_local (w := w) mdl g hg 0 b tys s₀
  rwa [fixedResult_zero] at this

/-- Total correctness in any containing module, provided the callee is not active and the memory
is well formed. The body needs no memory-access assumptions, and unrelated `norecurse` functions
are allowed. `St.Kept` preserves the caller's blocks, contents, frames, activations and root flag. -/
theorem fixed_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (a b : BitVec 32) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args a b, tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (fixedResult a b))) ∧ St.Kept s₀ s; ET⦄ := by
  llvm_from_native (fixed_spec_local mdl g hg a b tys s₀)

/-- The case's identity property, with arbitrary caller context and state preservation. -/
theorem fixed_property (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (b : BitVec 32) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args 0 b, tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val b)) ∧ St.Kept s₀ s; ET⦄ := by
  llvm_from_native (fixed_property_local mdl g hg b tys s₀)

/-- A continuation-style call rule: callers retain their facts through `St.Kept` and continue at
the known result, without unfolding `mult_alpha`'s body. -/
theorem fixed_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (a b : BitVec 32) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, args a b, tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ s.mem.Wf) ⊓ fun o s _ => ∀ s' h', St.Kept s s' →
        Q (.ret (.int 32 (.val (fixedResult a b)))) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_rel_total (fun s₀ => fixed_spec mdl g hg a b tys s₀) Q EU

/-- The identity property as a call-site rule, so callers need no arithmetic lemma. -/
theorem fixed_property_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (b : BitVec 32) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, args 0#32 b, tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ s.mem.Wf) ⊓ fun o s _ => ∀ s' h', St.Kept s s' →
        Q (.ret (.int 32 (.val b))) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_rel_total (fun s₀ => fixed_property mdl g hg b tys s₀) Q EU

end

/-! ## Composition: a caller uses the identity contract twice -/

-- Parse the caller with a defined callee slot, then install the original compiled function.
ll_def callerIR "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

define i32 @mult_alpha(i32 %a, i32 %b) {
entry:
  ret i32 %b
}

define i32 @identity_twice(i32 %b) norecurse {
entry:
  %x = call i32 @mult_alpha(i32 0, i32 %b)
  %y = call i32 @mult_alpha(i32 0, i32 %x)
  ret i32 %y
}
"

section
variable [Who]

def callerMod : Module := { callerIR with funcs := #[fixed.f0, callerIR.f1] }

end

section
variable {w : Who}

theorem caller_get_fixed : callerMod.funcs[0]? = some fixed.f0 := rfl

end

section
variable [Who]

/-- The caller's facts inside its call from `s₀`: its frame owns no block, and the callee is not
active. -/
abbrev CInv (s₀ s : St) : Prop := InK s₀ s ∧ 0 ∉ s.active

end

#guard callerIR.f1.attrs.norecurse

section
variable {w : Who}

theorem CInv.kept {s₀ s s' : St} (h : CInv s₀ s) (hk : St.Kept s s') : CInv s₀ s' := by
  obtain ⟨⟨hi, fr, frs, hf, he⟩, h0⟩ := h
  exact ⟨⟨hi.kept hk, fr, frs, hk.frames.trans hf, he⟩, by rw [hk.active]; exact h0⟩

open MProp in
/-- The identity contract at a call inside the caller's block, the caller's facts kept. -/
theorem fixed_property_keep (s₀ : St) {b : BitVec 32} {tys : List Ty}
    (G : MProp BlockId (BlockId × Nat) (Option Byte) Live)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) :
    LTriple stL
      (Module.call {} callerMod ⟨.fn 0, [.int 32 (.val 0#32), .int 32 (.val b)], tys, {}⟩)
      (fun _ s _ r => CInv s₀ s ∧ (MProp.emp ∗ G) r)
      (fun v _ s _ r => v = .ret (.int 32 (.val b)) ∧ CInv s₀ s ∧ (MProp.emp ∗ G) r)
      QE DivPost.total :=
  ltripleL_call_keep (fun _ h => h.2) (fun _ _ h hk => h.kept hk)
    (fixed_property_local callerMod 0 caller_get_fixed b tys) G QE

/-- **The caller's body**: both calls by the callee's identity contract, the caller's facts kept;
the arithmetic and the callee's body are not unfolded. -/
theorem caller_body (b : BitVec 32) (s₀ : St) :
    LTriple stL (runBM (fnBody {} callerMod (Module.call {} callerMod) 1 callerIR.f1)
        (0, #[.int 32 (.val b)]))
      (fun _ s _ r => CInv s₀ s ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val b)) ∧ St.Kept s₀ s) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_one ?_
  llvm_lvcgen specs [fixed_property_keep s₀,
    ltripleL_popFrame_keptU s₀ (CInv s₀) (fun _ h => h.1)]

/-- **The caller's contract over owned memory**: from a caller state `s₀` where neither it nor
its callee is active, the call returns `b` and gives the caller its state back. -/
theorem caller_spec_local (b : BitVec 32) (s₀ : St) :
    LTriple stL (Module.call {} callerMod ⟨.fn 1, [.int 32 (.val b)], [], {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ 1 ∉ s.active ∧ 0 ∉ s.active) ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val b)) ∧ St.Kept s₀ s) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_of_body (cfg := {}) (f := 1) rfl rfl
    (A := fun s => s = s₀ ∧ 1 ∉ s.active ∧ 0 ∉ s.active)
    (fun _ hs => ⟨NorecOK.of_not_mem hs.2.1, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
    fun s₁ ⟨hs₁, _, h0⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ rfl]
      exact (caller_body b s₁).pre fun _ _ _ _ ⟨hs, he⟩ =>
        ⟨hs ▸ ⟨⟨InCall.enter .., enterSt_topFrameEmpty ..⟩, by simpa [enterSt] using h0⟩, he⟩

/-- The `norecurse` caller itself composes from any context where neither it nor its callee is
active and the memory is well formed. No module-wide `norecurse` ban is needed. -/
theorem caller_spec (b : BitVec 32) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 1 ∉ s.active ∧ 0 ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} callerMod ⟨.fn 1, [.int 32 (.val b)], [], {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val b)) ∧ St.Kept s₀ s; ET⦄ := by
  llvm_from_native (caller_spec_local b s₀)

/-! ### The native contracts apply at a concrete state

Each body inside the call from the empty state (one frame pushed), each call from the empty
state. -/

example (a b : BitVec 32) (call : CallTarget → M Ret) :
    Applies (fixed_body_kept (w := w) stEmpty fixed 0 a b call) s₁ := by
  concrete_applies

example (a b : BitVec 32) :
    Applies (fixed_spec_local (w := w) fixed 0 rfl a b [] stEmpty) stEmpty := by
  concrete_applies

example (b : BitVec 32) : Applies (caller_body (w := w) b stEmpty) (enterSt {} 1 {} stEmpty) := by
  concrete_applies

example (b : BitVec 32) : Applies (caller_spec_local (w := w) b stEmpty) stEmpty := by
  concrete_applies

end

/-! ## The buggy `mult_alpha`: `0xFF - (0xFF - a)(0xFF - b)/0xFF` in `u32` -/

end BenchProofs.B1.Libass261

-- `ll_def` declares `<name>.f<i>` without the current namespace: give the full name.
ll_def BenchProofs.B1.Libass261.buggy "; ModuleID = 'libass-pr-261__buggy.ll'
source_filename = \"libass/ass_parse.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @mult_alpha(i32 noundef %0, i32 noundef %1) #0 {
  %3 = sub i32 255, %0
  %4 = sub i32 255, %1
  %5 = mul i32 %3, %4
  %6 = udiv i32 %5, 255
  %7 = sub i32 255, %6
  ret i32 %7
}

attributes #0 = { noinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2, !3, !4}
!llvm.ident = !{!5}

!0 = !{i32 1, !\"wchar_size\", i32 4}
!1 = !{i32 7, !\"PIC Level\", i32 2}
!2 = !{i32 7, !\"PIE Level\", i32 2}
!3 = !{i32 7, !\"uwtable\", i32 1}
!4 = !{i32 7, !\"frame-pointer\", i32 2}
!5 = !{!\"Ubuntu clang version 14.0.0-1ubuntu1.1\"}
"

namespace BenchProofs.B1.Libass261

variable {w : Who}

def buggyResult (a b : BitVec 32) : BitVec 32 := 255#32 - ((255#32 - a) * (255#32 - b)).udiv 255#32

/-- The buggy body over owned memory. -/
theorem buggy_body (a b : BitVec 32) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} buggy call 0 buggy.f0) (0, (args a b).toArray))
      (fun _ s _ r => TopFrameEmpty s.mem ∧ MProp.emp r)
      (fun v _ _ _ r => v = .ret (.int 32 (.val (buggyResult a b))) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_one ?_
  simp only [args]
  llvm_lvcgen [buggyResult]

/-- The buggy call over owned memory, from a state with nothing active. -/
theorem buggy_spec_local (a b : BitVec 32) :
    LTriple stL (Module.call {} buggy ⟨.fn 0, args a b, [], {}⟩ : M Ret)
      (fun _ s _ r => s.active = [] ∧ MProp.emp r)
      (fun v _ _ _ r => v = .ret (.int 32 (.val (buggyResult a b))) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_unrooted (cfg := {}) buggy.get_f0 rfl rfl
    (fun _ hs => ⟨NorecOK.of_not_mem (by simp [hs]),
      .cons (Or.inl rfl) (.cons (Or.inl rfl) (.nil _ _)), trivial⟩)
    fun _ _ => (buggy_body a b _).pre fun _ _ _ _ ⟨⟨_, ht⟩, he⟩ => ⟨ht, he⟩

/-- **The buggy `mult_alpha`, total correctness on every input.** -/
theorem buggy_spec (a b : BitVec 32) :
    ⦃fun _ s _ => s.active = [] ∧ s.mem.Wf⦄
      Module.call {} buggy ⟨.fn 0, args a b, [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val (buggyResult a b))); ET⦄ := by
  llvm_from_native (buggy_spec_local a b)

/-- **The case's property fails for the buggy function**: `mult_alpha(0, 256)` is `4278124543`,
not `256`. -/
theorem buggy_violates_property :
    ¬ (∀ b : BitVec 32,
      ⦃fun _ s _ => s.active = []⦄ Module.call {} buggy ⟨.fn 0, args 0 b, [], {}⟩
      ⦃fun r _ _ _ => r = .ret (.int 32 (.val b)); EF⦄) := by
  intro H
  have := ltripleL_forces (A := fun s => s.active = []) stEmpty Mem.Wf.empty rfl
    (buggy_spec_local 0 256) (H 256)
  have h : buggyResult 0 256 = 4278124543 := by decide
  rw [h] at this
  simp at this

/-! ### The native contracts apply at a concrete state -/

example (a b : BitVec 32) (call : CallTarget → M Ret) :
    Applies (buggy_body (w := w) a b call) s₁ := by
  concrete_applies

example (a b : BitVec 32) : Applies (buggy_spec_local (w := w) a b) stEmpty := by
  concrete_applies

end BenchProofs.B1.Libass261
