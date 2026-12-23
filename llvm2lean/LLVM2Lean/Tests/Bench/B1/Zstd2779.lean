-- Embeds IR compiled from Zstandard (BSD 3-Clause License); see THIRD-PARTY.md.
import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Own.CallUnrooted
import LLVM2Lean.IR.Own.Force
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.Tests.Bench.OwnTests.Concrete

/-!
# Benchmark B1, `zstd-pr-2779`: `FSE_NCountWriteBound`

The buggy bound `((v+1)·t >> 3) + 3` omits the 4 initial and 2 extra header bits; the fix computes
`((v+1)·t + 4 + 2)/8 + 1 + 2`. Both return `512` for `v = 0`.

The case's property: for `t = 1` and `0 < v < 100000`, the result is
`(v + 7)/8 + 3`, without failure.

Each body is proved over owned memory (`LTriple stL`), block by block with `llvm_lvcgen`, owning
nothing: the fixed body inside the call from a caller state `s₀`, giving it back (`St.Kept s₀`) at
the `ret` (`ltripleL_popFrame_keptU`). The call contracts follow by the native entry rule
(`ltripleL_call_of_unrooted_body`), and the whole-state statements from them with `Mem.Wf` at the
call (`llvm_from_native`, `IR/Own/Bridge.lean`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open BenchProofs.OwnTests.Concrete (Applies)

-- `ll_def` declares `<name>.f<i>` without the current namespace: give the full name.
ll_def BenchProofs.B1.Zstd2779.fixed "; ModuleID = 'zstd-pr-2779__fixed.ll'
source_filename = \"lib/compress/fse_compress.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

; Function Attrs: noinline nounwind uwtable
define dso_local i64 @FSE_NCountWriteBound(i32 noundef %0, i32 noundef %1) #0 {
  %3 = add i32 %0, 1
  %4 = mul i32 %3, %1
  %5 = add i32 %4, 4
  %6 = add i32 %5, 2
  %7 = udiv i32 %6, 8
  %8 = add i32 %7, 1
  %9 = add i32 %8, 2
  %10 = zext i32 %9 to i64
  %11 = icmp ne i32 %0, 0
  br i1 %11, label %12, label %13

12:                                               ; preds = %2
  br label %14

13:                                               ; preds = %2
  br label %14

14:                                               ; preds = %13, %12
  %15 = phi i64 [ %10, %12 ], [ 512, %13 ]
  ret i64 %15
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

namespace BenchProofs.B1.Zstd2779

section
variable [Who]

/-- The bound computed in the entry block (`%10`). -/
def R (v t : BitVec 32) : BitVec 64 :=
  (((v + 1#32) * t + 4#32 + 2#32).udiv 8#32 + 1#32 + 2#32).setWidth 64

/-- The result of the fixed function: `512` for `v = 0`. -/
def fixedResult (v t : BitVec 32) : BitVec 64 := if v = 0#32 then 512#64 else R v t

def args (v t : BitVec 32) : List Val := [.int 32 (.val v), .int 32 (.val t)]

/-- The cut map inside the call from `s₀`, owning nothing; the entry block's nine values are free
except `%10`, the bound. Label 1 is block `%13` (`v = 0`), label 2 is block `%12`. -/
def cut (s₀ : St) (v t : BitVec 32) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = (args v t).toArray ∧ (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧
      MProp.emp r
  | (1, ρ), _, s, _, r => (∃ a b c d e f g h i, ρ = #[.int 32 (.val v), .int 32 (.val t), a, b, c,
      d, e, f, g, h, i]) ∧ v = 0#32 ∧ (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp r
  | (2, ρ), _, s, _, r => (∃ a b c d e f g i, ρ = #[.int 32 (.val v), .int 32 (.val t), a, b, c, d,
      e, f, g, .int 64 (.val (R v t)), i]) ∧ v ≠ 0#32 ∧ (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧
      MProp.emp r
  | (3, ρ), _, s, _, r => (∃ a b c d e f g h i, ρ = #[.int 32 (.val v), .int 32 (.val t), a, b, c,
      d, e, f, g, h, i, .int 64 (.val (fixedResult v t))]) ∧ (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧
      MProp.emp r
  | _, _, _, _, _ => False

def μ (j : Label × Env) : Nat := 3 - j.1

end

section
variable {w : Who}

/-- **The fixed body over owned memory**, inside the call from `s₀`: it returns the bound and
gives the caller its state back (`St.Kept s₀`); no UB, termination. -/
theorem fixed_body (s₀ : St) (mdl : Module) (g : FnId) (v t : BitVec 32)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g fixed.f0) (0, (args v t).toArray))
      (fun _ s _ r => (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp r)
      (fun x _ s _ r => (x = .ret (.int 64 (.val (fixedResult v t))) ∧ St.Kept s₀ s) ∧
        MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cut s₀ v t) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hs, he⟩ => ⟨rfl, hs, he⟩
  match l with
  | 0 =>
    llvm_lvcgen [cut, μ, R, args]
    vcs_eq 0
  | 1 =>
    llvm_lvcgen [cut, μ, fixedResult]
    vcs_eq 0
  | 2 =>
    llvm_lvcgen [cut, μ, fixedResult]
    vcs_eq 1
    llvm_simp
  | 3 =>
    llvm_lvcgen [cut] specs [ltripleL_popFrame_keptU s₀
      (fun s => InCall s₀ s ∧ TopFrameEmpty s.mem) (fun _ h => h)]
    vcs_eq 0
  | _ + 4 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **The fixed function's contract over owned memory**, in any containing module: from a caller
state `s₀` where `g` is not active, the call returns the bound and gives the caller its state back
(`St.Kept s₀`); any owned memory passes it. -/
theorem fixed_spec_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (v t : BitVec 32) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args v t, tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active) ∧ MProp.emp r)
      (fun x _ s _ r => (x = .ret (.int 64 (.val (fixedResult v t))) ∧ St.Kept s₀ s) ∧
        MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_of_unrooted_body hg rfl rfl (fun _ => .cons (Or.inl rfl) (.cons (Or.inl rfl)
    (.nil _ _))) (fun _ h => h.2) fun s₁ ⟨hs, _⟩ => by subst hs; exact fixed_body s₁ mdl g v t _

/-- Total correctness in any containing module, preserving the caller's state when the
callee is not active, from a well-formed memory (`fixed_spec_local`). Unrelated `norecurse`
functions are allowed. -/
theorem fixed_spec (mdl : Module) (fnid : FnId)
    (hg : mdl.funcs[fnid]? = some fixed.f0)
    (v t : BitVec 32) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ fnid ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn fnid, args v t, tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 64 (.val (fixedResult v t))) ∧ St.Kept s₀ s; ET⦄ := by
  llvm_from_native (fixed_spec_local mdl fnid hg v t tys s₀)

/-- The bound at `t = 1`, for `0 < v < 100000`, is `(v + 7)/8 + 3`. -/
theorem fixedResult_t1 (v : BitVec 32) (h0 : 0 < v.toNat) (h1 : v.toNat < 100000) :
    fixedResult v 1#32 = BitVec.ofNat 64 ((v.toNat + 7) / 8 + 3) := by
  have hv : v ≠ 0#32 := by intro h; subst h; simp at h0
  simp only [fixedResult, hv, ite_false, R, BitVec.udiv_eq, BitVec.mul_one]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_udiv, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]
  omega

/-- **The case's property** (fixed): for `t = 1` and `0 < v < 100000`, from a well-formed memory,
no UB, termination, and the result `(v + 7)/8 + 3`. -/
theorem fixed_property (mdl : Module) (g : FnId)
    (hg : mdl.funcs[g]? = some fixed.f0)
    (v : BitVec 32) (h0 : 0 < v.toNat) (h1 : v.toNat < 100000)
    (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args v 1#32, tys, {}⟩
    ⦃fun r _ s _ =>
      r = .ret (.int 64 (.val (BitVec.ofNat 64 ((v.toNat + 7) / 8 + 3)))) ∧ St.Kept s₀ s; ET⦄ := by
  have := fixed_spec (w := w) mdl g hg v 1#32 tys s₀
  rw [fixedResult_t1 v h0 h1] at this
  exact this

/-- The full contract at a call site, without unfolding the callee. -/
theorem fixed_call (mdl : Module) (g : FnId)
    (hg : mdl.funcs[g]? = some fixed.f0)
    (v t : BitVec 32) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, args v t, tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ s.mem.Wf) ⊓ fun o s _ => ∀ s' h', St.Kept s s' →
        Q (.ret (.int 64 (.val (fixedResult v t)))) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_rel_total (fun s₀ => fixed_spec mdl g hg v t tys s₀) Q EU

/-- The case's property at a call site, preserving the caller's state. -/
theorem fixed_property_call (mdl : Module) (g : FnId)
    (hg : mdl.funcs[g]? = some fixed.f0)
    (v : BitVec 32) (h0 : 0 < v.toNat) (h1 : v.toNat < 100000)
    (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, args v 1#32, tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ s.mem.Wf) ⊓ fun o s _ => ∀ s' h', St.Kept s s' →
        Q (.ret (.int 64 (.val (BitVec.ofNat 64 ((v.toNat + 7) / 8 + 3))))) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_rel_total (fun s₀ => fixed_property mdl g hg v h0 h1 tys s₀) Q EU

/-- A relocated callee preserves arbitrary well-formed contents and the already-active caller at
slot 0. -/
example (mem : Mem) (hw : mem.Wf) (v : BitVec 32) (h0 : 0 < v.toNat) (h1 : v.toNat < 100000) :
    ⦃fun _ s _ => s = enterSt {} 0 {} { mem := mem }⦄
      Module.call {} { fixed with funcs := #[{ fixed.f0 with attrs := { fixed.f0.attrs with norecurse := true } }, fixed.f0] }
        ⟨.fn 1, args v 1#32, [.int 64], {}⟩
    ⦃fun r _ s _ => r = .ret (.int 64 (.val (BitVec.ofNat 64 ((v.toNat + 7) / 8 + 3)))) ∧
      s.mem.contents = mem.contents ∧ s.active = [0]; ET⦄ := by
  refine ⟨fun o s hist hs => ?_⟩
  subst hs
  apply (fixed_property_call { fixed with funcs := #[{ fixed.f0 with attrs := { fixed.f0.attrs with norecurse := true } }, fixed.f0] }
    1 rfl v h0 h1 [.int 64] _ _).le_wp o _ hist
  simp only [meet_apply_3]
  refine ⟨⟨?_, Mem.Wf.pushFrameB hw (pushFrameB_of_room trivial)⟩, ?_⟩
  · simp [enterSt]
  · intro s' h' hk
    exact ⟨True.intro, hk.contents, hk.active⟩

end

/-! ## The buggy `FSE_NCountWriteBound`: `((v+1)·t >> 3) + 3` -/

end BenchProofs.B1.Zstd2779

-- `ll_def` declares `<name>.f<i>` without the current namespace: give the full name.
ll_def BenchProofs.B1.Zstd2779.buggy "; ModuleID = 'zstd-pr-2779__buggy.ll'
source_filename = \"lib/compress/fse_compress.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

; Function Attrs: noinline nounwind uwtable
define dso_local i64 @FSE_NCountWriteBound(i32 noundef %0, i32 noundef %1) #0 {
  %3 = add i32 %0, 1
  %4 = mul i32 %3, %1
  %5 = lshr i32 %4, 3
  %6 = add i32 %5, 3
  %7 = zext i32 %6 to i64
  %8 = icmp ne i32 %0, 0
  br i1 %8, label %9, label %10

9:                                                ; preds = %2
  br label %11

10:                                               ; preds = %2
  br label %11

11:                                               ; preds = %10, %9
  %12 = phi i64 [ %7, %9 ], [ 512, %10 ]
  ret i64 %12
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

namespace BenchProofs.B1.Zstd2779

section
variable [Who]

/-- The buggy bound (`%7`). -/
def RB (v t : BitVec 32) : BitVec 64 := ((((v + 1#32) * t) >>> 3) + 3#32).setWidth 64

def buggyResult (v t : BitVec 32) : BitVec 64 := if v = 0#32 then 512#64 else RB v t

/-- Label 1 is block `%10` (`v = 0`), label 2 is block `%9`; the entry block has six values; the
innermost frame owns no block, nothing owned. -/
def cutB (v t : BitVec 32) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = (args v t).toArray ∧ TopFrameEmpty s.mem ∧ MProp.emp r
  | (1, ρ), _, s, _, r => (∃ a b c d e f, ρ = #[.int 32 (.val v), .int 32 (.val t), a, b, c, d, e,
      f]) ∧ v = 0#32 ∧ TopFrameEmpty s.mem ∧ MProp.emp r
  | (2, ρ), _, s, _, r => (∃ a b c d f, ρ = #[.int 32 (.val v), .int 32 (.val t), a, b, c, d,
      .int 64 (.val (RB v t)), f]) ∧ v ≠ 0#32 ∧ TopFrameEmpty s.mem ∧ MProp.emp r
  | (3, ρ), _, s, _, r => (∃ a b c d e f, ρ = #[.int 32 (.val v), .int 32 (.val t), a, b, c, d, e,
      f, .int 64 (.val (buggyResult v t))]) ∧ TopFrameEmpty s.mem ∧ MProp.emp r
  | _, _, _, _, _ => False

end

section
variable {w : Who}

/-- **The buggy body over owned memory**, total correctness on every input: from a frame stack
whose innermost frame owns no block, it returns the buggy bound. -/
theorem buggy_body (v t : BitVec 32) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} buggy call 0 buggy.f0) (0, (args v t).toArray))
      (fun _ s _ r => TopFrameEmpty s.mem ∧ MProp.emp r)
      (fun x _ _ _ r => x = .ret (.int 64 (.val (buggyResult v t))) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cutB v t) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨ht, he⟩ => ⟨rfl, ht, he⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutB, μ, RB, args]
    vcs_eq 0
  | 1 =>
    llvm_lvcgen [cutB, μ, buggyResult]
    vcs_eq 0
  | 2 =>
    llvm_lvcgen [cutB, μ, buggyResult]
    vcs_eq 1
    llvm_simp
  | 3 =>
    llvm_lvcgen [cutB]
    vcs_eq 0
  | _ + 4 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **The buggy function's contract over owned memory**, from a state with nothing active. -/
theorem buggy_spec_local (v t : BitVec 32) :
    LTriple stL (Module.call {} buggy ⟨.fn 0, args v t, [], {}⟩ : M Ret)
      (fun _ s _ r => s.active = [] ∧ MProp.emp r)
      (fun x _ _ _ r => x = .ret (.int 64 (.val (buggyResult v t))) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_of_unrooted_body buggy.get_f0 rfl rfl (fun _ => .cons (Or.inl rfl)
    (.cons (Or.inl rfl) (.nil _ _))) (fun _ h => by simp [h]) fun _ _ =>
    (buggy_body v t _).pre fun _ _ _ _ ⟨⟨_, ht⟩, he⟩ => ⟨ht, he⟩

/-- **The buggy `FSE_NCountWriteBound`, total correctness on every input**, from a well-formed
memory (`buggy_spec_local`). -/
theorem buggy_spec (v t : BitVec 32) :
    ⦃fun _ s _ => s.active = [] ∧ s.mem.Wf⦄
      Module.call {} buggy ⟨.fn 0, args v t, [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 64 (.val (buggyResult v t))); ET⦄ := by
  llvm_from_native (buggy_spec_local v t)

/-- **The case's property fails for the buggy function**: `(v, t) = (1, 1)` gives `3`, not
`(1 + 7)/8 + 3 = 4`. -/
theorem buggy_violates_property :
    ¬ (∀ v : BitVec 32, 0 < v.toNat → v.toNat < 100000 →
      ⦃fun _ s _ => s.active = []⦄ Module.call {} buggy ⟨.fn 0, args v 1#32, [], {}⟩
      ⦃fun r _ _ _ => r = .ret (.int 64 (.val (BitVec.ofNat 64 ((v.toNat + 7) / 8 + 3)))); EF⦄) := by
  intro H
  have := ltripleL_forces (A := fun s => s.active = []) stEmpty Mem.Wf.empty rfl
    (buggy_spec_local 1#32 1#32) (H 1#32 (by decide) (by decide))
  have h : buggyResult 1#32 1#32 = 3#64 := by decide
  rw [h] at this
  simp at this

/-! ### The contracts at a concrete state

Each native contract's precondition holds at a concrete state with a well-formed memory
(`Applies`): the empty state, or the state entering function 0 from it; and so does each
whole-state statement's, `Mem.Wf` included. -/

theorem fixed_body_applies (v t : BitVec 32) (call : CallTarget → M Ret) :
    Applies (fixed_body (w := w) stEmpty fixed 0 v t call) (enterSt {} 0 {} stEmpty) := by
  concrete_applies

theorem fixed_spec_local_applies (v t : BitVec 32) :
    Applies (fixed_spec_local (w := w) fixed 0 rfl v t [] stEmpty) stEmpty := by
  concrete_applies

theorem buggy_body_applies (v t : BitVec 32) (call : CallTarget → M Ret) :
    Applies (buggy_body (w := w) v t call) (enterSt {} 0 {} stEmpty) := by
  concrete_applies

theorem buggy_spec_local_applies (v t : BitVec 32) :
    Applies (buggy_spec_local (w := w) v t) stEmpty := by
  concrete_applies

example : wp (Module.call {} fixed ⟨.fn 0, args 1#32 1#32, [], {}⟩ : M Ret)
    (fun r _ s _ => r = .ret (.int 64 (.val 4#64)) ∧ St.Kept stEmpty s) ET Orc.zero stEmpty [] :=
  (fixed_property fixed 0 rfl 1#32 (by decide) (by decide) [] _).le_wp Orc.zero stEmpty []
    ⟨rfl, List.not_mem_nil, Mem.Wf.empty⟩

example : wp (Module.call {} buggy ⟨.fn 0, args 1#32 1#32, [], {}⟩ : M Ret)
    (fun r _ _ _ => r = .ret (.int 64 (.val (buggyResult 1#32 1#32)))) ET Orc.zero stEmpty [] :=
  (buggy_spec 1#32 1#32).le_wp Orc.zero stEmpty [] ⟨rfl, Mem.Wf.empty⟩

end

end BenchProofs.B1.Zstd2779
