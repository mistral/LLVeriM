-- Embeds IR compiled from Snappy (BSD 3-Clause License), one helper renamed; see THIRD-PARTY.md.
import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Own.CallUnrooted
import LLVM2Lean.IR.Own.CallBody
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.Tests.Bench.OwnTests.Concrete

/-!
# Benchmark B1, `snappy-pr-242`: `MaxCompressedLength`

`MaxCompressedLength(n) = 32 + n + n/6` wraps near `SIZE_MAX`. The fix returns
`std::numeric_limits<size_t>::max()` when `n > (SIZE_MAX - 32)/7·6`; it calls that function (a
second function of the module, `ret i64 -1`) twice.

The case's property: every input above `15811494920322472782` returns
`SIZE_MAX`, without failure.

The helper gets a relational total-correctness contract, which `MaxCompressedLength`'s blocks use
at each call site without unfolding the helper. Both contracts, the helper's and
`MaxCompressedLength`'s, preserve the state of any caller in any containing module, even one with
`norecurse` functions. Neither function may be active; the helper remains at slot 1, the target
of the compiled internal calls.

Each body is proved over owned memory, as a local triple through the lens `stL`, by `llvm_lvcgen`,
one walk per block; the call from the body by the entry rule of a function that roots no argument.
The helper's contract carries the caller's state (`St.Kept s₀`) as a pure fact of its
postcondition (`max_spec_local`); the caller's blocks use it at each call site, their own facts
kept (`max_keep`, by `ltripleL_call_keep`). The whole-state statements follow through
`IR/Own/Bridge.lean`, with `Mem.Wf` at the call (`max_spec`, and `max_call`, the helper's
whole-state call-site rule for a whole-state caller, with `Mem.Wf` in its guard); the bug theorem
from the native contract (`ltripleL_forces`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open BenchProofs.OwnTests.Concrete (Applies)

-- `ll_def` declares `<name>.f<i>` without the current namespace: give the full name.
ll_def BenchProofs.B1.Snappy242.fixed "; ModuleID = 'snappy-pr-242__fixed.ll'
source_filename = \"snappy.cc\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

; Normalized verification fixture: Clang emitted `#2 = { nounwind }` on both
; calls below. The call-site group was left out when this IR was prepared; it is
; redundant with the in-module callee's `#0 = { ... nounwind ... }` contract, and
; the probe `drivers/snappy-pr-242.callsite-nounwind.ll` shows the semantics accepts one.

$size_t_max = comdat any

; Function Attrs: mustprogress noinline nounwind uwtable
define dso_local noundef i64 @_ZN6snappy19MaxCompressedLengthEm(i64 noundef %0) #0 {
  %2 = call noundef i64 @size_t_max()
  %3 = sub i64 %2, 32
  %4 = udiv i64 %3, 7
  %5 = mul i64 %4, 6
  %6 = icmp ugt i64 %0, %5
  br i1 %6, label %7, label %9

7:                                                ; preds = %1
  %8 = call noundef i64 @size_t_max()
  br label %13

9:                                                ; preds = %1
  %10 = add i64 32, %0
  %11 = udiv i64 %0, 6
  %12 = add i64 %10, %11
  br label %13

13:                                               ; preds = %9, %7
  %.0 = phi i64 [ %8, %7 ], [ %12, %9 ]
  ret i64 %.0
}

; Function Attrs: mustprogress noinline nounwind uwtable
define weak_odr dso_local noundef i64 @size_t_max() #0 comdat align 2 {
  ret i64 -1
}

; Function Attrs: nofree nosync nounwind readnone speculatable willreturn
declare void @llvm.dbg.value(metadata, metadata, metadata) #1

attributes #0 = { mustprogress noinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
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

namespace BenchProofs.B1.Snappy242

section
variable [Who]

abbrev MAX : BitVec 64 := 18446744073709551615#64

end

/-! ### The callee `numeric_limits<size_t>::max()` -/

section
variable {w : Who}

/-- The state inside the call from `s₀`, the innermost frame owning no block. -/
abbrev InK (s₀ s : St) : Prop := InCall s₀ s ∧ TopFrameEmpty s.mem

/-- **The helper's body, keeping the caller's state**: from inside the call from `s₀`, it returns
`SIZE_MAX` and gives the caller its state back. -/
theorem max_body_kept (s₀ : St) (mdl : Module) (g : FnId) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g fixed.f1) (0, #[]))
      (fun _ s _ r => InK s₀ s ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val MAX)) ∧ St.Kept s₀ s) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_one ?_
  llvm_lvcgen specs [ltripleL_popFrame_keptU s₀ (InK s₀) (fun _ h => h)]

/-- **The helper's contract over owned memory**: from a caller state `s₀` where it is not active,
it returns `SIZE_MAX` and gives the caller its state back; any owned memory passes it. -/
theorem max_spec_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f1)
    (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [], tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active) ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val MAX)) ∧ St.Kept s₀ s) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_unrooted (cfg := {}) hg rfl rfl (A := fun s => s = s₀ ∧ g ∉ s.active)
    (fun _ hs => ⟨NorecOK.of_not_mem hs.2, .nil _ _, trivial⟩)
    fun _ ⟨hs, _⟩ => by subst hs; exact max_body_kept _ mdl g _

/-- The helper returns `SIZE_MAX`, terminating and preserving its caller's state when it
is not already active and the memory is well formed. -/
theorem max_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f1)
    (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄ Module.call {} mdl ⟨.fn g, [], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 64 (.val MAX)) ∧ St.Kept s₀ s; ET⦄ := by
  llvm_from_native (max_spec_local mdl g hg tys s₀)

/-- Callers continue with their own state facts, not merely a nonempty frame stack. -/
theorem max_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f1)
    (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, [], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ s.mem.Wf) ⊓ fun o s _ => ∀ s' h', St.Kept s s' →
        Q (.ret (.int 64 (.val MAX))) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_rel_total (fun s₀ => max_spec mdl g hg tys s₀) Q EU

end

/-! ### The caller `MaxCompressedLength` -/

section
variable [Who]

/-- The saturation cutoff `(SIZE_MAX - 32)/7·6`. -/
abbrev K : BitVec 64 := 15811494920322472782#64

def fixedResult (v : BitVec 64) : BitVec 64 :=
  if K.ult v then MAX else 32#64 + v + v.udiv 6#64

/-- State facts carried through both branches and the helper calls. -/
def Frame (s₀ s : St) : Prop :=
  (TopFrameEmpty s.mem ∧ InCall s₀ s) ∧ 1 ∉ s.active

end

section
variable {w : Who}

theorem Frame.kept {s₀ s s' : St} (h : Frame s₀ s)
    (hk : St.Kept s s') : Frame s₀ s' := by
  obtain ⟨fr, frs, hf, he⟩ := h.1.1
  exact ⟨⟨⟨fr, frs, hk.frames.trans hf, he⟩, h.1.2.kept hk⟩, by simpa only [hk.active] using h.2⟩

open MProp in
/-- The helper's contract at a call inside the caller's blocks, the caller's facts kept. -/
theorem max_keep (mdl : Module) (hmax : mdl.funcs[1]? = some fixed.f1) (s₀ : St)
    {tys : List Ty} (G : MProp BlockId (BlockId × Nat) (Option Byte) Live)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) :
    LTriple stL (Module.call {} mdl ⟨.fn 1, [], tys, {}⟩)
      (fun _ s _ r => Frame s₀ s ∧ (MProp.emp ∗ G) r)
      (fun v _ s _ r => v = .ret (.int 64 (.val MAX)) ∧ Frame s₀ s ∧ (MProp.emp ∗ G) r)
      QE DivPost.total :=
  ltripleL_call_keep (fun _ h => h.2) (fun _ _ h hk => h.kept hk)
    (max_spec_local mdl 1 hmax tys) G QE

end

section
variable [Who]

/-- Label 1 is block `%9` (no saturation), label 2 is block `%7`, label 3 the join; no owned
memory. -/
def cut (s₀ : St) (v : BitVec 64) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.int 64 (.val v)] ∧ Frame s₀ s ∧ MProp.emp r
  | (1, ρ), _, s, _, r => (∃ a b c d e, ρ = #[.int 64 (.val v), a, b, c, d, e]) ∧
      K.ult v = false ∧ Frame s₀ s ∧ MProp.emp r
  | (2, ρ), _, s, _, r => (∃ a b c d e, ρ = #[.int 64 (.val v), a, b, c, d, e]) ∧
      K.ult v = true ∧ Frame s₀ s ∧ MProp.emp r
  | (3, ρ), _, s, _, r => (∃ a b c d e, ρ = #[.int 64 (.val v), a, b, c, d, e,
      .int 64 (.val (fixedResult v))]) ∧ Frame s₀ s ∧ MProp.emp r
  | _, _, _, _, _ => False

def μ (j : Label × Env) : Nat := 3 - j.1

end

section
variable {w : Who}

/-- **The body, keeping the caller's state**: from inside the call from `s₀` (the helper not
active), both branches and the join return `fixedResult v` and give the caller its state back;
the helper's two calls by its contract (`max_keep`), its body not unfolded. -/
theorem fixed_body_kept (s₀ : St) (mdl : Module) (g : FnId)
    (hmax : mdl.funcs[1]? = some fixed.f1) (v : BitVec 64) :
    LTriple stL (runBM (fnBody {} mdl (Module.call {} mdl) g fixed.f0) (0, #[.int 64 (.val v)]))
      (fun _ s _ r => Frame s₀ s ∧ MProp.emp r)
      (fun r _ s _ rs => (r = .ret (.int 64 (.val (fixedResult v))) ∧ St.Kept s₀ s) ∧
        MProp.emp rs)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cut s₀ v) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨ht, he⟩ => ⟨rfl, ht, he⟩
  match l with
  | 0 =>
    llvm_lvcgen [cut, hmax] specs [max_keep mdl hmax s₀]
    vcs_eq 3
    all_goals simp_all [directOK, μ]
    all_goals decide
  | 1 =>
    llvm_lvcgen [cut]
    vcs_eq 2
    all_goals simp_all [μ, fixedResult]
  | 2 =>
    llvm_lvcgen [cut, hmax] specs [max_keep mdl hmax s₀]
    vcs_eq 3
    all_goals simp_all [directOK, μ, fixedResult]
    all_goals decide
  | 3 =>
    llvm_lvcgen [cut] specs [ltripleL_popFrame_keptU s₀ (Frame s₀) (fun _ h => ⟨h.1.2, h.1.1⟩)]
  | _ + 4 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **The call contract over owned memory**, in any containing module with the helper at slot 1:
from a caller state `s₀` where neither the callee nor the helper is active, the call returns
`fixedResult v` and gives the caller its state back; any owned memory passes it. -/
theorem fixed_spec_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (hmax : mdl.funcs[1]? = some fixed.f1) (v : BitVec 64) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.int 64 (.val v)], tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ 1 ∉ s.active) ∧ MProp.emp r)
      (fun r _ s _ rs => (r = .ret (.int 64 (.val (fixedResult v))) ∧ St.Kept s₀ s) ∧
        MProp.emp rs)
      (fun _ _ _ _ => False) DivPost.total := by
  have hg1 : g ≠ 1 := by
    intro he
    subst g
    have hf : fixed.f0 = fixed.f1 := Option.some.inj (hg.symm.trans hmax)
    have ht := congrArg (·.ty.params) hf
    contradiction
  exact ltripleL_call_of_body (cfg := {}) hg rfl
    (A := fun s => s = s₀ ∧ g ∉ s.active ∧ 1 ∉ s.active)
    (fun _ hs => ⟨NorecOK.of_not_mem hs.2.1, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
    fun s₁ ⟨hs₁, _, h1⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ rfl]
      exact (fixed_body_kept s₁ mdl g hmax v).pre fun _ _ _ _ ⟨hs, he⟩ =>
        ⟨hs ▸ ⟨⟨enterSt_topFrameEmpty .., InCall.enter ..⟩,
          by simpa [enterSt, Ne.symm hg1] using h1⟩, he⟩

/-- Total correctness in any containing module, preserving arbitrary caller state. The helper
stays at slot 1 because that ID is embedded in the compiled body's internal calls. Neither
the callee nor the helper may be active, and the memory is well formed; unrelated `norecurse`
functions are allowed. -/
theorem fixed_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (hmax : mdl.funcs[1]? = some fixed.f1)
    (v : BitVec 64) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ 1 ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, [.int 64 (.val v)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 64 (.val (fixedResult v))) ∧ St.Kept s₀ s; ET⦄ := by
  llvm_from_native (fixed_spec_local mdl g hg hmax v tys s₀)

/-- Above the cutoff, no UB, termination, `SIZE_MAX`, and the caller's state kept. -/
theorem fixed_property (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (hmax : mdl.funcs[1]? = some fixed.f1)
    (v : BitVec 64) (hv : 15811494920322472782 < v.toNat) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ 1 ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, [.int 64 (.val v)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 64 (.val 18446744073709551615#64)) ∧ St.Kept s₀ s; ET⦄ := by
  have hK : K.ult v = true := by simp [BitVec.ult, hv]
  have hr : fixedResult v = MAX := by simp [fixedResult, hK]
  have := fixed_spec (w := w) mdl g hg hmax v tys s₀
  rw [hr] at this
  exact this

/-- The full result contract as a relational call-site rule. -/
theorem fixed_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (hmax : mdl.funcs[1]? = some fixed.f1)
    (v : BitVec 64) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, [.int 64 (.val v)], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ 1 ∉ s.active ∧ s.mem.Wf) ⊓ fun o s _ => ∀ s' h', St.Kept s s' →
        Q (.ret (.int 64 (.val (fixedResult v)))) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_rel_total (fun s₀ => fixed_spec mdl g hg hmax v tys s₀) Q EU

/-- The saturation property as a call-site rule, without arithmetic at the call site. -/
theorem fixed_property_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (hmax : mdl.funcs[1]? = some fixed.f1)
    (v : BitVec 64) (hv : 15811494920322472782 < v.toNat) (tys : List Ty)
    (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, [.int 64 (.val v)], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ 1 ∉ s.active ∧ s.mem.Wf) ⊓ fun o s _ => ∀ s' h', St.Kept s s' →
        Q (.ret (.int 64 (.val MAX))) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_rel_total (fun s₀ => fixed_property mdl g hg hmax v hv tys s₀) Q EU

end

/-! ## A call-site rule in a nonempty caller context -/

section
variable [Who]

/-- A containing module with the main function also installed at a different ID. The helper's
slot stays unchanged, as required by the internal calls. The caller at slot 0 is
`norecurse`, demonstrating that the module-wide restriction is gone. -/
def containingMod : Module := { fixed with funcs := #[{ fixed.f0 with attrs := { fixed.f0.attrs with norecurse := true } },
    fixed.f1, fixed.f0] }

end

section
variable {w : Who}

/-- The call-site rule works inside an active caller, with arbitrary memory contents, given
`Mem.Wf`, and preserves that caller's nonempty frame stack and activation. -/
example (mem : Mem) (hw : mem.Wf) (v : BitVec 64) (hv : 15811494920322472782 < v.toNat) :
    ⦃fun _ s _ => s = enterSt {} 0 {} { mem := mem }⦄
      Module.call {} containingMod ⟨.fn 2, [.int 64 (.val v)], [.int 64], {}⟩
    ⦃fun r _ s _ => r = .ret (.int 64 (.val MAX)) ∧ s.mem.contents = mem.contents ∧
      s.active = [0] ∧ s.mem.frames = { usedAt := mem.used } :: mem.frames; ET⦄ := by
  refine ⟨fun o s h hs => ?_⟩
  subst hs
  apply (fixed_property_call containingMod 2 rfl rfl v hv [.int 64] _ _).le_wp o _ h
  simp only [meet_apply_3]
  refine ⟨⟨?_, ?_, Mem.Wf.pushFrameB hw (pushFrameB_of_room trivial)⟩, ?_⟩
  · simp [enterSt_active]
  · simp [enterSt_active]
  · intro s' h' hk
    exact ⟨True.intro, hk.contents, hk.active, hk.frames⟩

end

/-! ## The buggy `MaxCompressedLength`: `32 + n + n/6`, no saturation -/

end BenchProofs.B1.Snappy242

-- `ll_def` declares `<name>.f<i>` without the current namespace: give the full name.
ll_def BenchProofs.B1.Snappy242.buggy "; ModuleID = 'snappy-pr-242__buggy.ll'
source_filename = \"snappy.cc\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

; Function Attrs: mustprogress noinline nounwind uwtable
define dso_local noundef i64 @_ZN6snappy19MaxCompressedLengthEm(i64 noundef %0) #0 {
  %2 = add i64 32, %0
  %3 = udiv i64 %0, 6
  %4 = add i64 %2, %3
  ret i64 %4
}

; Function Attrs: nofree nosync nounwind readnone speculatable willreturn
declare void @llvm.dbg.value(metadata, metadata, metadata) #1

attributes #0 = { mustprogress noinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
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

namespace BenchProofs.B1.Snappy242

variable {w : Who}

def buggyResult (v : BitVec 64) : BitVec 64 := 32#64 + v + v.udiv 6#64

/-- The buggy body over owned memory. -/
theorem buggy_body (v : BitVec 64) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} buggy call 0 buggy.f0) (0, #[.int 64 (.val v)]))
      (fun _ s _ r => TopFrameEmpty s.mem ∧ MProp.emp r)
      (fun r _ _ _ rs => r = .ret (.int 64 (.val (buggyResult v))) ∧ MProp.emp rs)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_one ?_
  llvm_lvcgen [buggyResult]

/-- The buggy call over owned memory, from a state with nothing active. -/
theorem buggy_spec_local (v : BitVec 64) :
    LTriple stL (Module.call {} buggy ⟨.fn 0, [.int 64 (.val v)], [], {}⟩ : M Ret)
      (fun _ s _ r => s.active = [] ∧ MProp.emp r)
      (fun r _ _ _ rs => r = .ret (.int 64 (.val (buggyResult v))) ∧ MProp.emp rs)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_unrooted (cfg := {}) buggy.get_f0 rfl rfl
    (fun _ hs => ⟨NorecOK.of_not_mem (by simp [hs]), .cons (Or.inl rfl) (.nil _ _), trivial⟩)
    fun _ _ => (buggy_body v _).pre fun _ _ _ _ ⟨⟨_, ht⟩, he⟩ => ⟨ht, he⟩

/-- **The buggy `MaxCompressedLength`, total correctness on every input.** -/
theorem buggy_spec (v : BitVec 64) :
    ⦃fun _ s _ => s.active = [] ∧ s.mem.Wf⦄
      Module.call {} buggy ⟨.fn 0, [.int 64 (.val v)], [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 64 (.val (buggyResult v))); ET⦄ := by
  llvm_from_native (buggy_spec_local v)

/-- **The case's property fails for the buggy function**: `n = SIZE_MAX` gives
`3074457345618258633`, not `SIZE_MAX`. -/
theorem buggy_violates_property :
    ¬ (∀ v : BitVec 64, 15811494920322472782 < v.toNat →
      ⦃fun _ s _ => s.active = []⦄ Module.call {} buggy ⟨.fn 0, [.int 64 (.val v)], [], {}⟩
      ⦃fun r _ _ _ => r = .ret (.int 64 (.val 18446744073709551615#64)); EF⦄) := by
  intro H
  have := ltripleL_forces (A := fun s => s.active = []) stEmpty Mem.Wf.empty rfl
    (buggy_spec_local MAX) (H MAX (by decide))
  have h : buggyResult MAX = 3074457345618258633#64 := by decide
  rw [h] at this
  simp at this

/-! ### The native contracts apply at a concrete state

Each body inside the call from the empty state (one frame pushed), each call from the empty
state, in the compiled module itself. -/

example : Applies (max_body_kept (w := w) stEmpty fixed 1 (fun _ => default))
    (enterSt {} 1 {} stEmpty) := by
  concrete_applies

example : Applies (max_spec_local (w := w) fixed 1 rfl [] stEmpty) stEmpty := by
  concrete_applies

example (v : BitVec 64) :
    Applies (fixed_body_kept (w := w) stEmpty fixed 0 rfl v) s₁ := fun _ _ =>
  ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ he => ⟨⟨⟨enterSt_topFrameEmpty .., InCall.enter ..⟩,
      by simp [s₁, enterSt]⟩, he⟩) (own_emp _)⟩

example (v : BitVec 64) :
    Applies (fixed_spec_local (w := w) fixed 0 rfl rfl v [] stEmpty) stEmpty := by
  concrete_applies

example (v : BitVec 64) (call : CallTarget → M Ret) :
    Applies (buggy_body (w := w) v call) s₁ := by
  concrete_applies

example (v : BitVec 64) : Applies (buggy_spec_local (w := w) v) stEmpty := by
  concrete_applies

end BenchProofs.B1.Snappy242
