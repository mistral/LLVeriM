-- Embeds IR compiled from aait_se_demo (MIT License); see THIRD-PARTY.md.
import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Own.CallOfBody
import LLVM2Lean.IR.Own.Force
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.IR.CallKept.Heap

/-!
# Benchmark B1, `aait-se-demo-pr-13`: `modulo_multiply`

`modulo_multiply(a, b, m)` should return `(a·b) % m`; the buggy version divides by `m + 1`.

The case's property: when `a·b` does not overflow (`smulOverflow`), `m ≠ 0` and
`a·b / m` does not overflow (`sdivOverflow`), the result is `(a·b) srem m`, without failure.

**Proof, over owned memory** (local triples through the lens `stL`, no whole-state proof
underneath): each body by `llvm_lvcgen` (one cut map, one block), the call from the body by the
native entry rule (`ltripleL_call_of_body`), the bug theorems from the native contracts
(`ltripleL_forces`, `ltripleL_refutes`). The caller's owned memory is framed by the local triple
itself; the rest of the caller's state that `St.Kept` gives is a pure fact of the contract's
postcondition (`fixed_property_kept`), of which `fixed_property_local` forgets it.

The call rule and the frame rule do not give `St.Kept` by themselves: the call rule gives the
frames and the stack usage (`Module.call_rule`, `CallKept`), but a call may allocate (a new block in
`blocks` and `contents`) and nothing global says it restores the activations, the active functions
and the root flag. So the native contract carries `St.Kept s₀` as a pure fact, and the whole-state
statements (`fixed_property`, `fixed_property_call`, `buggy_spec`, `buggy_ub`) follow with one more
hypothesis, `Mem.Wf` at the call (`llvm_from_native`, `IR/Own/Bridge.lean`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

-- `ll_def` declares `<name>.f<i>` without the current namespace: give the full name.
ll_def BenchProofs.B1.Aait13.fixed "; ModuleID = 'aait-se-demo-pr-13__fixed.ll'
source_filename = \"modulo_lib.cc\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

; Function Attrs: mustprogress noinline nounwind uwtable
define dso_local noundef i32 @_Z15modulo_multiplyiii(i32 noundef %0, i32 noundef %1, i32 noundef %2) #0 {
  %4 = mul nsw i32 %0, %1
  %5 = srem i32 %4, %2
  ret i32 %5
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

namespace BenchProofs.B1.Aait13

section
variable [Who]

def args (a b m : BitVec 32) : List Val := [.int 32 (.val a), .int 32 (.val b), .int 32 (.val m)]

def μ (j : Label × Env) : Nat := 1 - j.1

/-- The case's precondition: the multiplication and the remainder are defined. -/
def Pre (a b m : BitVec 32) : Prop :=
  a.smulOverflow b = false ∧ m ≠ 0 ∧ (a * b).sdivOverflow m = false

/-- The cut map: block 0 from the entry, the innermost frame owning no block, no owned memory. -/
def cutL (ρ₀ : Env) : Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = ρ₀ ∧ TopFrameEmpty s.mem ∧ MProp.emp r
  | _, _, _, _, _ => False

/-- The cut map carrying the caller's state: block 0, inside the call from `s₀`. -/
def cutK (s₀ : St) (ρ₀ : Env) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = ρ₀ ∧ (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp r
  | _, _, _, _, _ => False

end

section
variable {w : Who}

/-- `sdivOverflow` excludes exactly `INT_MIN / -1`. -/
theorem not_intMin_neg_one (x y : BitVec 32) (h : x.sdivOverflow y = false) :
    ¬ (x = BitVec.intMin 32 ∧ y = -1) := by
  rintro ⟨rfl, rfl⟩; revert h; decide

/-- **`modulo_multiply`'s body (fixed), keeping the caller's state**: from inside the call from
`s₀`, it returns `(a·b) srem m` and gives the caller its state back (`St.Kept s₀`). -/
theorem fixed_body_kept (s₀ : St) (mdl : Module) (g : FnId) (a b m : BitVec 32) (h : Pre a b m)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g fixed.f0) (0, (args a b m).toArray))
      (fun _ s _ r => (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val ((a * b).srem m))) ∧ St.Kept s₀ s) ∧
        MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := not_intMin_neg_one _ _ h3
  refine (LTriple.runBM_total (cutK s₀ (args a b m).toArray) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨ht, he⟩ => ⟨rfl, ht, he⟩
  match l with
  | 0 =>
    simp only [args]
    llvm_lvcgen [cutK] specs [ltripleL_popFrame_keptU s₀ (fun s => InCall s₀ s ∧
      TopFrameEmpty s.mem) (fun _ h => h)] using h1
    vcs_eq 2
    all_goals llvm_simp
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **The contract keeping the caller's state**, in any containing module: from a caller state
`s₀` where `g` is not active, the call returns `(a·b) srem m` and gives the caller its state back
(`St.Kept s₀`); any owned memory passes it. -/
theorem fixed_property_kept (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (a b m : BitVec 32) (h : Pre a b m) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args a b m, tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active) ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val ((a * b).srem m))) ∧ St.Kept s₀ s) ∧
        MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_of_body (cfg := {}) hg rfl (A := fun s => s = s₀ ∧ g ∉ s.active)
    (fun _ hs => ⟨NorecOK.of_not_mem hs.2,
      .cons (Or.inl rfl) (.cons (Or.inl rfl) (.cons (Or.inl rfl) (.nil _ _))), trivial⟩)
    fun s₁ ⟨hs₁, _⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ rfl]
      exact (fixed_body_kept s₁ mdl g a b m h _).pre fun _ _ _ _ ⟨hs, he⟩ =>
        ⟨hs ▸ ⟨InCall.enter .., enterSt_topFrameEmpty ..⟩, he⟩

/-- **The case's property over owned memory**, in any containing module: defined arithmetic,
termination, and any owned memory kept, when the callee is not active (`fixed_property_kept`,
the caller's state forgotten). -/
theorem fixed_property_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (a b m : BitVec 32) (h : Pre a b m) (tys : List Ty) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args a b m, tys, {}⟩ : M Ret)
      (fun _ s _ r => g ∉ s.active ∧ MProp.emp r)
      (fun v _ _ _ r => v = .ret (.int 32 (.val ((a * b).srem m))) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  (LTriple.exists (A := St) (P := fun s₀ _ s _ r => (s = s₀ ∧ g ∉ s.active) ∧ MProp.emp r)
    fun s₀ => (fixed_property_kept mdl g hg a b m h tys s₀).post
      fun _ _ _ _ _ ⟨⟨hv, _⟩, he⟩ => ⟨hv, he⟩).pre
    fun _ s _ _ ⟨hg', he⟩ => ⟨s, ⟨rfl, hg'⟩, he⟩

/-- **The contract through the heap lens**: a pool client's callee spec, with no bridge. -/
theorem fixed_property_heap (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (a b m : BitVec 32) (h : Pre a b m) (tys : List Ty) :
    LTriple heapL (Module.call {} mdl ⟨.fn g, args a b m, tys, {}⟩ : M Ret)
      (fun _ s _ r => (g ∉ s.active ∧ MProp.emp r) ∧ HJ (heapL.get s) (stackL.get s))
      (fun v _ s _ r => (v = .ret (.int 32 (.val ((a * b).srem m))) ∧ MProp.emp r) ∧
        HJ (heapL.get s) (stackL.get s))
      (fun _ s _ _ => False ∧ HJ (heapL.get s) (stackL.get s)) DivPost.total :=
  LTriple.heapL_of_stL (fixed_property_local mdl g hg a b m h tys)

/-! ### The whole-state statements, from the native contract -/

/-- **The case's property** in any containing module: defined arithmetic, termination, and
preservation of the caller's memory and execution context when the callee is not active, from a
caller state with a well-formed memory (`fixed_property_kept`). -/
theorem fixed_property (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (a b m : BitVec 32) (h : Pre a b m) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args a b m, tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val ((a * b).srem m))) ∧ St.Kept s₀ s; ET⦄ := by
  llvm_from_native fixed_property_kept mdl g hg a b m h tys

/-- Callers use the arithmetic contract without unfolding the body, keeping facts about
all state components covered by `St.Kept` (`fixed_property_kept`, in its relational form). -/
theorem fixed_property_call (mdl : Module) (g : FnId)
    (hg : mdl.funcs[g]? = some fixed.f0)
    (a b m : BitVec 32) (h : Pre a b m) (tys : List Ty)
    (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, args a b m, tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ s.mem.Wf) ⊓ fun o s _ => ∀ s' h', St.Kept s s' →
        Q (.ret (.int 32 (.val ((a * b).srem m)))) o s' h')
      Q (EU, DivPost.total) := by
  llvm_from_native fixed_property_kept mdl g hg a b m h tys

/-- A relocated callee preserves arbitrary contents, given `Mem.Wf`, and the already-active caller
at slot 0. -/
example (mem : Mem) (hw : mem.Wf) (a b m : BitVec 32) (h : Pre a b m) :
    ⦃fun _ s _ => s = enterSt {} 0 {} { mem := mem }⦄
      Module.call {} { fixed with funcs := #[{ fixed.f0 with
        attrs := { fixed.f0.attrs with norecurse := true } }, fixed.f0] }
        ⟨.fn 1, args a b m, [.int 32], {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val ((a * b).srem m))) ∧
      s.mem.contents = mem.contents ∧ s.active = [0]; ET⦄ := by
  llvm_from_native fixed_property_kept _ 1 rfl a b m h [.int 32]
  · exact Mem.Wf.pushFrameB hw (pushFrameB_of_room trivial)
  · simp [enterSt]

/-- The empty state (`BenchProofs.B1.stEmpty`) meets `fixed_property`'s precondition,
`Mem.Wf` included. -/
example (a b m : BitVec 32) (h : Pre a b m) :
    wp (Module.call {} fixed ⟨.fn 0, args a b m, [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret (.int 32 (.val ((a * b).srem m))) ∧
        St.Kept BenchProofs.B1.stEmpty s) ET Orc.zero BenchProofs.B1.stEmpty [] :=
  (fixed_property fixed 0 rfl a b m h [] _).le_wp Orc.zero
    BenchProofs.B1.stEmpty [] ⟨rfl, List.not_mem_nil, Mem.Wf.empty⟩

end

/-! ## The buggy `modulo_multiply`: `srem` by `m + 1` (`add nsw`) -/

end BenchProofs.B1.Aait13

-- `ll_def` declares `<name>.f<i>` without the current namespace: give the full name.
ll_def BenchProofs.B1.Aait13.buggy "; ModuleID = 'aait-se-demo-pr-13__buggy.ll'
source_filename = \"modulo_lib.cc\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

; Function Attrs: mustprogress noinline nounwind uwtable
define dso_local noundef i32 @_Z15modulo_multiplyiii(i32 noundef %0, i32 noundef %1, i32 noundef %2) #0 {
  %4 = mul nsw i32 %0, %1
  %5 = add nsw i32 %2, 1
  %6 = srem i32 %4, %5
  ret i32 %6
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

namespace BenchProofs.B1.Aait13


section
variable [Who]

/-- The buggy version's own side conditions: both `nsw` flags off, `srem` by `m + 1` defined. -/
def PreB (a b m : BitVec 32) : Prop :=
  a.smulOverflow b = false ∧ m.saddOverflow 1#32 = false ∧ m + 1#32 ≠ 0 ∧
    (a * b).sdivOverflow (m + 1#32) = false

end

section
variable [Who]

/-- The case's property, as a statement about a module. -/
def Property (mod : Module) : Prop :=
  ∀ a b m : BitVec 32, Pre a b m →
    ⦃fun _ s _ => s.active = []⦄ Module.call {} mod ⟨.fn 0, args a b m, [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val ((a * b).srem m))); EF⦄

end

section
variable {w : Who}

/-- The buggy body over owned memory, under its own side conditions. -/
theorem buggy_body (a b m : BitVec 32) (h : PreB a b m) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} buggy call 0 buggy.f0) (0, (args a b m).toArray))
      (fun _ s _ r => TopFrameEmpty s.mem ∧ MProp.emp r)
      (fun v _ _ _ r => v = .ret (.int 32 (.val ((a * b).srem (m + 1#32)))) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 := not_intMin_neg_one _ _ h4
  refine (LTriple.runBM_total (cutL (args a b m).toArray) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨ht, he⟩ => ⟨rfl, ht, he⟩
  match l with
  | 0 =>
    simp only [args]
    llvm_lvcgen [cutL] using h1, h2
    vcs_eq 2
    all_goals llvm_simp
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- The buggy call from a state with nothing active. -/
theorem buggy_call {a b m : BitVec 32}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event}
    (hb : LTriple stL (runBM (fnBody {} buggy (Module.call {} buggy) 0 buggy.f0)
      (0, (args a b m).toArray)) (fun _ s _ r => TopFrameEmpty s.mem ∧ MProp.emp r) Q QE
      DivPost.total) :
    LTriple stL (Module.call {} buggy ⟨.fn 0, args a b m, [], {}⟩ : M Ret)
      (fun _ s _ r => s.active = [] ∧ MProp.emp r) Q QE DivPost.total :=
  ltripleL_call_of_body (cfg := {}) buggy.get_f0 rfl
    (fun _ hs => ⟨NorecOK.of_not_mem (by simp [hs]),
      .cons (Or.inl rfl) (.cons (Or.inl rfl) (.cons (Or.inl rfl) (.nil _ _))), trivial⟩)
    fun s₀ _ => by
      rw [enterR_of_unrooted s₀ rfl]
      exact hb.pre fun _ _ _ _ ⟨hs, he⟩ => ⟨hs ▸ enterSt_topFrameEmpty .., he⟩

/-- **The buggy `modulo_multiply` over owned memory**, total correctness under its own side
conditions. -/
theorem buggy_spec_local (a b m : BitVec 32) (h : PreB a b m) :
    LTriple stL (Module.call {} buggy ⟨.fn 0, args a b m, [], {}⟩ : M Ret)
      (fun _ s _ r => s.active = [] ∧ MProp.emp r)
      (fun v _ _ _ r => v = .ret (.int 32 (.val ((a * b).srem (m + 1#32)))) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  buggy_call (buggy_body a b m h _)

/-- **The case's property fails for the buggy function (wrong result)**: `(3, 5, 7)` gives
`15 srem 8 = 7`, not `15 srem 7 = 1`. -/
theorem buggy_violates_property : ¬ Property buggy := fun H => by
  have := ltripleL_forces (A := fun s => s.active = []) BenchProofs.B1.stEmpty
    Mem.Wf.empty rfl
    (buggy_spec_local 3 5 7 (by unfold PreB; decide)) (H 3 5 7 (by unfold Pre; decide))
  simp at this

/-- At `(3, 5, -1)` the buggy body divides by `-1 + 1 = 0`: every run ends in UB. -/
theorem buggy_body_ub (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} buggy call 0 buggy.f0) (0, (args 3 5 (-1)).toArray))
      (fun _ s _ r => TopFrameEmpty s.mem ∧ MProp.emp r) (fun _ _ _ _ _ => False)
      (fun o _ _ r => (∃ w, o = .ub w) ∧ MProp.emp r) DivPost.total := by
  have h1 : (3#32).smulOverflow 5#32 = false := by decide
  have h2 : (4294967295#32).saddOverflow 1#32 = false := by decide
  refine (LTriple.runBM_total (cutL (args 3 5 (-1)).toArray) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨ht, he⟩ => ⟨rfl, ht, he⟩
  match l with
  | 0 =>
    simp only [args]
    llvm_lvcgen [cutL] using h1, h2
    vcs_eq 0
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **The case's property fails for the buggy function (UB)**: `(3, 5, -1)` meets the
precondition, and the run ends in UB (`srem` by zero). -/
theorem buggy_violates_property_ub : ¬ Property buggy := fun H =>
  ltripleL_refutes (A := fun s => s.active = []) BenchProofs.B1.stEmpty Mem.Wf.empty rfl
    (buggy_call (buggy_body_ub _))
    (H 3 5 (-1) (by unfold Pre; decide))

/-- **The buggy `modulo_multiply`, total correctness** under its own side conditions, from a state
with nothing active and a well-formed memory (`buggy_spec_local`). -/
theorem buggy_spec (a b m : BitVec 32) (h : PreB a b m) :
    ⦃fun _ s _ => s.active = [] ∧ s.mem.Wf⦄
      Module.call {} buggy ⟨.fn 0, args a b m, [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val ((a * b).srem (m + 1#32)))); ET⦄ := by
  llvm_from_native buggy_spec_local a b m h

/-- At `(3, 5, -1)` the buggy function divides by `-1 + 1 = 0`: from a state with nothing active
and a well-formed memory, every run ends in UB (`buggy_body_ub`). -/
theorem buggy_ub :
    ⦃fun _ s _ => s.active = [] ∧ s.mem.Wf⦄
      Module.call {} buggy ⟨.fn 0, args 3 5 (-1), [], {}⟩
    ⦃fun _ _ _ _ => False; ((fun o _ _ => ∃ w, o = .ub w), DivPost.total)⦄ :=
  triple_of_ltripleL (buggy_call (buggy_body_ub _))
    (fun _ _ _ ⟨hA, hW⟩ => ⟨hW, own_mono (fun _ h => ⟨hA, h⟩) (own_emp _)⟩)
    (fun _ _ _ _ _ _ _ _ _ ho => own_elim ho fun _ h => h)
    (fun _ _ _ _ _ _ _ _ ho => own_elim ho fun _ h => h.1)

/-- The empty state meets `buggy_spec`'s precondition, `Mem.Wf` included. -/
example :
    wp (Module.call {} buggy ⟨.fn 0, args 3 5 7, [], {}⟩ : M Ret)
      (fun r _ _ _ => r = .ret (.int 32 (.val ((3#32 * 5#32).srem (7#32 + 1#32))))) ET
      Orc.zero BenchProofs.B1.stEmpty [] :=
  (buggy_spec 3 5 7 (by unfold PreB; decide)).le_wp Orc.zero
    BenchProofs.B1.stEmpty [] ⟨rfl, Mem.Wf.empty⟩

end

end BenchProofs.B1.Aait13
