-- Embeds IR compiled from Zstandard (BSD 3-Clause License); see THIRD-PARTY.md.
import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Own.CallUnrooted
import LLVM2Lean.IR.Own.Force
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.Tests.Bench.OwnTests.Concrete

/-!
# Benchmark B1, `zstd-pr-3362`: `ZSTD_compressBound`

`ZSTD_compressBound(n) = n + (n >> 8) + (n < 128 KiB ? (128 KiB - n) >> 11 : 0)` wraps above
`ZSTD_MAX_INPUT_SIZE = 0xFF00FF00FF00FF00`. The fix returns `0` above that threshold, and then
`ERROR(srcSize_wrong)` (`(size_t)-72`) whenever the bound is `0`.

The case's property: every input above `0xFF00FF00FF00FF00` returns
`(size_t)-72` (`18446744073709551544`), without failure.

Each body is proved over owned memory (`LTriple stL`), block by block with `llvm_lvcgen`, owning
nothing: the fixed body inside the call from a caller state `s₀`, giving it back (`St.Kept s₀`) at
the `ret` (`ltripleL_popFrame_keptU`), one lemma per block (`blockPost`). The call contracts follow
by the native entry rule (`ltripleL_call_of_unrooted_body`), and the whole-state statements from
them with `Mem.Wf` at the call (`llvm_from_native`, `IR/Own/Bridge.lean`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open BenchProofs.OwnTests.Concrete (Applies)


-- `ll_def` declares `<name>.f<i>` without the current namespace: give the full name.
ll_def BenchProofs.B1.Zstd3362.fixed "; ModuleID = 'zstd-pr-3362__fixed.ll'
source_filename = \"lib/compress/zstd_compress.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

; Function Attrs: noinline nounwind uwtable
define dso_local i64 @ZSTD_compressBound(i64 noundef %0) #0 {
  %2 = icmp ugt i64 %0, -71777214294589696
  br i1 %2, label %3, label %4

3:                                                ; preds = %1
  br label %15

4:                                                ; preds = %1
  %5 = lshr i64 %0, 8
  %6 = add i64 %0, %5
  %7 = icmp ult i64 %0, 131072
  br i1 %7, label %8, label %11

8:                                                ; preds = %4
  %9 = sub i64 131072, %0
  %10 = lshr i64 %9, 11
  br label %12

11:                                               ; preds = %4
  br label %12

12:                                               ; preds = %11, %8
  %13 = phi i64 [ %10, %8 ], [ 0, %11 ]
  %14 = add i64 %6, %13
  br label %15

15:                                               ; preds = %12, %3
  %16 = phi i64 [ 0, %3 ], [ %14, %12 ]
  %17 = icmp eq i64 %16, 0
  br i1 %17, label %18, label %19

18:                                               ; preds = %15
  br label %20

19:                                               ; preds = %15
  br label %20

20:                                               ; preds = %19, %18
  %.0 = phi i64 [ -72, %18 ], [ %16, %19 ]
  ret i64 %.0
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

namespace BenchProofs.B1.Zstd3362

section
variable [Who]

/-- `ZSTD_MAX_INPUT_SIZE` and `ERROR(srcSize_wrong)`. -/
abbrev T : BitVec 64 := 18374966859414961920#64
abbrev ERR : BitVec 64 := 18446744073709551544#64

/-- `n + (n >> 8)` and the small-input margin. -/
def A (v : BitVec 64) : BitVec 64 := v + v >>> 8
def adj (v : BitVec 64) : BitVec 64 := if v.ult 131072#64 then (131072#64 - v) >>> 11 else 0#64

/-- The bound before the error check (`%16`): `0` above the threshold. -/
def P (v : BitVec 64) : BitVec 64 := if T.ult v then 0#64 else A v + adj v

def fixedResult (v : BitVec 64) : BitVec 64 := if P v = 0#64 then ERR else P v

/-- The state inside the call from `s₀`, its innermost frame owning no block. -/
abbrev In (s₀ s : St) : Prop := InCall s₀ s ∧ TopFrameEmpty s.mem

/-- The cut map inside the call from `s₀`, owning nothing; labels in reverse postorder: 1 = `%4`,
2 = `%11`, 3 = `%8`, 4 = `%12`, 5 = `%3`, 6 = `%15`, 7 = `%19`, 8 = `%18`, 9 = `%20`. -/
def cut (s₀ : St) (v : BitVec 64) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.int 64 (.val v)] ∧ In s₀ s ∧ MProp.emp r
  | (1, ρ), _, s, _, r => (∃ c, ρ = #[.int 64 (.val v), c]) ∧ T.ult v = false ∧ In s₀ s ∧
      MProp.emp r
  | (2, ρ), _, s, _, r => (∃ c d f, ρ = #[.int 64 (.val v), c, d, .int 64 (.val (A v)), f]) ∧
      T.ult v = false ∧ v.ult 131072#64 = false ∧ In s₀ s ∧ MProp.emp r
  | (3, ρ), _, s, _, r => (∃ c d f, ρ = #[.int 64 (.val v), c, d, .int 64 (.val (A v)), f]) ∧
      T.ult v = false ∧ v.ult 131072#64 = true ∧ In s₀ s ∧ MProp.emp r
  | (4, ρ), _, s, _, r => (∃ c d f, ρ = #[.int 64 (.val v), c, d, .int 64 (.val (A v)), f,
      .int 64 (.val (adj v))]) ∧ T.ult v = false ∧ In s₀ s ∧ MProp.emp r
  | (5, ρ), _, s, _, r => (∃ c, ρ = #[.int 64 (.val v), c]) ∧ T.ult v = true ∧ In s₀ s ∧
      MProp.emp r
  | (6, ρ), _, s, _, r => (∃ c, ρ = #[.int 64 (.val v), c, .int 64 (.val (P v))]) ∧ In s₀ s ∧
      MProp.emp r
  | (7, ρ), _, s, _, r => (∃ c e, ρ = #[.int 64 (.val v), c, .int 64 (.val (P v)), e]) ∧
      P v ≠ 0#64 ∧ In s₀ s ∧ MProp.emp r
  | (8, ρ), _, s, _, r => (∃ c e, ρ = #[.int 64 (.val v), c, .int 64 (.val (P v)), e]) ∧
      P v = 0#64 ∧ In s₀ s ∧ MProp.emp r
  | (9, ρ), _, s, _, r => (∃ c d e, ρ = #[.int 64 (.val v), c, d, e,
      .int 64 (.val (fixedResult v))]) ∧ In s₀ s ∧ MProp.emp r
  | _, _, _, _, _ => False

def μ (j : Label × Env) : Nat := 9 - j.1

/-- The return: the result, the caller's state back (`St.Kept s₀`), nothing owned. -/
def post (s₀ : St) (v : BitVec 64) :
    Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event :=
  fun x _ s _ r => (x = .ret (.int 64 (.val (fixedResult v))) ∧ St.Kept s₀ s) ∧ MProp.emp r

end

section
variable {w : Who} (mdl : Module) (g : FnId) (s₀ : St) (v : BitVec 64)

/-- The block triple: from block `j` in the cut map, every jump decreases `μ` and meets the cut,
the return meets `post`, no outcome. -/
local notation "BT" call:max j:max => LTriple stL (ExceptT.run (fnBody {} mdl call g fixed.f0 j))
  (cut s₀ v j) (blockPost (cut s₀ v) μ (post s₀ v) j) (fun _ _ _ _ => False) DivPost.total

theorem blk0 call ρ : BT call (0, ρ) := by
  llvm_lvcgen [cut, μ]
  vcs_eq 0

theorem blk1 call ρ : BT call (1, ρ) := by
  llvm_lvcgen [cut, μ, A]
  vcs_eq 0

theorem blk2 call ρ : BT call (2, ρ) := by
  llvm_lvcgen [cut, μ, adj]
  vcs_eq 1
  llvm_simp

theorem blk3 call ρ : BT call (3, ρ) := by
  llvm_lvcgen [cut, μ, adj]
  vcs_eq 1
  llvm_simp [IBinOp.shiftOOR]

theorem blk4 call ρ : BT call (4, ρ) := by
  llvm_lvcgen [cut, μ, P]
  vcs_eq 1
  llvm_simp

theorem blk5 call ρ : BT call (5, ρ) := by
  llvm_lvcgen [cut, μ, P]
  vcs_eq 1
  llvm_simp

theorem blk6 call ρ : BT call (6, ρ) := by
  llvm_lvcgen [cut, μ]
  vcs_eq 0

theorem blk7 call ρ : BT call (7, ρ) := by
  llvm_lvcgen [cut, μ, fixedResult]
  vcs_eq 1
  llvm_simp

theorem blk8 call ρ : BT call (8, ρ) := by
  llvm_lvcgen [cut, μ, fixedResult]
  vcs_eq 1
  llvm_simp

theorem blk9 call ρ : BT call (9, ρ) := by
  llvm_lvcgen [cut, post] specs [ltripleL_popFrame_keptU s₀ (In s₀) (fun _ h => h)]
  vcs_eq 0

end

section
variable {w : Who}

/-- **The fixed body over owned memory**, inside the call from `s₀`: it returns the bound, the
error code when it is `0`, and gives the caller its state back (`St.Kept s₀`); no UB,
termination. -/
theorem fixed_body (s₀ : St) (mdl : Module) (g : FnId) (v : BitVec 64)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g fixed.f0) (0, #[.int 64 (.val v)]))
      (fun _ s _ r => In s₀ s ∧ MProp.emp r) (post s₀ v) (fun _ _ _ _ => False)
      DivPost.total :=
  (LTriple.runBM_total_of (cut s₀ v) μ (post s₀ v) (fun ⟨l, ρ⟩ => match l with
    | 0 => blk0 mdl g s₀ v call ρ
    | 1 => blk1 mdl g s₀ v call ρ
    | 2 => blk2 mdl g s₀ v call ρ
    | 3 => blk3 mdl g s₀ v call ρ
    | 4 => blk4 mdl g s₀ v call ρ
    | 5 => blk5 mdl g s₀ v call ρ
    | 6 => blk6 mdl g s₀ v call ρ
    | 7 => blk7 mdl g s₀ v call ρ
    | 8 => blk8 mdl g s₀ v call ρ
    | 9 => blk9 mdl g s₀ v call ρ
    | _ + 10 => LTriple.of_false fun _ _ _ _ h => h) _).pre
    fun _ _ _ _ ⟨hs, he⟩ => ⟨rfl, hs, he⟩

/-- **The fixed function's contract over owned memory**, in any containing module: from a caller
state `s₀` where `g` is not active, the call returns `fixedResult v` and gives the caller its state
back (`St.Kept s₀`); any owned memory passes it. -/
theorem fixed_spec_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (v : BitVec 64) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.int 64 (.val v)], tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active) ∧ MProp.emp r) (post s₀ v)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_of_unrooted_body hg rfl rfl (fun _ => .cons (Or.inl rfl) (.nil _ _))
    (fun _ h => h.2) fun s₁ ⟨hs, _⟩ => by subst hs; exact fixed_body s₁ mdl g v _

/-- Total correctness on every input, preserving arbitrary caller state when the callee is
not active, from a well-formed memory (`fixed_spec_local`). Unrelated `norecurse` functions in the
containing module are allowed. -/
theorem fixed_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (v : BitVec 64) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, [.int 64 (.val v)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 64 (.val (fixedResult v))) ∧ St.Kept s₀ s; ET⦄ := by
  llvm_from_native (fixed_spec_local mdl g hg v tys s₀)

/-- **The case's property** (fixed): above the threshold, from a well-formed memory, no UB,
termination, and `(size_t)-72`. -/
theorem fixed_property (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (v : BitVec 64) (hv : 18374966859414961920 < v.toNat) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, [.int 64 (.val v)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 64 (.val 18446744073709551544#64)) ∧ St.Kept s₀ s; ET⦄ := by
  have hT : T.ult v = true := by simp [BitVec.ult, hv]
  have hr : fixedResult v = ERR := by simp [fixedResult, P, hT]
  have := fixed_spec (w := w) mdl g hg v tys s₀
  rw [hr] at this
  exact this

/-- Callers use the result and retain their state without unfolding the fixed body. -/
theorem fixed_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (v : BitVec 64) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, [.int 64 (.val v)], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ s.mem.Wf) ⊓ fun o s _ => ∀ s' h', St.Kept s s' →
        Q (.ret (.int 64 (.val (fixedResult v)))) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_rel_total (fun s₀ => fixed_spec mdl g hg v tys s₀) Q EU

/-- The threshold hypothesis stays explicit at the call site. -/
theorem fixed_property_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some fixed.f0)
    (v : BitVec 64) (hv : 18374966859414961920 < v.toNat) (tys : List Ty)
    (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, [.int 64 (.val v)], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ s.mem.Wf) ⊓ fun o s _ => ∀ s' h', St.Kept s s' →
        Q (.ret (.int 64 (.val 18446744073709551544#64))) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_rel_total (fun s₀ => fixed_property mdl g hg v hv tys s₀) Q EU

/-- A relocated callee preserves arbitrary well-formed contents and the already-active caller at
slot 0. -/
example (mem : Mem) (hw : mem.Wf) (v : BitVec 64) (hv : 18374966859414961920 < v.toNat) :
    ⦃fun _ s _ => s = enterSt {} 0 {} { mem := mem }⦄
      Module.call {} { fixed with funcs := #[{ fixed.f0 with attrs := { fixed.f0.attrs with norecurse := true } }, fixed.f0] }
        ⟨.fn 1, [.int 64 (.val v)], [.int 64], {}⟩
    ⦃fun r _ s _ => r = .ret (.int 64 (.val ERR)) ∧
      s.mem.contents = mem.contents ∧ s.active = [0]; ET⦄ := by
  have hC := fixed_property_call (w := w) { fixed with funcs := #[{ fixed.f0 with attrs := { fixed.f0.attrs with norecurse := true } }, fixed.f0] }
    1 rfl v hv [.int 64]
    (fun r _ s _ => r = .ret (.int 64 (.val ERR)) ∧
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

end

/-! ## The buggy `ZSTD_compressBound`: no threshold check -/

end BenchProofs.B1.Zstd3362

-- `ll_def` declares `<name>.f<i>` without the current namespace: give the full name.
ll_def BenchProofs.B1.Zstd3362.buggy "; ModuleID = 'zstd-pr-3362__buggy.ll'
source_filename = \"lib/compress/zstd_compress.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

; Function Attrs: noinline nounwind uwtable
define dso_local i64 @ZSTD_compressBound(i64 noundef %0) #0 {
  %2 = lshr i64 %0, 8
  %3 = add i64 %0, %2
  %4 = icmp ult i64 %0, 131072
  br i1 %4, label %5, label %8

5:                                                ; preds = %1
  %6 = sub i64 131072, %0
  %7 = lshr i64 %6, 11
  br label %9

8:                                                ; preds = %1
  br label %9

9:                                                ; preds = %8, %5
  %10 = phi i64 [ %7, %5 ], [ 0, %8 ]
  %11 = add i64 %3, %10
  ret i64 %11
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

namespace BenchProofs.B1.Zstd3362

section
variable [Who]

def buggyResult (v : BitVec 64) : BitVec 64 := A v + adj v

/-- Labels: 1 = `%8` (`n ≥ 128 KiB`), 2 = `%5`, 3 = `%9`; the innermost frame owns no block,
nothing owned. -/
def cutB (v : BitVec 64) : Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.int 64 (.val v)] ∧ TopFrameEmpty s.mem ∧ MProp.emp r
  | (1, ρ), _, s, _, r => (∃ a b, ρ = #[.int 64 (.val v), a, .int 64 (.val (A v)), b]) ∧
      v.ult 131072#64 = false ∧ TopFrameEmpty s.mem ∧ MProp.emp r
  | (2, ρ), _, s, _, r => (∃ a b, ρ = #[.int 64 (.val v), a, .int 64 (.val (A v)), b]) ∧
      v.ult 131072#64 = true ∧ TopFrameEmpty s.mem ∧ MProp.emp r
  | (3, ρ), _, s, _, r => (∃ a b, ρ = #[.int 64 (.val v), a, .int 64 (.val (A v)), b,
      .int 64 (.val (adj v))]) ∧ TopFrameEmpty s.mem ∧ MProp.emp r
  | _, _, _, _, _ => False

def μB (j : Label × Env) : Nat := 3 - j.1

end

section
variable {w : Who}

/-- **The buggy body over owned memory**, total correctness on every input: from a frame stack
whose innermost frame owns no block, it returns `n + (n >> 8) + margin`. -/
theorem buggy_body (v : BitVec 64) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} buggy call 0 buggy.f0) (0, #[.int 64 (.val v)]))
      (fun _ s _ r => TopFrameEmpty s.mem ∧ MProp.emp r)
      (fun x _ _ _ r => x = .ret (.int 64 (.val (buggyResult v))) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cutB v) μB _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨ht, he⟩ => ⟨rfl, ht, he⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutB, μB, A]
    vcs_eq 0
  | 1 =>
    llvm_lvcgen [cutB, μB, adj]
    vcs_eq 1
    llvm_simp
  | 2 =>
    llvm_lvcgen [cutB, μB, adj]
    vcs_eq 1
    llvm_simp [IBinOp.shiftOOR]
  | 3 =>
    llvm_lvcgen [cutB, buggyResult]
    vcs_eq 0
  | _ + 4 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **The buggy function's contract over owned memory**, from a state with nothing active. -/
theorem buggy_spec_local (v : BitVec 64) :
    LTriple stL (Module.call {} buggy ⟨.fn 0, [.int 64 (.val v)], [], {}⟩ : M Ret)
      (fun _ s _ r => s.active = [] ∧ MProp.emp r)
      (fun x _ _ _ r => x = .ret (.int 64 (.val (buggyResult v))) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_of_unrooted_body buggy.get_f0 rfl rfl (fun _ => .cons (Or.inl rfl) (.nil _ _))
    (fun _ h => by simp [h]) fun _ _ =>
    (buggy_body v _).pre fun _ _ _ _ ⟨⟨_, ht⟩, he⟩ => ⟨ht, he⟩

/-- **The buggy `ZSTD_compressBound`, total correctness on every input**, from a well-formed
memory (`buggy_spec_local`). -/
theorem buggy_spec (v : BitVec 64) :
    ⦃fun _ s _ => s.active = [] ∧ s.mem.Wf⦄
      Module.call {} buggy ⟨.fn 0, [.int 64 (.val v)], [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 64 (.val (buggyResult v))); ET⦄ := by
  llvm_from_native (buggy_spec_local v)

/-- **The case's property fails for the buggy function**: `n = SIZE_MAX` gives `2⁵⁶ − 2`, not
`(size_t)-72`. -/
theorem buggy_violates_property :
    ¬ (∀ v : BitVec 64, 18374966859414961920 < v.toNat →
      ⦃fun _ s _ => s.active = []⦄ Module.call {} buggy ⟨.fn 0, [.int 64 (.val v)], [], {}⟩
      ⦃fun r _ _ _ => r = .ret (.int 64 (.val 18446744073709551544#64)); EF⦄) := by
  intro H
  have := ltripleL_forces (A := fun s => s.active = []) stEmpty Mem.Wf.empty rfl
    (buggy_spec_local (-1#64)) (H (-1#64) (by decide))
  have h : buggyResult (-1#64) = 72057594037927934#64 := by decide
  rw [h] at this
  simp at this

/-! ### The contracts at a concrete state

Each native contract's precondition holds at a concrete state with a well-formed memory
(`Applies`): the empty state, or the state entering function 0 from it; and so does each
whole-state statement's, `Mem.Wf` included. -/

theorem fixed_body_applies (v : BitVec 64) (call : CallTarget → M Ret) :
    Applies (fixed_body (w := w) stEmpty fixed 0 v call) (enterSt {} 0 {} stEmpty) := by
  concrete_applies

theorem fixed_spec_local_applies (v : BitVec 64) :
    Applies (fixed_spec_local (w := w) fixed 0 rfl v [] stEmpty) stEmpty := by
  concrete_applies

theorem buggy_body_applies (v : BitVec 64) (call : CallTarget → M Ret) :
    Applies (buggy_body (w := w) v call) (enterSt {} 0 {} stEmpty) := by
  concrete_applies

theorem buggy_spec_local_applies (v : BitVec 64) :
    Applies (buggy_spec_local (w := w) v) stEmpty := by
  concrete_applies

example : wp (Module.call {} fixed ⟨.fn 0, [.int 64 (.val (-1#64))], [], {}⟩ : M Ret)
    (fun r _ s _ => r = .ret (.int 64 (.val ERR)) ∧ St.Kept stEmpty s) ET Orc.zero stEmpty [] :=
  (fixed_property fixed 0 rfl (-1#64) (by decide) [] _).le_wp Orc.zero stEmpty []
    ⟨rfl, List.not_mem_nil, Mem.Wf.empty⟩

example : wp (Module.call {} buggy ⟨.fn 0, [.int 64 (.val (-1#64))], [], {}⟩ : M Ret)
    (fun r _ _ _ => r = .ret (.int 64 (.val (buggyResult (-1#64))))) ET Orc.zero stEmpty [] :=
  (buggy_spec (-1#64)).le_wp Orc.zero stEmpty [] ⟨rfl, Mem.Wf.empty⟩

end

end BenchProofs.B1.Zstd3362
