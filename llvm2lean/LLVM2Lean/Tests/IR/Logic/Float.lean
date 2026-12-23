import LLVM2Lean.Tests.IR.Logic.Support
import LLVM2Lean.IR.Own.Float
import LLVM2Lean.IR.Own.BlockTop
import LLVM2Lean.IR.Own.Intrinsic
import LLVM2Lean.IR.Own.Concrete

/-!
# Floating-point instructions over owned memory

Each program is one block, which `llvm_lvcgen` walks from the innermost frame's block records
(`TopIs`, `recsPt`; the `ret` pops the frame, `ltripleL_popFrame_top`), with no whole-state proof
underneath (`<name>_run`); each original statement, a block triple from a non-empty frame stack,
follows with `Mem.Wf` added (`triple_block_top`, `IR/Own/BlockTop.lean`). The steps that may return
several values keep every value (`IR/Own/Float.lean`): the walk continues from each candidate, and
from the poison of a flag.

* `add`: `fadd double`, some candidate of `FBinOp.bits` (`ltripleL_fbinVal_double_none`); at
  `0.1 + 0.2` the only candidate is `0.30000000000000004` (`0x3FD3333333333334`), computed by
  `decide`;
* `negneg`: `fneg (fneg x)` returns `x`'s bits for every `x`, NaNs included (`FP.fneg_fneg`);
* `fmax`: `fcmp ogt` then `select`, Clang's form of `a > b ? a : b`: the value as a term, and a NaN
  operand selects `b` (`FCmpPred.bits_nan_left`/`_right`);
* `addn`: `fadd nnan`: poison on a NaN operand or result, a candidate otherwise
  (`ltripleL_fbinVal_double`, both kinds of result kept);
* `fmaF`, `muladd`: `llvm.fma.f64` (`FP.fma`'s candidates) and `llvm.fmuladd.f64` (the fused
  candidates or the unfused ones);
* `conv`: `fpext float → double`, `fptosi double → i32` and `sitofp i32 → float`.

Each native triple applies at a concrete state (`Applies`): one frame pushed on the empty memory,
owning no block.
-/

open Std.WP Std.Do LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Logic FVM.Memory LLVM2Lean.IR.MemInst
  LLVM2Lean.IR.Own MProp

namespace LLVM2Lean.Tests.IR.Logic.Float

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- One frame pushed on the empty memory, owning no block. -/
def st1 : St := { mem := globalsMem [] 1 }

theorem st1_top : TopIs [] st1.mem := ⟨_, _, rfl, rfl⟩

/-- A native triple from the innermost frame's records applies at `st1`, its frame owning no
block. -/
theorem applies_st1 {α : Type} {x : M α}
    {Q : α → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event} {D : DivPost Event}
    (lv : BlockId → Live)
    (h : LTriple stL x (fun _ s _ r => TopIs [] s.mem ∧ recsPt [] lv r) Q
      (fun _ _ _ _ => False) D) :
    Applies h st1 :=
  fun _ _ => ⟨globalsMem_wf _ _,
    own_mono (fun _ hr => ⟨st1_top, by rw [recsPt_nil]; exact hr⟩) (own_emp _)⟩

ll_def addM "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define double @add(double noundef %x, double noundef %y) {
  %r = fadd double %x, %y
  ret double %r
}"

/-- `fadd`'s block over owned memory: some candidate of `FBinOp.bits`, then the frame pop. -/
theorem add_run (x y : BitVec 64) (call : CallTarget → M Ret) (bs : List BlockId)
    (lv : BlockId → Live) (D : DivPost Event) :
    LTriple stL (fnBody {} addM call 0 addM.f0 (0, #[.int 64 (.val x), .int 64 (.val y)])).run
      (fun _ s _ r => TopIs bs s.mem ∧ recsPt bs lv r)
      (fun v _ _ _ _ => ∃ c ∈ (FBinOp.fadd.bits .preferred .double x y).cands,
        v = .ok (.ret (.int 64 (.val c))))
      (fun _ _ _ _ => False) D := by
  llvm_lvcgen
    specs [ltripleL_fbinVal_double_none (Φ := fun s => TopIs bs s.mem) (hΦ := fun _ _ h => h),
      ltripleL_popFrame_top bs lv]

/-- `fadd`: the result is a candidate of `FBinOp.bits`. -/
theorem add_blk (x y : BitVec 64) (call : CallTarget → M Ret)
    (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => s.mem.frames ≠ [] ∧ s.mem.Wf⦄
      fnBody {} addM call 0 addM.f0 (0, #[.int 64 (.val x), .int 64 (.val y)])
    ⦃fun r _ _ _ => ∃ c ∈ (FBinOp.fadd.bits .preferred .double x y).cands,
      r = .ret (.int 64 (.val c)); (I, EF)⦄ :=
  triple_block_top (fun bs lv => add_run x y call bs lv _)
    fun _ _ _ _ ⟨c, hc, hv⟩ => by subst hv; exact ⟨c, hc, rfl⟩

/-- `0.1 + 0.2`'s block over owned memory: `0.30000000000000004`, its only candidate. -/
theorem add_tenths_run (call : CallTarget → M Ret) (bs : List BlockId) (lv : BlockId → Live)
    (D : DivPost Event) :
    LTriple stL (fnBody {} addM call 0 addM.f0
        (0, #[.int 64 (.val 0x3FB999999999999A#64), .int 64 (.val 0x3FC999999999999A#64)])).run
      (fun _ s _ r => TopIs bs s.mem ∧ recsPt bs lv r)
      (fun v _ _ _ _ => v = .ok (.ret (.int 64 (.val 0x3FD3333333333334#64))))
      (fun _ _ _ _ => False) D := by
  llvm_lvcgen
    specs [ltripleL_fbinVal_double_none (Φ := fun s => TopIs bs s.mem) (hΦ := fun _ _ h => h),
      ltripleL_popFrame_top bs lv]
  case ret =>
    have hb : FBinOp.fadd.bits .preferred .double 0x3FB999999999999A#64 0x3FC999999999999A#64 =
        .bits 0x3FD3333333333334#64 := by decide
    obtain rfl := FP.Res.eq_of_mem_cands_bits hb ‹_›; rfl

/-- `0.1 + 0.2` is `0.30000000000000004`, exactly: the result is not a NaN, so it is its only
candidate. -/
theorem add_tenths (call : CallTarget → M Ret) (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => s.mem.frames ≠ [] ∧ s.mem.Wf⦄
      fnBody {} addM call 0 addM.f0
        (0, #[.int 64 (.val 0x3FB999999999999A#64), .int 64 (.val 0x3FC999999999999A#64)])
    ⦃fun r _ _ _ => r = .ret (.int 64 (.val 0x3FD3333333333334#64)); (I, EF)⦄ :=
  triple_block_top (fun bs lv => add_tenths_run call bs lv _) fun _ _ _ _ hv => by subst hv; rfl

ll_def negM "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define double @negneg(double noundef %x) {
  %a = fneg double %x
  %b = fneg double %a
  ret double %b
}"

/-- `fneg (fneg x)`'s block over owned memory: `x`, bit for bit. -/
theorem negneg_run (x : BitVec 64) (call : CallTarget → M Ret) (bs : List BlockId)
    (lv : BlockId → Live) (D : DivPost Event) :
    LTriple stL (fnBody {} negM call 0 negM.f0 (0, #[.int 64 (.val x)])).run
      (fun _ s _ r => TopIs bs s.mem ∧ recsPt bs lv r)
      (fun v _ _ _ _ => v = .ok (.ret (.int 64 (.val x))))
      (fun _ _ _ _ => False) D := by
  llvm_lvcgen [FP.fneg_fneg]
    specs [ltripleL_fnegVal_double_none (Φ := fun s => TopIs bs s.mem) (hΦ := fun _ _ h => h),
      ltripleL_popFrame_top bs lv]

/-- `fneg (fneg x)` is `x`, bit for bit, for every `x`, NaNs included: `fneg` is a bit operation
with no choice. -/
theorem negneg_blk (x : BitVec 64) (call : CallTarget → M Ret)
    (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => s.mem.frames ≠ [] ∧ s.mem.Wf⦄
      fnBody {} negM call 0 negM.f0 (0, #[.int 64 (.val x)])
    ⦃fun r _ _ _ => r = .ret (.int 64 (.val x)); (I, EF)⦄ :=
  triple_block_top (fun bs lv => negneg_run x call bs lv _) fun _ _ _ _ hv => by subst hv; rfl

ll_def maxM "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define double @fmax(double noundef %a, double noundef %b) {
  %c = fcmp ogt double %a, %b
  %r = select i1 %c, double %a, double %b
  ret double %r
}"

attribute [-lspec_pres] Spec.select_i1 in
attribute [local lspec_pres] Spec.select_i1_val in
/-- `a > b ? a : b`'s block over owned memory. -/
theorem fmax_run (a b : BitVec 64) (call : CallTarget → M Ret) (bs : List BlockId)
    (lv : BlockId → Live) (D : DivPost Event) :
    LTriple stL (fnBody {} maxM call 0 maxM.f0 (0, #[.int 64 (.val a), .int 64 (.val b)])).run
      (fun _ s _ r => TopIs bs s.mem ∧ recsPt bs lv r)
      (fun v _ _ _ _ =>
        v = .ok (.ret (.int 64 (.val (if FCmpPred.ogt.bits .double a b then a else b)))))
      (fun _ _ _ _ => False) D := by
  llvm_lvcgen specs [ltripleL_popFrame_top bs lv]

/-- `a > b ? a : b` on doubles: `a` when `a > b` in IEEE order, else `b`. -/
theorem fmax_blk (a b : BitVec 64) (call : CallTarget → M Ret)
    (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => s.mem.frames ≠ [] ∧ s.mem.Wf⦄
      fnBody {} maxM call 0 maxM.f0 (0, #[.int 64 (.val a), .int 64 (.val b)])
    ⦃fun r _ _ _ => r = .ret (.int 64 (.val (if FCmpPred.ogt.bits .double a b then a else b)));
      (I, EF)⦄ :=
  triple_block_top (fun bs lv => fmax_run a b call bs lv _) fun _ _ _ _ hv => by subst hv; rfl

/-- With a NaN operand, `fmax` returns `b`: `ogt` is false on unordered operands. -/
theorem fmax_nan (a b : BitVec 64) (h : FP.isNaN .double a = true ∨ FP.isNaN .double b = true)
    (call : CallTarget → M Ret) (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => s.mem.frames ≠ [] ∧ s.mem.Wf⦄
      fnBody {} maxM call 0 maxM.f0 (0, #[.int 64 (.val a), .int 64 (.val b)])
    ⦃fun r _ _ _ => r = .ret (.int 64 (.val b)); (I, EF)⦄ := by
  have hb : FCmpPred.ogt.bits .double a b = false := by
    rcases h with h | h
    · exact (FCmpPred.bits_nan_left h).trans rfl
    · exact (FCmpPred.bits_nan_right h).trans rfl
  exact triple_block_top (fun bs lv => fmax_run a b call bs lv _)
    fun _ _ _ _ hv => by subst hv; simp only [hb]; rfl

ll_def addnM "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define double @addn(double noundef %x, double noundef %y) {
  %r = fadd nnan double %x, %y
  ret double %r
}"

/-- `fadd nnan`'s block over owned memory: poison when there is no candidate under the flag, a
candidate otherwise; the walk keeps both. -/
theorem addn_run (x y : BitVec 64) (call : CallTarget → M Ret) (bs : List BlockId)
    (lv : BlockId → Live) (D : DivPost Event) :
    LTriple stL (fnBody {} addnM call 0 addnM.f0 (0, #[.int 64 (.val x), .int 64 (.val y)])).run
      (fun _ s _ r => TopIs bs s.mem ∧ recsPt bs lv r)
      (fun v _ _ _ _ => v = .ok (.ret (.int 64 .poison)) ∨
        ∃ c ∈ fbinCands .preferred .fadd ⟨true, false, false⟩ .double x y,
          v = .ok (.ret (.int 64 (.val c))))
      (fun _ _ _ _ => False) D := by
  llvm_lvcgen
    specs [ltripleL_fbinVal_double (Φ := fun s => TopIs bs s.mem) (hΦ := fun _ _ h => h),
      ltripleL_popFrame_top bs lv]

/-- `fadd nnan`: poison when there is no candidate (a NaN operand or result), a candidate
otherwise. -/
theorem addn_blk (x y : BitVec 64) (call : CallTarget → M Ret)
    (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => s.mem.frames ≠ [] ∧ s.mem.Wf⦄
      fnBody {} addnM call 0 addnM.f0 (0, #[.int 64 (.val x), .int 64 (.val y)])
    ⦃fun r _ _ _ => r = .ret (.int 64 .poison) ∨
      ∃ c ∈ fbinCands .preferred .fadd ⟨true, false, false⟩ .double x y,
        r = .ret (.int 64 (.val c)); (I, EF)⦄ :=
  triple_block_top (fun bs lv => addn_run x y call bs lv _) fun _ _ _ _ hv => by
    rcases hv with hv | ⟨c, hc, hv⟩ <;> subst hv
    · exact Or.inl rfl
    · exact Or.inr ⟨c, hc, rfl⟩

ll_def fmaM "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define double @fmaF(double noundef %x, double noundef %y, double noundef %z) {
  %r = tail call double @llvm.fma.f64(double %x, double %y, double %z)
  ret double %r
}
define double @muladd(double noundef %x, double noundef %y, double noundef %z) {
  %r = tail call double @llvm.fmuladd.f64(double %x, double %y, double %z)
  ret double %r
}
declare double @llvm.fma.f64(double, double, double)
declare double @llvm.fmuladd.f64(double, double, double)"

/-- `llvm.fma.f64`'s block over owned memory: some candidate of `FP.fma`. -/
theorem fma_run (x y z : BitVec 64) (call : CallTarget → M Ret) (bs : List BlockId)
    (lv : BlockId → Live) (D : DivPost Event) :
    LTriple stL (fnBody {} fmaM call 0 fmaM.f0
        (0, #[.int 64 (.val x), .int 64 (.val y), .int 64 (.val z)])).run
      (fun _ s _ r => TopIs bs s.mem ∧ recsPt bs lv r)
      (fun v _ _ _ _ => ∃ c ∈ (FP.fma .preferred .double x y z).cands,
        v = .ok (.ret (.int 64 (.val c))))
      (fun _ _ _ _ => False) D := by
  llvm_lvcgen
    specs [ltripleL_fma_double (Φ := fun s => TopIs bs s.mem) (hΦ := fun _ _ h => h),
      ltripleL_popFrame_top bs lv]

/-- `llvm.fma.f64`: a candidate of `FP.fma`. -/
theorem fma_blk (x y z : BitVec 64) (call : CallTarget → M Ret)
    (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => s.mem.frames ≠ [] ∧ s.mem.Wf⦄
      fnBody {} fmaM call 0 fmaM.f0 (0, #[.int 64 (.val x), .int 64 (.val y), .int 64 (.val z)])
    ⦃fun r _ _ _ => ∃ c ∈ (FP.fma .preferred .double x y z).cands,
      r = .ret (.int 64 (.val c)); (I, EF)⦄ :=
  triple_block_top (fun bs lv => fma_run x y z call bs lv _)
    fun _ _ _ _ ⟨c, hc, hv⟩ => by subst hv; exact ⟨c, hc, rfl⟩

/-- `llvm.fmuladd.f64`'s block over owned memory: a fused candidate or an unfused one. -/
theorem muladd_run (x y z : BitVec 64) (call : CallTarget → M Ret) (bs : List BlockId)
    (lv : BlockId → Live) (D : DivPost Event) :
    LTriple stL (fnBody {} fmaM call 1 fmaM.f1
        (0, #[.int 64 (.val x), .int 64 (.val y), .int 64 (.val z)])).run
      (fun _ s _ r => TopIs bs s.mem ∧ recsPt bs lv r)
      (fun v _ _ _ _ => ∃ c, (c ∈ (FP.fma .preferred .double x y z).cands ∨
        c ∈ mulAddCands .preferred .double x y z) ∧ v = .ok (.ret (.int 64 (.val c))))
      (fun _ _ _ _ => False) D := by
  llvm_lvcgen
    specs [ltripleL_fmuladd_double (Φ := fun s => TopIs bs s.mem) (hΦ := fun _ _ h => h),
      ltripleL_popFrame_top bs lv]

/-- `llvm.fmuladd.f64`: a candidate of `FP.fma`, or a sum of a candidate of the product with `z`. -/
theorem muladd_blk (x y z : BitVec 64) (call : CallTarget → M Ret)
    (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => s.mem.frames ≠ [] ∧ s.mem.Wf⦄
      fnBody {} fmaM call 1 fmaM.f1 (0, #[.int 64 (.val x), .int 64 (.val y), .int 64 (.val z)])
    ⦃fun r _ _ _ => ∃ c, (c ∈ (FP.fma .preferred .double x y z).cands ∨
        ∃ p ∈ (FBinOp.fmul.bits .preferred .double x y).cands,
          c ∈ (FBinOp.fadd.bits .preferred .double p z).cands) ∧ r = .ret (.int 64 (.val c));
      (I, EF)⦄ :=
  triple_block_top (fun bs lv => muladd_run x y z call bs lv _)
    fun _ _ _ _ ⟨c, hc, hv⟩ => by
      subst hv
      refine ⟨c, hc.imp_right fun h => ?_, rfl⟩
      simpa only [mulAddCands, List.mem_eraseDups, List.mem_flatMap] using h

ll_def convM "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @conv(float noundef %f) {
  %d = fpext float %f to double
  %i = fptosi double %d to i32
  ret i32 %i
}
define float @tof(i32 noundef %i) {
  %f = sitofp i32 %i to float
  ret float %f
}"

/-- `fpext` then `fptosi`'s block over owned memory: a candidate of the extension, truncated, or
poison where `FP.fptoi` is `none`. -/
theorem conv_run (f : BitVec 32) (call : CallTarget → M Ret) (bs : List BlockId)
    (lv : BlockId → Live) (D : DivPost Event) :
    LTriple stL (fnBody {} convM call 0 convM.f0 (0, #[.int 32 (.val f)])).run
      (fun _ s _ r => TopIs bs s.mem ∧ recsPt bs lv r)
      (fun v _ _ _ _ => ∃ d ∈ (FP.fpcast .preferred .float .double f).cands,
        v = .ok (.ret (.int 32 ((FP.fptoi true 32 .double d).elim .poison .val))))
      (fun _ _ _ _ => False) D := by
  llvm_lvcgen [FTy.width]
    specs [ltripleL_fpcastVal_none (s := .float) (d := .double) (op := .fpext) (hs := rfl)
        (hd := rfl) (hop := Or.inr rfl)
        (Φ := fun s => TopIs bs s.mem) (hΦ := fun _ _ h => h),
      ltripleL_popFrame_top bs lv]
  all_goals exact ⟨_, ‹_›, by simp [‹FP.fptoi _ _ _ _ = _›]⟩

/-- `fpext` then `fptosi`: a candidate of the extension, truncated, or poison where `FP.fptoi`
is `none`. -/
theorem conv_blk (f : BitVec 32) (call : CallTarget → M Ret)
    (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => s.mem.frames ≠ [] ∧ s.mem.Wf⦄
      fnBody {} convM call 0 convM.f0 (0, #[.int 32 (.val f)])
    ⦃fun r _ _ _ => ∃ d ∈ (FP.fpcast .preferred .float .double f).cands,
      r = .ret (.int 32 ((FP.fptoi true 32 .double d).elim .poison .val)); (I, EF)⦄ :=
  triple_block_top (fun bs lv => conv_run f call bs lv _)
    fun _ _ _ _ ⟨d, hd, hv⟩ => by subst hv; exact ⟨d, hd, rfl⟩

/-- `sitofp i32 → float`'s block over owned memory: the value rounded, no choice. -/
theorem tof_run (i : BitVec 32) (call : CallTarget → M Ret) (bs : List BlockId)
    (lv : BlockId → Live) (D : DivPost Event) :
    LTriple stL (fnBody {} convM call 1 convM.f1 (0, #[.int 32 (.val i)])).run
      (fun _ s _ r => TopIs bs s.mem ∧ recsPt bs lv r)
      (fun v _ _ _ _ => v = .ok (.ret (.int 32 (.val (FP.itofp true .float i)))))
      (fun _ _ _ _ => False) D := by
  llvm_lvcgen specs [ltripleL_popFrame_top bs lv]

/-- `sitofp i32 → float`: the value rounded, no choice. -/
theorem tof_blk (i : BitVec 32) (call : CallTarget → M Ret)
    (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => s.mem.frames ≠ [] ∧ s.mem.Wf⦄
      fnBody {} convM call 1 convM.f1 (0, #[.int 32 (.val i)])
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val (FP.itofp true .float i))); (I, EF)⦄ :=
  triple_block_top (fun bs lv => tof_run i call bs lv _) fun _ _ _ _ hv => by subst hv; rfl

/-! ## The native triples apply

At `st1` (one frame pushed on the empty memory, owning no block), with a well-formed memory. -/

section Applies

example (x y : BitVec 64) (call : CallTarget → M Ret) :
    Applies (add_run x y call [] (fun _ => .alive) DivPost.partial) st1 := applies_st1 _ _
example (call : CallTarget → M Ret) :
    Applies (add_tenths_run call [] (fun _ => .alive) DivPost.partial) st1 := applies_st1 _ _
example (x : BitVec 64) (call : CallTarget → M Ret) :
    Applies (negneg_run x call [] (fun _ => .alive) DivPost.partial) st1 := applies_st1 _ _
example (a b : BitVec 64) (call : CallTarget → M Ret) :
    Applies (fmax_run a b call [] (fun _ => .alive) DivPost.partial) st1 := applies_st1 _ _
example (x y : BitVec 64) (call : CallTarget → M Ret) :
    Applies (addn_run x y call [] (fun _ => .alive) DivPost.partial) st1 := applies_st1 _ _
example (x y z : BitVec 64) (call : CallTarget → M Ret) :
    Applies (fma_run x y z call [] (fun _ => .alive) DivPost.partial) st1 := applies_st1 _ _
example (x y z : BitVec 64) (call : CallTarget → M Ret) :
    Applies (muladd_run x y z call [] (fun _ => .alive) DivPost.partial) st1 := applies_st1 _ _
example (f : BitVec 32) (call : CallTarget → M Ret) :
    Applies (conv_run f call [] (fun _ => .alive) DivPost.partial) st1 := applies_st1 _ _
example (i : BitVec 32) (call : CallTarget → M Ret) :
    Applies (tof_run i call [] (fun _ => .alive) DivPost.partial) st1 := applies_st1 _ _

end Applies

end LLVM2Lean.Tests.IR.Logic.Float
