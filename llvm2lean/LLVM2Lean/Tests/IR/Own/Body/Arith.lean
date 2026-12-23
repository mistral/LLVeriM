import LLVM2Lean.Tests.IR.Own.Body.OneBlock
import LLVM2Lean.Frontend.LLDef

/-!
# Straight-line arithmetic in body mode: a UB precondition, a literal shift, a no-overflow fact

One-block functions with no memory access, each block walked by `llvm_bwalk` in body mode
(`LLVM2Lean/Tests/IR/Own/Body/OneBlock.lean`: no atom, the facts "inside the call from `s₀`, an innermost
frame owning no block", the `ret` by `body_popFrame_keptU`), the body by `LTriple.runBM_body`, the
call by `ltripleL_call_of_body`:

* `quot1 x y = x / y + 1` (signed): `sdiv` is UB on `y = 0` and on `INT_MIN / -1` (LangRef `sdiv`);
  the contract assumes neither, and the walk leaves the UB condition as a VC;
* `half x = x >> 1` (`lshr` by the literal `1`): the walk leaves the shift as `IBinOp.eval` (it
  does not decide the out-of-range test); the VC closes by `rfl`, the test reducing on the closed
  literal;
* `inc m = m + 1` (`add nsw`): the walk runs no solver, so a no-overflow fact passed by `using`
  (stated with the `OfNat` literal `1`) does not decide the flag's poison: the `add nsw` stays
  `IBinOp.eval` after the walk (`inc_blk_using`), and the VC closes from the fact
  (`Logic.eval_add`).

Each body applies at a concrete state (`Applies`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace LLVM2Lean.Tests.IR.Own.Body.Arith

open OneBlock

section
variable {w : Who}

/-! ## `half`: a shift by a literal -/

ll_def shr "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @half(i32 noundef %x) {
  %h = lshr i32 %x, 1
  ret i32 %h
}"

/-- `half`'s block: the walk leaves `lshr x, 1` as `IBinOp.eval`; the VC closes by `rfl`, the
out-of-range test on the literal `1` reducing, the result `x >>> 1`. -/
theorem half_blk (x : BitVec 32) (s₀ : St) (call : CallTarget → M Ret) (R : LProp) :
    BB1 shr 0 shr.f0 s₀ #[.int 32 (.val x)] (.int 32 (.val (x >>> 1))) call R := by
  llvm_bwalk [LTriple.bodySpec0 (body_popFrame_keptU s₀ (Fr s₀) (fun _ h => h) DivPost.total)
    R []]
  all_goals rename_i hb
  -- the walk leaves the shift undecided (`IBinOp.eval .lshr` remains: the VC does not close at
  -- reducible transparency); it closes by `rfl`, `shiftOOR 1#32` reducing on the closed literal
  fail_if_success exact hb.toPost (by with_reducible rfl)
  exact hb.toPost rfl

/-! ## `quot1`: a UB precondition -/

ll_def divmod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @quot1(i32 noundef %x, i32 noundef %y) {
  %q = sdiv i32 %x, %y
  %r = add i32 %q, 1
  ret i32 %r
}"

theorem quot1_blk (x y : BitVec 32) (hy : y ≠ 0) (hov : ¬(x = BitVec.intMin 32 ∧ y = -1))
    (s₀ : St) (call : CallTarget → M Ret) (R : LProp) :
    BB1 divmod 0 divmod.f0 s₀ #[.int 32 (.val x), .int 32 (.val y)]
      (.int 32 (.val (x.sdiv y + 1))) call R := by
  llvm_bwalk [LTriple.bodySpec0 (body_popFrame_keptU s₀ (Fr s₀) (fun _ h => h) DivPost.total)
    R []]
  case vc1 =>
    rename_i hc
    exfalso
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with h | ⟨h1, h2⟩
    · exact hy h
    · exact hov ⟨h1, h2⟩
  case vc2 => rename_i hb; exact hb.toPost (by llvm_simp)

/-! ## `inc`: a no-overflow fact with an `OfNat` literal -/

ll_def inc "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @inc(i32 noundef %m) {
  %r = add nsw i32 %m, 1
  ret i32 %r
}"

theorem inc_blk (m : BitVec 32) (hm : m.saddOverflow 1 = false) (s₀ : St)
    (call : CallTarget → M Ret) (R : LProp) :
    BB1 inc 0 inc.f0 s₀ #[.int 32 (.val m)] (.int 32 (.val (m + 1))) call R := by
  have hm' : m.saddOverflow 1#32 = false := hm
  llvm_bwalk [LTriple.bodySpec0 (body_popFrame_keptU s₀ (Fr s₀) (fun _ h => h) DivPost.total)
    R []]
  rename_i hb
  exact hb.toPost (by rw [Logic.eval_add, hm']; rfl)

/-- `inc`'s block with the fact passed to the walk by `using`, in the `OfNat` form: the walk leaves
the `add nsw` undecided (the VC does not close by `rfl`), and the fact closes it after the walk. -/
theorem inc_blk_using (m : BitVec 32) (hm : m.saddOverflow 1 = false) (s₀ : St)
    (call : CallTarget → M Ret) (R : LProp) :
    BB1 inc 0 inc.f0 s₀ #[.int 32 (.val m)] (.int 32 (.val (m + 1))) call R := by
  llvm_bwalk [LTriple.bodySpec0 (body_popFrame_keptU s₀ (Fr s₀) (fun _ h => h) DivPost.total)
    R []] using hm
  rename_i hb
  fail_if_success exact hb.toPost rfl
  have hm' : m.saddOverflow 1#32 = false := hm
  exact hb.toPost (by rw [Logic.eval_add, hm']; rfl)

/-! ## Bodies, the call of `quot1`, and their `Applies` -/

/-- The state entering a call of function `0` from the empty memory with nothing active. -/
abbrev s₁ : St := enterSt {} 0 {} { mem := Mem.empty }

/-- `half`'s body. -/
theorem half_body (x : BitVec 32) (s₀ : St) (call : CallTarget → M Ret) :
    Body1 shr 0 shr.f0 s₀ #[.int 32 (.val x)] (.int 32 (.val (x >>> 1))) call :=
  body1 fun R => half_blk x s₀ call R

/-- `inc`'s body, under its no-overflow fact. -/
theorem inc_body (m : BitVec 32) (hm : m.saddOverflow 1 = false) (s₀ : St)
    (call : CallTarget → M Ret) :
    Body1 inc 0 inc.f0 s₀ #[.int 32 (.val m)] (.int 32 (.val (m + 1))) call :=
  body1 fun R => inc_blk m hm s₀ call R

/-- `quot1`'s body, under its UB precondition. -/
theorem quot1_body (x y : BitVec 32) (hy : y ≠ 0) (hov : ¬(x = BitVec.intMin 32 ∧ y = -1))
    (s₀ : St) (call : CallTarget → M Ret) :
    Body1 divmod 0 divmod.f0 s₀ #[.int 32 (.val x), .int 32 (.val y)]
      (.int 32 (.val (x.sdiv y + 1))) call :=
  body1 fun R => quot1_blk x y hy hov s₀ call R

/-- `half_body` applies at the state entering `half(5)` from the empty memory. -/
example (call : CallTarget → M Ret) :
    Applies (half_body (w := w) 5#32 { mem := Mem.empty } call) s₁ :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨fr_enter .., h⟩) (own_emp _)⟩

/-- `inc_body` applies at the state entering `inc(41)`. -/
example (call : CallTarget → M Ret) :
    Applies (inc_body (w := w) 41#32 (by decide) { mem := Mem.empty } call) s₁ :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨fr_enter .., h⟩) (own_emp _)⟩

/-- `quot1_body` applies at the state entering `quot1(7, 2)`. -/
example (call : CallTarget → M Ret) :
    Applies (quot1_body (w := w) 7#32 2#32 (by decide) (by decide) { mem := Mem.empty } call)
      s₁ :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨fr_enter .., h⟩) (own_emp _)⟩

/-- **`quot1` over owned memory, total correctness**: from a caller state `s₀` whose active
functions are the module's, under `y ≠ 0` and no `INT_MIN / -1`, the call returns `x / y + 1` and
gives the caller its state back; any owned memory passes it. The body in body mode. -/
theorem quot1_call (x y : BitVec 32) (hy : y ≠ 0) (hov : ¬(x = BitVec.intMin 32 ∧ y = -1))
    (tys : List Ty) :
    CallSpec (Module.call {} divmod ⟨.fn 0, [.int 32 (.val x), .int 32 (.val y)], tys, {}⟩)
      (fun s => activeOK divmod s) (fun v => v = .ret (.int 32 (.val (x.sdiv y + 1))))
      St.Kept MProp.emp (fun _ => MProp.emp) DivPost.total := fun s₀ =>
  ltripleL_call_of_body (cfg := {}) (f := 0) (fn := divmod.f0) rfl rfl
    (A := fun s => s = s₀ ∧ activeOK divmod s)
    (fun _ hs => ⟨NorecOK.of_module rfl hs.2,
      .cons (Or.inl rfl) (.cons (Or.inl rfl) (.nil _ _)), trivial⟩)
    fun s₂ ⟨hs₂, _⟩ => by
      subst hs₂
      rw [enterR_of_unrooted s₂ rfl]
      exact (quot1_body x y hy hov s₂ _).pre fun _ _ _ _ ⟨hs, he⟩ => ⟨hs ▸ fr_enter 0 {} s₂, he⟩

/-- **`quot1` terminates** with `x / y + 1` and no UB, for a caller state whose memory is well
formed (the whole-state statement, total, with `Mem.Wf`). -/
theorem quot1_total (x y : BitVec 32) (hy : y ≠ 0) (hov : ¬(x = BitVec.intMin 32 ∧ y = -1)) :
    ⦃fun _ s _ => s.active = [] ∧ s.mem.Wf⦄
      Module.call {} divmod ⟨.fn 0, [.int 32 (.val x), .int 32 (.val y)], [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val (x.sdiv y + 1))); ET⦄ :=
  triple_of_ltripleL_at (quot1_call x y hy hov []) fun _ s _ ⟨ha, hw⟩ =>
    ⟨s, ⟨hw, ⟨rfl, fun _ hg => by simp [ha] at hg⟩, own_emp _⟩, fun _ _ _ _ h => h.1⟩

/-- `quot1_call`'s precondition holds at the empty memory with nothing active. -/
example (tys : List Ty) :
    Applies (quot1_call (w := w) 7#32 2#32 (by decide) (by decide) tys { mem := Mem.empty })
      { mem := Mem.empty } :=
  fun _ _ => ⟨Mem.Wf.empty, own_mono (fun _ h => ⟨⟨rfl, fun _ hg => by simp at hg⟩, h⟩)
    (own_emp _)⟩

end

end LLVM2Lean.Tests.IR.Own.Body.Arith
