import LLVM2Lean.Tests.Bench.B2.SumCaller
import LLVM2Lean.IR.Own.BodyCalls
import LLVM2Lean.IR.Own.BodyWalk

/-!
# A call to a defined function in body mode

`twice` (`LLVM2Lean/Tests/Bench/B2/SumCaller.lean`) calls `sum` on the array it received and doubles the
result. Its one block is walked in body mode: the call through `sum`'s contract
(`sum_call_bytes_nf`) as a body spec (`LTriple.bodySpecCallAt`, Core; `body_call_keepE`, the glue
that keeps the caller's facts `TFrB` across the call by the contract's `St.KeptR`), the array's atom
named by its position and given back at it; the `ret` through `body_popFrame_kept`. The contract is
`twice_body`'s statement, proved again from the body.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MemModel MProp BenchProofs.B2.Sum BenchProofs.B2.SumCaller

set_option experimental.vcgen true

namespace BenchProofs.OwnTests.Body.Call

/-- The measure: one block, no jump. -/
def μ (_ : Label × Env) : Nat := 0

section
variable [Who]

/-- The cut map: the entry only, the body's state over the array's bytes. -/
abbrev cutT (s₀ : St) (m₀ : Mem) (q : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32))
    (n : BitVec 32) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.ptr (.val q), .int 32 (.val n)]) ∧
    Body stL R [ownArr q π bs] (TFrB s₀ m₀ q bs xs) s

/-- **`twice`'s block in body mode** at the frame `R`. -/
abbrev BB (s₀ : St) (m₀ : Mem) (q : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32))
    (n : BitVec 32) (R : LProp) : Prop :=
  ⦃fun _ s _ => Body stL R [ownArr q π bs] (TFrB s₀ m₀ q bs xs) s⦄
    fnBody {} twiceMod (Module.call {} twiceMod) 1 twiceMod.f1 (0, #[.ptr (.val q), .int 32 (.val n)])
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret (.int 32 (.val (psum xs xs.length + psum xs xs.length))) ∧ St.KeptR s₀ s) ∧
        ownArr q π bs r) (stL.get s);
    (fun j' => ⌜μ j' < μ (0, #[.ptr (.val q), .int 32 (.val n)])⌝ ⊓
      cutT s₀ m₀ q π bs xs n R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}
variable (q : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32)) (n : BitVec 32)
  (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs)
  (hov2 : (psum xs xs.length).saddOverflow (psum xs xs.length) = false) (s₀ : St) (m₀ : Mem)
  (hA : IntsOK m₀ 32 q 4 xs.length .read) (h0 : 0 ∉ s₀.active) (R : LProp)

include hL hn hov hov2 hA h0 in
/-- `twice`'s block, walked by `llvm_bwalk`. -/
theorem blk0B : BB s₀ m₀ q π bs xs n R := by
  have hsh : ((psum xs xs.length <<< 1).sshiftRight 1 != psum xs xs.length) = false := by
    simp [shl_one_nsw _ hov2]
  have hshl : IBinOp.shl.eval { nsw := true } (PVal.val (psum xs xs.length)) (PVal.val 1#32) =
      PVal.val (psum xs xs.length + psum xs xs.length) := by
    rw [Logic.eval_shl]
    have h1 : (1#32).toNat = 1 := rfl
    have h2 : IBinOp.shiftOOR (1#32) = false := by decide
    rw [h1, h2, hsh]
    simp [shl_one_eq]
  -- The callee makes no claim about its result that its caller judges (`CalleeLate`).
  have hl0 : ∀ vs, CalleeLate.of twiceMod vs false (.fn 0) = {} := fun _ => rfl
  llvm_bwalk [LTriple.bodySpecCallAtLit (body_call_keepE (Φ := TFrB s₀ m₀ q bs xs)
      (fun s h => ⟨by rw [h.inCall.active_eq]; simpa using h0, h.pass, h.kept, h.reads⟩)
      TFrB.keptR (fun s₀' => sum_call_bytes_nf (w := w) q π bs xs n hL hn hov _ m₀ hA s₀'))
      R [ownArr q π bs] [ownArr q π bs] [] [] rfl rfl _ (fun _ _ _ _ => False)
      (fun _ _ _ _ h => h),
    LTriple.bodySpec0 (body_popFrame_kept (w := w) s₀ (TFrB s₀ m₀ q bs xs)
      (fun _ h => h.toInCallKept) DivPost.total) R [ownArr q π bs]]
    using hl0, hsh
  all_goals rename_i hb
  case vc1 =>
    first
      | exact hb.facts.ptrArgs hA
      | (obtain ⟨-, k, hk, -⟩ := hb.facts.kept.room hA.1
         exact (PtrArgsOK.plain_iff rfl).2 ⟨k.addr + q.off, by simp [Mem.addrOf, hk]⟩)
  case vc2 => exact hb.facts.frame
  case vc3 => exact hb.facts.frame
  case vc4 =>
    refine ⟨rfl, fun _ => by rw [hshl]; simp, fun b hb' => ?_⟩
    rw [hshl] at hb'
    cases hb'
    have := inRange_double (psum xs xs.length)
    rw [shl_one_eq] at this
    simpa using this
  case vc5 => exact hb.toPost1 (by rw [hshl])

include hL hn hov hov2 hA h0 in
/-- **`twice`'s body inside the call from `s₀`**, in body mode: `twice_body`'s statement, from the
block walked by `llvm_bwalk`. -/
theorem twice_bodyBW : LTriple stL (runBM (fnBody {} twiceMod (Module.call {} twiceMod) 1
      twiceMod.f1) (0, #[.ptr (.val q), .int 32 (.val n)]))
      (fun _ s _ r => TFrB s₀ m₀ q bs xs s ∧ ownArr q π bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (psum xs xs.length + psum xs xs.length))) ∧
        St.KeptR s₀ s) ∧ ownArr q π bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (cutT s₀ m₀ q π bs xs n) μ _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (blk0B q π bs xs n hL hn hov hov2 s₀ m₀ hA h0 R).le_wp o s hi hb

end

#print axioms twice_bodyBW

end BenchProofs.OwnTests.Body.Call
