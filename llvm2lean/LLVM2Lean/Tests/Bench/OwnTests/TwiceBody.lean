import LLVM2Lean.Tests.Bench.B2.SumCaller

/-!
# B2 `twice`'s body through any callee contract

`twice` (`LLVM2Lean/Tests/Bench/B2/SumCaller.lean`) is one block: a `tail call` of the defined `sum`, a
`shl nsw` of the result by 1, and a `ret` under `twice`'s `range(i32 -2147483648, 2147483647)`.
Here the body is walked by `llvm_lvcgen` with the callee taken as any local triple of the call
(`hcall`) that keeps a state predicate `Φ`, from a frame owning no block, without the caller's
state: the call returns `x` and keeps `Φ` and any owned memory. The call costs that one
specification; the call instruction's other steps (the argument checks, the `tail` call's hide and
reveal of a frame that owns no block, the result's checks) are `IR/Own/CallBody.lean`'s.
`twice_body_of_generic` shows the hypotheses hold of `sum`'s contract kept at the call site
(`ltripleL_call_keep`). `SumCaller.lean`'s `twice_body_of` is the same walk with the caller's state
given back at the `ret` (`St.KeptR`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace BenchProofs.OwnTests.TwiceBody

open BenchProofs.B2 BenchProofs.B2.Sum BenchProofs.B2.SumCaller

section
variable {w : Who}

/-- **`twice`'s body through a contract of its call of `sum`**: the call returns `x` from a state of
`Φ` (which gives the frame owning no block and the pointer argument's check), keeping `Φ` and any
owned memory; `x` doubled does not overflow. The body returns `x + x`, keeps the owned memory `S`,
and has no outcome; it terminates. -/
theorem twice_body (a : Ptr) (n x : BitVec 32) (Φ : St → Prop)
    (S : MProp BlockId (BlockId × Nat) (Option Byte) Live) (call : CallTarget → M Ret)
    (hov : x.saddOverflow x = false)
    (htop : ∀ s, Φ s → TopFrameEmpty s.mem)
    (hptr : ∀ s, Φ s → PtrArgsOK s.mem [{ noundef := true }, { noundef := true }] a)
    (hcall : ∀ tys (G : MProp BlockId (BlockId × Nat) (Option Byte) Live)
      (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event),
      LTriple stL (call ⟨.fn 0, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩)
        (fun _ s _ q => Φ s ∧ (S ∗ G) q)
        (fun v _ s _ q => v = .ret (.int 32 (.val x)) ∧ Φ s ∧ (S ∗ G) q) QE DivPost.total) :
    LTriple stL (runBM (fnBody {} twiceMod call 1 twiceMod.f1) (0, args a n))
      (fun _ s _ q => Φ s ∧ S q)
      (fun v _ _ _ q => v = .ret (.int 32 (.val (x + x))) ∧ S q)
      (fun _ _ _ _ => False) DivPost.total := by
  have hsh : ((x <<< 1).sshiftRight 1 != x) = false := by simp [shl_one_nsw _ hov]
  refine (LTriple.runBM_total (cutL (args a n) Φ S) (fun _ => 0) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hΦ, hS⟩ => ⟨rfl, hΦ, hS⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutL, hsh] specs [hcall] using htop, hptr
    -- the `range` of `twice`'s result, and the result
    vcs_eq 2
    · simpa using inRange_double x
    · rw [shl_one_eq]
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h


/-- **`twice_body`'s hypotheses hold of the real callee**: its callee contract is
`sum_call_bytes` kept at the call site (`ltripleL_call_keep`), its state predicate `TFrB`. -/
theorem twice_body_of_generic (q : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32))
    (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs)
    (hov2 : (psum xs xs.length).saddOverflow (psum xs xs.length) = false) (s₀ : St) (m₀ : Mem)
    (hA : IntsOK m₀ 32 q 4 xs.length .read) (h0 : 0 ∉ s₀.active) :
    LTriple stL (runBM (fnBody {} twiceMod (Module.call {} twiceMod) 1 twiceMod.f1)
        (0, #[.ptr (.val q), .int 32 (.val n)]))
      (fun _ s _ r => TFrB s₀ m₀ q bs xs s ∧ ownArr q π bs r)
      (fun v _ _ _ r => v = .ret (.int 32 (.val (psum xs xs.length + psum xs xs.length))) ∧
        ownArr q π bs r)
      (fun _ _ _ _ => False) DivPost.total :=
  TwiceBody.twice_body q n _ (TFrB s₀ m₀ q bs xs) _ _ hov2 (fun _ h => h.frame)
    (fun _ h => h.ptrArgs hA) fun tys G QE =>
      ltripleL_call_keep (fun s h => ⟨by rw [h.inCall.active_eq]; simpa using h0, h.pass, h.kept,
        h.reads⟩) TFrB.keptR (sum_call_bytes_nf q π bs xs n hL hn hov tys m₀ hA) G QE

end

end BenchProofs.OwnTests.TwiceBody
