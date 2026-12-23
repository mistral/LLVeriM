import LLVM2Lean

/-!
# `safe_div` has no undefined behaviour on any input

The worked example of the package's `README.md` ("Proving a property"); it imports the package's
root, `LLVM2Lean`, as a project that requires the package does. `safe_div`'s `udiv` would be undefined
behaviour on a zero divisor, which the `select` before it rules out. The contract, for every input,
in the three steps of `LLVM2Lean/Tests/CaseStudies/Ported/F1/Midpoint.lean`: the body walked in body
mode (`llvm_bwalk`), the call by the entry rule of a function that roots no argument
(`ltripleL_call_unrooted`), the whole-state triple from it (`llvm_from_native`).
-/

open Std.WP FVM FVM.Memory LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace LLVM2Lean.Tests.IR.Own.SafeDiv

ll_def divMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @safe_div(i32 noundef %n, i32 noundef %d) {
entry:
  %z = icmp eq i32 %d, 0
  %e = select i1 %z, i32 1, i32 %d
  %q = udiv i32 %n, %e
  ret i32 %q
}
"

/-- The arguments of a call of `safe_div`. -/
def args (n d : BitVec 32) : List Val := [.int 32 (.val n), .int 32 (.val d)]

/-- What `safe_div` computes: `n / d`, or `n` when `d` is zero. -/
def quot (n d : BitVec 32) : BitVec 32 := if d = 0 then n else n / d

#guard quot 7 2 == 3 && quot 7 0 == 7

/-- The result `quot n d`, the caller's state kept. -/
abbrev Post (n d : BitVec 32) (s₀ : St) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 32 (.val (quot n d))) ∧ St.Kept s₀ s

/-- Inside the call from `s₀`, the innermost frame owning no block. -/
abbrev InK (s₀ s : St) : Prop := InCall s₀ s ∧ TopFrameEmpty s.mem

section
variable {w : Who}

/-- **The body**, one block, walked by `llvm_bwalk`, with the arm the `select` takes as a fact. The
walk leaves two goals: the `udiv`'s undefined behaviour (`vc1`), refuted, and the result (`vc2`). -/
theorem body (s₀ : St) (mdl : Module) (g : FnId) (n d : BitVec 32) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g divMod.f0) (0, (args n d).toArray))
      (fun _ s _ r => InK s₀ s ∧ MProp.emp r)
      (fun v o s h r => Post n d s₀ v o s h ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  have he : PVal.selectWith (Val.poisonOf (.int 32)) (.val (BitVec.ofBool (d == 0#32)))
      (Val.int 32 (.val 1#32)) (Val.int 32 (.val d)) =
      .int 32 (.val (if d = 0 then 1 else d)) := by
    rw [selectWith_ofBool]; split <;> simp_all
  refine LTriple.runBM_one_body (As := []) fun R => ?_
  simp only [args]
  llvm_bwalk [LTriple.bodySpec0 (body_popFrame_keptU s₀ (InK s₀) (fun _ h => h) DivPost.total)
    R []] using he
  case vc1 => rename_i hz; exfalso; split at hz <;> simp_all
  case vc2 =>
    rename_i hb
    exact hb.toPost (by
      unfold quot; split <;> simp_all [IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits])

/-- **The call**, by the entry rule of a function that roots no argument. -/
theorem call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some divMod.f0)
    (n d : BitVec 32) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args n d, tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active) ∧ MProp.emp r)
      (fun v o s h r => Post n d s₀ v o s h ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_unrooted (cfg := {}) hg rfl rfl (A := fun s => s = s₀ ∧ g ∉ s.active)
    (fun _ hs => ⟨NorecOK.of_not_mem hs.2, .cons (Or.inl rfl) (.cons (Or.inl rfl) (.nil _ _)),
      trivial⟩)
    fun _ ⟨hs, _⟩ => by subst hs; exact body _ mdl g n d _

/-- **`safe_div`'s contract, for every `n` and `d`**: in any module whose function `g` is
`safe_div`, from a caller state where it is not active and the memory is well formed, the call
returns `quot n d` and keeps the caller's state; `ET` excludes every other outcome: no undefined
behaviour, no `unsupported`, no divergence. -/
theorem safe_div_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some divMod.f0)
    (n d : BitVec 32) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args n d, tys, {}⟩
    ⦃Post n d s₀; ET⦄ := by
  llvm_from_native (call mdl g hg n d tys s₀)

end

end LLVM2Lean.Tests.IR.Own.SafeDiv
