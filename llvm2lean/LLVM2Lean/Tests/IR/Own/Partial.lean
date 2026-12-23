import LLVM2Lean.IR.Own.Rec
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.Frontend.LLDef

/-!
# Partial correctness over owned memory: a straight-line function and a loop

Two partial theorems, `quot1` (a straight-line `sdiv`) and `sum` (a loop), proved as local triples
through the lens `stL` with no whole-state proof underneath, then read back as whole-state
statements with `Mem.Wf` at the call
(`IR/Own/Bridge.lean`). Each body is a control-flow graph proved by `LTriple.runBM_partial_of`:
one lemma per block at `BlockTripleP` (the cut map to `blockPostP`), no measure, any divergence
allowed (`DivPost.partial`); the call is its entry and body (`ltripleL_call_of_body`), the `ret`
the frame pop that gives the caller its state back (`ltripleL_popFrame_keptU`).

* `quot1 x y = x / y + 1` (signed): `sdiv` is UB on `y = 0` and on `INT_MIN / -1` (LangRef
  `sdiv`), so the contract assumes neither.
* `sum n = 0 + 1 + … + (n - 1)` (mod 2³²): one invariant at the loop header, on its block
  parameters.

Each contract and body applies at a concrete state (`Applies`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace LLVM2Lean.Tests.IR.Own.Partial

/-- What every block keeps: an empty frame inside the call from `s₀`. -/
abbrev Fr (s₀ s : St) : Prop := InCall s₀ s ∧ TopFrameEmpty s.mem

/-! ## A straight-line function -/

ll_def divmod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @quot1(i32 noundef %x, i32 noundef %y) {
  %q = sdiv i32 %x, %y
  %r = add i32 %q, 1
  ret i32 %r
}"

/-- The cut map of `quot1`: one block, its environment the arguments. -/
def cutQ (x y : BitVec 32) (s₀ : St) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.int 32 (.val x), .int 32 (.val y)] ∧ Fr s₀ s ∧ MProp.emp r
  | _, _, _, _, _ => False

/-- The postcondition of `quot1(x, y)` called from `s₀`. -/
abbrev PostQ (x y : BitVec 32) (s₀ : St) :
    Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event :=
  fun v _ s _ r => (v = .ret (.int 32 (.val (x.sdiv y + 1))) ∧ St.Kept s₀ s) ∧ MProp.emp r

section
variable {w : Who}

/-- The block: `sdiv` (its UB excluded by the hypotheses), `add`, `ret`. -/
theorem quot1_blk (x y : BitVec 32) (hy : y ≠ 0) (hov : ¬(x = BitVec.intMin 32 ∧ y = -1))
    (s₀ : St) (call : CallTarget → M Ret) (ρ : Env) :
    BlockTripleP stL (fnBody {} divmod call 0 divmod.f0) (cutQ x y s₀) (PostQ x y s₀)
      (fun _ _ _ _ => False) DivPost.partial (0, ρ) := by
  llvm_lvcgen [cutQ] specs [ltripleL_popFrame_keptU s₀ (Fr s₀) (fun _ h => h)]
    using And.right
  all_goals simp_all

/-- **`quot1` over owned memory, partial correctness**: from a caller state `s₀` whose active
functions are the module's, under `y ≠ 0` and no `INT_MIN / -1`, the call returns `x / y + 1` and
gives the caller its state back; any owned memory passes it. -/
theorem quot1_call (x y : BitVec 32) (hy : y ≠ 0) (hov : ¬(x = BitVec.intMin 32 ∧ y = -1))
    (tys : List Ty) :
    CallSpec (Module.call {} divmod ⟨.fn 0, [.int 32 (.val x), .int 32 (.val y)], tys, {}⟩)
      (fun s => activeOK divmod s) (fun v => v = .ret (.int 32 (.val (x.sdiv y + 1))))
      St.Kept MProp.emp (fun _ => MProp.emp) DivPost.partial := fun s₀ =>
  ltripleL_call_of_body (cfg := {}) (f := 0) (fn := divmod.f0) rfl rfl
    (A := fun s => s = s₀ ∧ activeOK divmod s)
    (fun _ hs => ⟨NorecOK.of_module rfl hs.2,
      .cons (Or.inl rfl) (.cons (Or.inl rfl) (.nil _ _)), trivial⟩)
    fun s₁ ⟨hs₁, _⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ rfl]
      exact (LTriple.runBM_partial_of (cutQ x y s₁) (PostQ x y s₁) (fun ⟨l, ρ⟩ => match l with
        | 0 => quot1_blk x y hy hov s₁ _ ρ
        | _ + 1 => LTriple.of_false fun _ _ _ _ h => h) _).pre
        fun _ _ _ _ ⟨hs, he⟩ => ⟨rfl, hs ▸ ⟨InCall.enter .., enterSt_topFrameEmpty ..⟩, he⟩

/-- **`quot1_spec`**, from the native contract, for a caller state
whose memory is well formed: under `y ≠ 0` and no `INT_MIN / -1`, no UB and the result. -/
theorem quot1_spec (x y : BitVec 32) (hy : y ≠ 0) (hov : ¬(x = BitVec.intMin 32 ∧ y = -1)) :
    ⦃fun _ s _ => s.active = [] ∧ s.mem.Wf⦄
      Module.call {} divmod ⟨.fn 0, [.int 32 (.val x), .int 32 (.val y)], [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val (x.sdiv y + 1))); EF⦄ :=
  triple_of_ltripleL_at (quot1_call x y hy hov []) fun _ s _ ⟨ha, hw⟩ =>
    ⟨s, ⟨hw, ⟨rfl, fun _ hg => by simp [ha] at hg⟩, own_emp _⟩, fun _ _ _ _ h => h.1⟩

/-- `quot1_call`'s precondition holds at a concrete caller state: the empty memory, no active
function. -/
example (tys : List Ty) :
    Applies (quot1_call (w := w) 7#32 2#32 (by decide) (by decide) tys { mem := Mem.empty })
      { mem := Mem.empty } :=
  fun _ _ => ⟨Mem.Wf.empty, own_mono (fun _ h => ⟨⟨rfl, fun _ hg => by simp at hg⟩, h⟩)
    (own_emp _)⟩

/-- `quot1_blk`'s precondition holds at the state entering `quot1(7, 2)` from it. -/
example :
    Applies (quot1_blk (w := w) 7#32 2#32 (by decide) (by decide) { mem := Mem.empty }
        (Module.call {} divmod) #[.int 32 (.val 7#32), .int 32 (.val 2#32)])
      (enterSt {} 0 {} { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨rfl, ⟨InCall.enter .., enterSt_topFrameEmpty ..⟩, h⟩) (own_emp _)⟩

end

/-! ## A loop -/

ll_def sumMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @sum(i32 noundef %n) {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i1, %body ]
  %s = phi i32 [ 0, %entry ], [ %s1, %body ]
  %c = icmp ult i32 %i, %n
  br i1 %c, label %body, label %done
body:
  %s1 = add i32 %s, %i
  %i1 = add i32 %i, 1
  br label %loop
done:
  ret i32 %s
}"

/-- `0 + 1 + … + (i - 1)`. -/
def sumTo : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo k + k

/-- The loop invariant at the header: `i ≤ n`, `s = sumTo i` (mod 2³²). -/
def Inv (n i s : BitVec 32) : Prop := i.toNat ≤ n.toNat ∧ s = BitVec.ofNat 32 (sumTo i.toNat)

/-- The cut map of `sum n` called from `s₀`. Labels: 0 `%entry`, 1 `%loop` (the invariant on its
parameters), 2 `%done`, 3 `%body`. No owned memory. -/
def cutS (n : BitVec 32) (s₀ : St) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, st, _, r => ρ = #[.int 32 (.val n)] ∧ Fr s₀ st ∧ MProp.emp r
  | (1, ρ), _, st, _, r => ∃ i s, ρ = #[.int 32 (.val n), .int 32 (.val i), .int 32 (.val s)] ∧
      Inv n i s ∧ Fr s₀ st ∧ MProp.emp r
  | (2, ρ), _, st, _, r => ∃ c, ρ = #[.int 32 (.val n), .int 32 (.val n),
      .int 32 (.val (BitVec.ofNat 32 (sumTo n.toNat))), c] ∧ Fr s₀ st ∧ MProp.emp r
  | (3, ρ), _, st, _, r => ∃ i s c, ρ = #[.int 32 (.val n), .int 32 (.val i), .int 32 (.val s),
      c] ∧ Inv n i s ∧ i.toNat < n.toNat ∧ Fr s₀ st ∧ MProp.emp r
  | _, _, _, _, _ => False

/-- The postcondition of `sum n` called from `s₀`. -/
abbrev PostS (n : BitVec 32) (s₀ : St) :
    Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event :=
  fun v _ s _ r => (v = .ret (.int 32 (.val (BitVec.ofNat 32 (sumTo n.toNat)))) ∧ St.Kept s₀ s) ∧
    MProp.emp r

/-- One step of the sum: `sumTo (i + 1) = sumTo i + i`, in `i32`. -/
theorem inv_step (n i s : BitVec 32) (hinv : Inv n i s) (hlt : i.toNat < n.toNat) :
    Inv n (i + 1) (s + i) := by
  obtain ⟨_, rfl⟩ := hinv
  have h1 : (i + 1).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add]; have := n.isLt; simp; omega
  refine ⟨by omega, ?_⟩
  rw [h1, sumTo, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- At the loop's exit the counter is `n`. -/
theorem inv_exit (n i s : BitVec 32) (hinv : Inv n i s) (hge : ¬i.toNat < n.toNat) :
    i = n ∧ s = BitVec.ofNat 32 (sumTo n.toNat) := by
  have : i = n := BitVec.eq_of_toNat_eq (by have := hinv.1; omega)
  subst this; exact ⟨rfl, hinv.2⟩

section
variable {w : Who}

/-- A block of `sum`, partial correctness. -/
abbrev BTS (n : BitVec 32) (s₀ : St) (call : CallTarget → M Ret) (j : Label × Env) : Prop :=
  BlockTripleP stL (fnBody {} sumMod call 0 sumMod.f0) (cutS n s₀) (PostS n s₀)
    (fun _ _ _ _ => False) DivPost.partial j

theorem sum_entry (n : BitVec 32) (s₀ : St) (call : CallTarget → M Ret) (ρ : Env) :
    BTS (w := w) n s₀ call (0, ρ) := by
  llvm_lvcgen [cutS, Inv]
  all_goals simp [sumTo]

theorem sum_header (n : BitVec 32) (s₀ : St) (call : CallTarget → M Ret) (ρ : Env) :
    BTS (w := w) n s₀ call (1, ρ) := by
  llvm_lvcgen [cutS]
  case bb3.right.right.left => simpa [BitVec.ult] using ‹i.ult n = true›
  case bb2.left =>
    obtain ⟨rfl, rfl⟩ := inv_exit n _ _ ‹Inv n i _›
      (by simpa [BitVec.ult] using ‹¬i.ult n = true›)
    exact ⟨_, by simp [Env.jump]; rfl⟩

theorem sum_body (n : BitVec 32) (s₀ : St) (call : CallTarget → M Ret) (ρ : Env) :
    BTS (w := w) n s₀ call (3, ρ) := by
  llvm_lvcgen [cutS]
  all_goals exact inv_step n _ _ ‹_› ‹_›

theorem sum_exit (n : BitVec 32) (s₀ : St) (call : CallTarget → M Ret) (ρ : Env) :
    BTS (w := w) n s₀ call (2, ρ) := by
  llvm_lvcgen [cutS] specs [ltripleL_popFrame_keptU s₀ (Fr s₀) (fun _ h => h)] using And.right

/-- **`sum`'s body**, partial correctness: the blocks assembled by `LTriple.runBM_partial_of`. -/
theorem sum_body_all (n : BitVec 32) (s₀ : St) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} sumMod call 0 sumMod.f0) (0, #[.int 32 (.val n)]))
      (fun _ s _ r => Fr s₀ s ∧ MProp.emp r) (PostS n s₀) (fun _ _ _ _ => False)
      DivPost.partial :=
  (LTriple.runBM_partial_of (cutS n s₀) (PostS n s₀) (fun ⟨l, ρ⟩ => match l with
    | 0 => sum_entry n s₀ call ρ
    | 1 => sum_header n s₀ call ρ
    | 2 => sum_exit n s₀ call ρ
    | 3 => sum_body n s₀ call ρ
    | _ + 4 => LTriple.of_false fun _ _ _ _ h => h) _).pre
    fun _ _ _ _ ⟨hf, he⟩ => ⟨rfl, hf, he⟩

/-- **`sum` over owned memory, partial correctness**: from a caller state `s₀` whose active
functions are the module's, the call returns `0 + 1 + … + (n - 1)` (mod 2³²) and gives the caller
its state back; any owned memory passes it. -/
theorem sum_call (n : BitVec 32) (tys : List Ty) :
    CallSpec (Module.call {} sumMod ⟨.fn 0, [.int 32 (.val n)], tys, {}⟩)
      (fun s => activeOK sumMod s)
      (fun v => v = .ret (.int 32 (.val (BitVec.ofNat 32 (sumTo n.toNat))))) St.Kept MProp.emp
      (fun _ => MProp.emp) DivPost.partial := fun s₀ =>
  ltripleL_call_of_body (cfg := {}) (f := 0) (fn := sumMod.f0) rfl rfl
    (A := fun s => s = s₀ ∧ activeOK sumMod s)
    (fun _ hs => ⟨NorecOK.of_module rfl hs.2, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
    fun s₁ ⟨hs₁, _⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ rfl]
      exact (sum_body_all n s₁ _).pre fun _ _ _ _ ⟨hs, he⟩ =>
        ⟨hs ▸ ⟨InCall.enter .., enterSt_topFrameEmpty ..⟩, he⟩

/-- **`sum_spec`**, from the native contract, for a caller state whose
memory is well formed: `sum n = 0 + 1 + … + (n - 1)` (mod 2³²), partial correctness. -/
theorem sum_spec (n : BitVec 32) :
    ⦃fun _ st _ => st.active = [] ∧ st.mem.Wf⦄
      Module.call {} sumMod ⟨.fn 0, [.int 32 (.val n)], [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val (BitVec.ofNat 32 (sumTo n.toNat)))); EF⦄ :=
  triple_of_ltripleL_at (sum_call n []) fun _ s _ ⟨ha, hw⟩ =>
    ⟨s, ⟨hw, ⟨rfl, fun _ hg => by simp [ha] at hg⟩, own_emp _⟩, fun _ _ _ _ h => h.1⟩

/-- `sum_call`'s precondition holds at a concrete caller state: the empty memory, no active
function. -/
example (n : BitVec 32) (tys : List Ty) :
    Applies (sum_call (w := w) n tys { mem := Mem.empty }) { mem := Mem.empty } :=
  fun _ _ => ⟨Mem.Wf.empty, own_mono (fun _ h => ⟨⟨rfl, fun _ hg => by simp at hg⟩, h⟩)
    (own_emp _)⟩

/-- `sum_body_all`'s precondition holds at the state entering `sum(n)` from it. -/
example (n : BitVec 32) :
    Applies (sum_body_all (w := w) n { mem := Mem.empty } (Module.call {} sumMod))
      (enterSt {} 0 {} { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨⟨InCall.enter .., enterSt_topFrameEmpty ..⟩, h⟩) (own_emp _)⟩

/-- `sum_entry`'s precondition holds at the state entering `sum(n)` from the empty caller state. -/
example (n : BitVec 32) :
    Applies (sum_entry (w := w) n { mem := Mem.empty } (Module.call {} sumMod) #[.int 32 (.val n)])
      (enterSt {} 0 {} { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨rfl, ⟨InCall.enter .., enterSt_topFrameEmpty ..⟩, h⟩) (own_emp _)⟩

/-- `sum_body`'s precondition holds there at `n = 2`, the loop's first iteration. -/
example :
    Applies (sum_body (w := w) 2#32 { mem := Mem.empty } (Module.call {} sumMod)
        #[.int 32 (.val 2#32), .int 32 (.val 0#32), .int 32 (.val 0#32), .int 1 (.val 1#1)])
      (enterSt {} 0 {} { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨0#32, 0#32, _, rfl, ⟨by decide, by simp [sumTo]⟩, by decide,
      ⟨InCall.enter .., enterSt_topFrameEmpty ..⟩, h⟩) (own_emp _)⟩

/-- `sum_exit`'s precondition holds there at `n = 2`, the loop's exit. -/
example :
    Applies (sum_exit (w := w) 2#32 { mem := Mem.empty } (Module.call {} sumMod)
        #[.int 32 (.val 2#32), .int 32 (.val 2#32),
          .int 32 (.val (BitVec.ofNat 32 (sumTo (2#32).toNat))), .int 1 (.val 0#1)])
      (enterSt {} 0 {} { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨_, rfl, ⟨InCall.enter .., enterSt_topFrameEmpty ..⟩, h⟩) (own_emp _)⟩

/-- `sum_header`'s precondition holds at the loop's first entry from that state, `i = s = 0`. -/
example (n : BitVec 32) :
    Applies (sum_header (w := w) n { mem := Mem.empty } (Module.call {} sumMod)
        #[.int 32 (.val n), .int 32 (.val 0#32), .int 32 (.val 0#32)])
      (enterSt {} 0 {} { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨0#32, 0#32, rfl, ⟨by simp, by simp [sumTo]⟩,
      ⟨InCall.enter .., enterSt_topFrameEmpty ..⟩, h⟩) (own_emp _)⟩

end

end LLVM2Lean.Tests.IR.Own.Partial
