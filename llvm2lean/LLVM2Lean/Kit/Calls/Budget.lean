import LLVM2Lean.IR.Spec.Call
import LLVM2Lean.IR.Progress.Budget

/-!
# Calls under a stack budget: frame accounting, `SafeCallWithinAt`

The library's entry rules (`Spec.enterFn`, `Module.call_of_body_*`) hold under any stack budget,
with room for the callee's frame in their precondition (`FrameRoom`, `RoomFor`, `RoomOn`, `True`
without a budget). Besides the lifting (`safeCallWithinAt_of_safeCallAt`), which needs `StackBound`, an
invariant on every reachable configuration that no rule derives from a contract, the library gives
`SafeCallWithinAt` from a total-correctness contract under the budgeted configuration itself, where
each frame push charges `cfg.cost.push f` and the precondition says that it fits
(`safeCallWithinAt_of_triple`, `IR/Progress/Budget.lean`). This module gives what such a contract
needs for a recursive function, and the relational form (`safeCallWithinAt_of_contract`).

For a recursive function whose frames are bounded, the precondition is a room for `d` frames of at
most `k` bytes (`StackRoom b k d s`); the call's frame takes one of them (`StackRoom.fits`), its body
keeps the other `d - 1` for the calls it makes (`BudgetFrame.room`), and its return gives the stack
usage back (`St.Kept.used`, `BudgetFrame.exit`). The depth `d` is any function of the arguments and
ghosts: the recursion rules of `LLVM2Lean/ProofKit/Calls/Rel.lean` prove the contract family (as a
`RelContract` of `LLVM2Lean.Kit.Calls.Rec`).

**Which entry rules lead to `BudgetFrame`.** `BudgetFrame` states the frame's charge
(`BudgetFrame.used`), so `BudgetFrame.enter` needs the exact entered state: `(enterR …).2` from
`Module.call_of_body_argsR`, rewritten by `enterR_of_unrooted` (to `enterSt`) or `enterR_of_rooted`.
The form relative to the caller's state, `Module.call_of_body_unrooted`, gives the body `InCall` and
`InCallR`, which record the caller's usage in the frame (`usedAt`) but not the frame's charge: under
a budget it serves bodies that charge nothing (no call with a positive frame cost, no charged
`alloca`).

* `StackRoom`: room for `d` frames of at most `k` bytes; `fits`, `mono`, `kept`.
* `BudgetFrame`: what a function's blocks keep under a budget when they allocate nothing (its frame,
  its charge, its activation); `enter`, `kept`, `exit`, `room`, `activeOK`.
* `safeCallWithinAt_of_contract`: `SafeCallWithinAt` from a total contract under the budget, from the
  pinned state.
-/
namespace LLVMKit

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR

section
variable [Who]

/-! ## Frame accounting -/

/-- **Room for `d` frames of at most `k` bytes** in a budget of `b` bytes: the stack usage plus
`d * k` fits. A recursive call of depth `d` needs it, with `k` a bound on each frame's charge. -/
def StackRoom (b k d : Nat) (s : St) : Prop := s.mem.used + d * k ≤ b

/-- **What the blocks of a function `f` keep under a budget** when it allocates nothing, inside the
call from `s₀` (its frame recording the caller's usage, `InCall.usedAt`): its frame empty, its
charge on top of the caller's usage, and `f` active. -/
structure BudgetFrame (cfg : SemCfg) (f : FnId) (s₀ s : St) : Prop where
  /-- Inside the call from `s₀`: the caller's blocks, contents and activations, the caller's stack
  usage in the function's frame. -/
  inc : InCall s₀ s
  /-- The function's frame owns no block. -/
  top : TopFrameEmpty s.mem
  /-- The frame's charge on top of the caller's stack usage. -/
  used : s.mem.used = s₀.mem.used + cfg.cost.push f
  /-- The function is active, above the caller's active functions. -/
  active : s.active = f :: s₀.active

end

section
variable {w : Who}

/-! ## Frame accounting: lemmas -/

/-- One frame of a room of `d ≥ 1` frames takes the charge of any function whose frame costs at
most `k`. -/
theorem StackRoom.fits {cfg : SemCfg} {b k d : Nat} {s : St} (h : StackRoom b k d s) (hd : 0 < d)
    {f : FnId} (hk : cfg.cost.push f ≤ k) : s.mem.used + cfg.cost.push f ≤ b := by
  have hkd : k ≤ d * k := Nat.le_mul_of_pos_left k hd
  unfold StackRoom at h
  generalize d * k = D at h hkd
  omega

theorem StackRoom.mono {b k d d' : Nat} {s : St} (h : StackRoom b k d s) (hd : d' ≤ d) :
    StackRoom b k d' s :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right k hd) _) h

theorem StackRoom.kept {b k d : Nat} {s s' : St} (h : StackRoom b k d s) (hk : St.Kept s s') :
    StackRoom b k d s' := by
  unfold StackRoom at h ⊢; rw [hk.used]; exact h

theorem BudgetFrame.enter (cfg : SemCfg) (f : FnId) (a : FnAttrs) (s₀ : St) :
    BudgetFrame cfg f s₀ (enterSt cfg f a s₀) :=
  ⟨InCall.enter cfg f a s₀, enterSt_topFrameEmpty cfg f a s₀, rfl, rfl⟩

/-- A call that kept the state (its stack usage included, `St.Kept.used`) keeps the frame. -/
theorem BudgetFrame.kept {cfg : SemCfg} {f : FnId} {s₀ s s' : St} (h : BudgetFrame cfg f s₀ s)
    (hk : St.Kept s s') : BudgetFrame cfg f s₀ s' :=
  ⟨h.inc.kept hk, h.top.of_frames hk.frames, hk.used.trans h.used, hk.active.trans h.active⟩

/-- **The `ret` under a budget**: popping the function's frame gives the caller's state back,
its stack usage included (`InCall.exit`). -/
theorem BudgetFrame.exit {cfg : SemCfg} {f : FnId} {s₀ s : St} {m : Mem}
    (h : BudgetFrame cfg f s₀ s) (hp : s.mem.popFrame = .ok m) :
    St.Kept s₀
      (((s.setMem m).setActive (s.setMem m).active.tail).setActs (s.setMem m).acts.tail) :=
  h.inc.exit h.top hp

/-- **The room left to the body**: inside the call from a state with room for `d + 1` frames, the
function's frame (at most `k` bytes) leaves room for `d`. -/
theorem BudgetFrame.room {cfg : SemCfg} {f : FnId} {s₀ s : St} {b k d : Nat}
    (h : BudgetFrame cfg f s₀ s) (hr : StackRoom b k (d + 1) s₀) (hk : cfg.cost.push f ≤ k) :
    StackRoom b k d s := by
  unfold StackRoom at hr ⊢
  rw [h.used]
  rw [Nat.succ_mul] at hr
  generalize d * k = D at hr ⊢
  omega

theorem BudgetFrame.activeOK {cfg : SemCfg} {m : Module} {f : FnId} {s₀ s : St}
    (h : BudgetFrame cfg f s₀ s) (hf : f < m.funcs.size) (ha : activeOK m s₀) : activeOK m s :=
  fun g hg => by
    rw [h.active] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hf
    · exact ha g hg

/-! ## `SafeCallWithinAt` from a contract -/

/-- **`SafeCallWithinAt` from a relational contract** (the form `ProofKit.call_rec_rel` proves at
LLVM's call, `RelContract`): a total contract from the pinned state `s₀` under the budget, whose
precondition `P` holds of `s₀` (`safeCallWithinAt_of_triple`). -/
theorem safeCallWithinAt_of_contract {cfg : SemCfg} {b : Nat} {m : Module} {c : CallTarget}
    {s₀ : St} {P : SemM.Assn St Event} {Q : Ret → SemM.Assn St Event}
    (h : Triple (Module.call (cfg.withBudget (some b)) m c) (fun o s h => s = s₀ ∧ P o s h) Q ET)
    (hP : ∀ o, P o s₀ []) : SafeCallWithinAt cfg b m c s₀ :=
  safeCallWithinAt_of_triple (fun o => ⟨rfl, hP o⟩) h

end

end LLVMKit
