import LLVM2Lean.IR.Own.Rec
import LLVM2Lean.IR.Own.CallBody
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.Frontend.LLDef

/-!
# A recursive function over integers, by the call-level recursion rules

`tri n = 0 + 1 + … + n` (mod 2³²), by recursion on `n - 1`. Its contract is a `CallSpec`
(`IR/Own/Rec.lean`): from a caller state `s₀` whose active functions are the module's, the call
returns `tri n` and gives the caller its state back (`St.Kept s₀`), with no owned memory and any
owned memory framed.

* **Total** (`tri_call`): `ltripleL_call_rec_keep_total` with the measure `n`; the body
  (`tri_body`) walks each block once by `llvm_lvcgen`, the recursive call through the assumed
  contract at its call site (`ltripleL_call_keep`), its decrease `(n - 1) < n` a VC there.
* **Partial** (`tri_call_partial`): `ltripleL_call_rec_keep` by fixpoint induction, the body at an
  approximant `X` of the meaning of calls (`ltripleL_init_of_body`, `LTriple.runBM_partial_of`,
  blocks at `BlockTripleP`), the recursive call through `X`'s contract: no measure.

Each contract and body applies at a concrete state (`Applies`): the empty memory, no active
function, and the state entering the call from it.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace LLVM2Lean.Tests.IR.Own.Recursion

ll_def triMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @tri(i32 noundef %n) {
entry:
  %c = icmp eq i32 %n, 0
  br i1 %c, label %zero, label %rec
zero:
  ret i32 0
rec:
  %m = sub i32 %n, 1
  %r = call i32 @tri(i32 noundef %m)
  %s = add i32 %r, %n
  ret i32 %s
}"

/-- `0 + 1 + … + (k - 1)`. -/
def sumTo : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo k + k

/-- `0 + 1 + … + n` (mod 2³²). -/
def triV (n : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (sumTo (n.toNat + 1))

/-- The recursion step: `tri (n - 1) + n = tri n` for `n ≠ 0`. -/
theorem tri_step (n : BitVec 32) (hn : n ≠ 0) : triV (n - 1#32) + n = triV n := by
  have hpos : 0 < n.toNat := by
    rcases Nat.eq_zero_or_pos n.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hn
    · exact h
  have h1 : (n - 1#32).toNat + 1 = n.toNat := by
    rw [BitVec.toNat_sub]; have := n.isLt; simp; omega
  unfold triV
  rw [h1, sumTo, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The logical call `tri(n)`: the argument and the call site's types. -/
abbrev Arg := BitVec 32 × List Ty

/-- The call of a logical call. -/
abbrev call (a : Arg) : CallTarget := ⟨.fn 0, [.int 32 (.val a.1)], a.2, {}⟩

/-- The result's fact. -/
abbrev Res (n : BitVec 32) (v : Ret) : Prop := v = .ret (.int 32 (.val (triV n)))

/-- What every block keeps: an empty frame inside the call from `s₀`, `tri` on top. -/
structure Fr (s₀ s : St) : Prop where
  top : TopFrameEmpty s.mem
  inc : InCall s₀ s
  active : s.active = 0 :: s₀.active

theorem Fr.kept {s₀ s s' : St} (h : Fr s₀ s) (hk : St.Kept s s') : Fr s₀ s' := by
  obtain ⟨fr, frs, hf, he⟩ := h.top
  exact ⟨⟨fr, frs, hk.frames.trans hf, he⟩, h.inc.kept hk, hk.active.trans h.active⟩

theorem Fr.activeOK {s₀ s : St} (hfr : Fr s₀ s) (ha : activeOK triMod s₀) : activeOK triMod s :=
  fun g hg => by
    rw [hfr.active] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · decide
    · exact ha g hg

theorem Fr.enter {s₀ : St} : Fr s₀ (enterSt {} 0 {} s₀) :=
  ⟨enterSt_topFrameEmpty .., InCall.enter .., rfl⟩

/-- The cut map of the activation `tri n` called from `s₀`. Labels: 0 `%entry`, 1 `%rec`,
2 `%zero`. No owned memory. -/
def cut (n : BitVec 32) (s₀ : St) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.int 32 (.val n)] ∧ Fr s₀ s ∧ MProp.emp r
  | (1, ρ), _, s, _, r => ∃ c, ρ = #[.int 32 (.val n), c] ∧ n ≠ 0 ∧ Fr s₀ s ∧ MProp.emp r
  | (2, ρ), _, s, _, r => ∃ c, ρ = #[.int 32 (.val n), c] ∧ n = 0 ∧ Fr s₀ s ∧ MProp.emp r
  | _, _, _, _, _ => False

/-- The block measure: the entry above the two exits. -/
def μ : Label × Env → Nat
  | (0, _) => 1
  | _ => 0

section
variable {w : Who}

/-! ## Total correctness -/

/-- **`tri`'s body inside the call from `s₀`**, given the contract of every call below `n`: it
returns `tri n` and gives the caller its state back. -/
theorem tri_body (n : BitVec 32) (s₀ : St) (ha : activeOK triMod s₀)
    (hC : ∀ m tys, CallSpec (Module.call {} triMod ⟨.fn 0, [.int 32 (.val m)], tys, {}⟩)
      (fun s => m.toNat < n.toNat ∧ activeOK triMod s)
      (fun v => v = .ret (.int 32 (.val (triV m)))) St.Kept MProp.emp (fun _ => MProp.emp)
      DivPost.total) :
    LTriple stL (runBM (fnBody {} triMod (Module.call {} triMod) 0 triMod.f0)
        (0, #[.int 32 (.val n)]))
      (fun _ s _ r => Fr s₀ s ∧ MProp.emp r)
      (fun v _ s _ r => (Res n v ∧ St.Kept s₀ s) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cut n s₀) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hf, he⟩ => ⟨rfl, hf, he⟩
  match l with
  | 0 =>
    llvm_lvcgen [cut]
    vcs_eq 2
    all_goals first
      | (simp [μ]; done)
      | simpa using ‹(n == 0#32) = true›
      | simpa using ‹¬(n == 0#32) = true›
  | 1 =>
    llvm_lvcgen [cut] specs [fun m tys (hlt : m.toNat < n.toNat) => ltripleL_call_keep
      (Φ := Fr s₀) (A := fun s => m.toNat < n.toNat ∧ activeOK triMod s)
      (fun _ h => ⟨hlt, h.activeOK ha⟩) (fun _ _ h hk => h.kept hk) (hC m tys),
      ltripleL_popFrame_keptU s₀ (Fr s₀) (fun _ h => ⟨h.inc, h.top⟩)]
      using Fr.top
    all_goals have hn : n ≠ 0 := ‹_›
    all_goals rw [tri_step n hn]
  | 2 =>
    llvm_lvcgen [cut] specs [ltripleL_popFrame_keptU s₀ (Fr s₀) (fun _ h => ⟨h.inc, h.top⟩)]
      using Fr.top
    all_goals first
      | (subst ‹n = 0›; rfl)
  | _ + 3 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **`tri`, total correctness, over owned memory**, by the call-level recursion rule on the
measure `n`: from a caller state whose active functions are the module's, `tri(n)` returns
`tri n` and gives the caller its state back; any owned memory passes the call; no outcome, no
divergence. -/
theorem tri_call : ∀ a : Arg, CallSpec (Module.call {} triMod (call a))
    (fun s => activeOK triMod s) (Res a.1) St.Kept MProp.emp (fun _ => MProp.emp)
    DivPost.total :=
  ltripleL_call_rec_keep_total {} triMod call (fun a => a.1.toNat) (fun _ s => activeOK triMod s)
    (fun a => Res a.1) (fun _ => St.Kept) (fun _ => MProp.emp) (fun _ _ => MProp.emp)
    fun ⟨n, _⟩ hC s₀ =>
      ltripleL_call_of_body (cfg := {}) (f := 0) (fn := triMod.f0) rfl rfl
        (A := fun s => s = s₀ ∧ activeOK triMod s)
        (fun _ hs => ⟨NorecOK.of_module rfl hs.2, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
        fun s₁ ⟨hs₁, ha⟩ => by
          subst hs₁
          rw [enterR_of_unrooted s₁ rfl]
          exact (tri_body n s₁ ha fun m tys => hC (m, tys)).pre fun _ _ _ _ ⟨hs, he⟩ =>
            ⟨hs ▸ Fr.enter, he⟩

/-- `tri_call`'s precondition holds at a concrete caller state: the empty memory, no active
function. -/
example (a : Arg) :
    Applies (tri_call (w := w) a { mem := Mem.empty }) { mem := Mem.empty } :=
  fun _ _ => ⟨Mem.Wf.empty, own_mono (fun _ h => ⟨⟨rfl, fun _ hg => by simp at hg⟩, h⟩)
    (own_emp _)⟩

/-- `tri_body`'s precondition holds at the state entering `tri(n)` from the same caller state, with
the contract of every smaller call taken from `tri_call`. -/
example (n : BitVec 32) :
    Applies (tri_body (w := w) n { mem := Mem.empty } (fun _ hg => by simp at hg)
        fun m tys s₁ => (tri_call (m, tys) s₁).pre fun _ _ _ _ ⟨⟨hs, _, ha⟩, he⟩ =>
          ⟨⟨hs, ha⟩, he⟩)
      (enterSt {} 0 {} { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨Fr.enter, h⟩) (own_emp _)⟩


/-! ## Partial correctness -/

/-- The postcondition of the activation `tri n` called from `s₀`. -/
abbrev Post (n : BitVec 32) (s₀ : St) :
    Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event :=
  fun v _ s _ r => (v = .ret (.int 32 (.val (triV n))) ∧ St.Kept s₀ s) ∧ MProp.emp r

/-- A block of `tri` at the approximant `X` of the meaning of calls, partial correctness: from the
cut map to `blockPostP` (a jump into the cut map, or `Post` at a return). -/
abbrev BTP (n : BitVec 32) (s₀ : St) (X : CallTarget → M Ret) (j : Label × Env) : Prop :=
  BlockTripleP stL (fnBody {} triMod X 0 triMod.f0) (cut n s₀) (Post n s₀)
    (fun _ _ _ _ => False) DivPost.partial j

/-- The contract of the calls at the approximant `X`: no measure. -/
abbrev XSpec (X : CallTarget → M Ret) : Prop :=
  ∀ m tys, CallSpec (X ⟨.fn 0, [.int 32 (.val m)], tys, {}⟩) (fun s => activeOK triMod s)
    (fun v => v = .ret (.int 32 (.val (triV m)))) St.Kept MProp.emp (fun _ => MProp.emp)
    DivPost.partial

/-- `%entry`: the test, a jump to either exit. -/
theorem blkP_entry (n : BitVec 32) (s₀ : St) (X : CallTarget → M Ret) (ρ : Env) :
    BTP (w := w) n s₀ X (0, ρ) := by
  llvm_lvcgen [cut]
  all_goals first
    | simpa using ‹(n == 0#32) = true›
    | simpa using ‹¬(n == 0#32) = true›

/-- `%rec`: the recursive call through `X`'s contract, the `add`, the `ret`. -/
theorem blkP_rec (n : BitVec 32) (s₀ : St) (ha : activeOK triMod s₀) (X : CallTarget → M Ret)
    (hX : XSpec X) (ρ : Env) : BTP (w := w) n s₀ X (1, ρ) := by
  llvm_lvcgen [cut] specs [fun m tys => ltripleL_call_keep (Φ := Fr s₀)
      (A := fun s => activeOK triMod s) (fun _ h => h.activeOK ha) (fun _ _ h hk => h.kept hk)
      (hX m tys),
      ltripleL_popFrame_keptU s₀ (Fr s₀) (fun _ h => ⟨h.inc, h.top⟩)]
    using Fr.top
  all_goals have hn : n ≠ 0 := ‹_›
  all_goals rw [tri_step n hn]

/-- `%zero`: `ret 0`. -/
theorem blkP_zero (n : BitVec 32) (s₀ : St) (X : CallTarget → M Ret) (ρ : Env) :
    BTP (w := w) n s₀ X (2, ρ) := by
  llvm_lvcgen [cut] specs [ltripleL_popFrame_keptU s₀ (Fr s₀) (fun _ h => ⟨h.inc, h.top⟩)]
    using Fr.top
  all_goals (subst ‹n = 0›; rfl)

/-- **`tri`'s body at the approximant `X`**, partial correctness: the blocks assembled by
`LTriple.runBM_partial_of`, no measure. -/
theorem tri_bodyP (n : BitVec 32) (s₀ : St) (ha : activeOK triMod s₀) (X : CallTarget → M Ret)
    (hX : XSpec X) :
    LTriple stL (runBM (fnBody {} triMod X 0 triMod.f0) (0, #[.int 32 (.val n)]))
      (fun _ s _ r => Fr s₀ s ∧ MProp.emp r) (Post n s₀) (fun _ _ _ _ => False)
      DivPost.partial :=
  (LTriple.runBM_partial_of (cut n s₀) (Post n s₀) (fun ⟨l, ρ⟩ => match l with
    | 0 => blkP_entry n s₀ X ρ
    | 1 => blkP_rec n s₀ ha X hX ρ
    | 2 => blkP_zero n s₀ X ρ
    | _ + 3 => LTriple.of_false fun _ _ _ _ h => h) _).pre
    fun _ _ _ _ ⟨hf, he⟩ => ⟨rfl, hf, he⟩

/-- **`tri`, partial correctness, over owned memory**, by fixpoint induction
(`ltripleL_call_rec_keep`): the same contract as `tri_call` with any divergence allowed, proved
with no measure, each activation at an approximant whose calls meet the contract. -/
theorem tri_call_partial : ∀ a : Arg, CallSpec (Module.call {} triMod (call a))
    (fun s => activeOK triMod s) (Res a.1) St.Kept MProp.emp (fun _ => MProp.emp)
    DivPost.partial :=
  ltripleL_call_rec_keep {} triMod call (fun _ s => activeOK triMod s) (fun a => Res a.1)
    (fun _ => St.Kept) (fun _ => MProp.emp) (fun _ _ => MProp.emp)
    fun X _ ih ⟨n, _⟩ s₀ =>
      ltripleL_init_of_body (cfg := {}) X (f := 0) (fn := triMod.f0) rfl rfl
        (A := fun s => s = s₀ ∧ activeOK triMod s)
        (fun _ hs => ⟨NorecOK.of_module rfl hs.2, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
        fun s₁ ⟨hs₁, ha⟩ => by
          subst hs₁
          rw [enterR_of_unrooted s₁ rfl]
          exact (tri_bodyP n s₁ ha X fun m tys => ih (m, tys)).pre fun _ _ _ _ ⟨hs, he⟩ =>
            ⟨hs ▸ Fr.enter, he⟩

/-- `tri_call_partial`'s precondition holds at the concrete caller state. -/
example (a : Arg) :
    Applies (tri_call_partial (w := w) a { mem := Mem.empty }) { mem := Mem.empty } :=
  fun _ _ => ⟨Mem.Wf.empty, own_mono (fun _ h => ⟨⟨rfl, fun _ hg => by simp at hg⟩, h⟩)
    (own_emp _)⟩

/-- `blkP_entry`'s precondition holds at the state entering `tri(n)` from the empty caller state. -/
example (n : BitVec 32) :
    Applies (blkP_entry (w := w) n { mem := Mem.empty } (Module.call {} triMod)
        #[.int 32 (.val n)])
      (enterSt {} 0 {} { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨rfl, Fr.enter, h⟩) (own_emp _)⟩

/-- `blkP_rec`'s precondition holds there at `n = 3`, the approximant `Module.call` with its
contract `tri_call_partial`. -/
example :
    Applies (blkP_rec (w := w) 3#32 { mem := Mem.empty } (fun _ hg => by simp at hg)
        (Module.call {} triMod) (fun m tys => tri_call_partial (m, tys))
        #[.int 32 (.val 3#32), .int 1 (.val 0#1)])
      (enterSt {} 0 {} { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨_, rfl, by decide, Fr.enter, h⟩) (own_emp _)⟩

/-- `blkP_zero`'s precondition holds there at `n = 0`. -/
example :
    Applies (blkP_zero (w := w) 0#32 { mem := Mem.empty } (Module.call {} triMod)
        #[.int 32 (.val 0#32), .int 1 (.val 1#1)])
      (enterSt {} 0 {} { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨_, rfl, rfl, Fr.enter, h⟩) (own_emp _)⟩

/-- `tri_bodyP`'s precondition holds at the state entering `tri(n)` from it, at the approximant
`Module.call` itself, whose contract is `tri_call_partial`. -/
example (n : BitVec 32) :
    Applies (tri_bodyP (w := w) n { mem := Mem.empty } (fun _ hg => by simp at hg)
        (Module.call {} triMod) fun m tys => tri_call_partial (m, tys))
      (enterSt {} 0 {} { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨Fr.enter, h⟩) (own_emp _)⟩

end


/-! ## The whole-state partial theorem, from the native contract

`tri_spec`, its contract family indexed by the call and the
caller's state (`PreW`, `PostW`: the frame depth and the active functions back, `RelW`), re-derived
from `tri_call_partial` with `Mem.Wf` at the call. -/

/-- A call returns to its caller's frame depth, with module functions active. -/
def RelW (s₀ s : St) : Prop := s.mem.frames.length = s₀.mem.frames.length ∧ activeOK triMod s

/-- The whole-state precondition, `Mem.Wf` added. -/
def PreW (c : CallTarget) (s₀ : St) : SemM.Assn St Event :=
  fun _ s _ => (s = s₀ ∧
    (∃ (n : BitVec 32) (tys : List Ty), c = ⟨.fn 0, [.int 32 (.val n)], tys, {}⟩) ∧
    activeOK triMod s) ∧ s.mem.Wf

/-- The whole-state postcondition. -/
def PostW (c : CallTarget) (s₀ : St) : Ret → SemM.Assn St Event :=
  fun r _ s _ => ∀ (n : BitVec 32) (tys : List Ty), c = ⟨.fn 0, [.int 32 (.val n)], tys, {}⟩ →
    r = .ret (.int 32 (.val (triV n))) ∧ RelW s₀ s

section
variable {w : Who}

/-- **`tri_spec`**, partial correctness, from the native contract
`tri_call_partial`, for a caller state whose memory is well formed. -/
theorem tri_spec : ∀ c s₀, Triple (Module.call {} triMod c) (PreW c s₀) (PostW c s₀) EF := by
  intro c s₀
  refine ⟨fun o s h ⟨⟨hs, ⟨n, tys, hc⟩, ha⟩, hw⟩ => ?_⟩
  subst hc hs
  refine (triple_of_ltripleL_pure (tri_call_partial (n, tys) s)
    (Φ := fun _ s' _ => s' = s) (Ψ := PostW _ s) (EΦ := fun _ _ _ => False)
    (fun _ _ _ hs' => ⟨hs' ▸ hw, ⟨hs', hs' ▸ ha⟩, own_emp _⟩)
    (fun _ _ _ _ v _ s' _ ⟨hv, hk⟩ n' tys' hc => ?_)).le_wp o s h rfl
  simp only [CallTarget.mk.injEq, List.cons.injEq, Val.int.injEq, PVal.val.injEq, heq_eq_eq,
    true_and, and_true] at hc
  obtain ⟨rfl, -⟩ := hc
  exact ⟨hv, by rw [hk.frames], hk.activeOK ha⟩

end

/-! ## Mutual recursion

`even` and `odd`, each calling the other on `n - 1`: one family of contracts over the logical call
`(b, n)`, `b` naming the function, by the same rule (`ltripleL_call_rec_keep_total` on the measure
`n`). -/

ll_def parMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @even(i32 noundef %n) {
entry:
  %c = icmp eq i32 %n, 0
  br i1 %c, label %yes, label %rec
yes:
  ret i32 1
rec:
  %m = sub i32 %n, 1
  %r = call i32 @odd(i32 noundef %m)
  ret i32 %r
}
define i32 @odd(i32 noundef %n) {
entry:
  %c = icmp eq i32 %n, 0
  br i1 %c, label %yes, label %rec
yes:
  ret i32 0
rec:
  %m = sub i32 %n, 1
  %r = call i32 @even(i32 noundef %m)
  ret i32 %r
}"

/-- `even` (`b = true`) or `odd` (`b = false`) of `n`: `1` if `n`'s parity is `b`'s, else `0`. -/
def parV (b : Bool) (n : BitVec 32) : BitVec 32 := if decide (n.toNat % 2 = 0) = b then 1 else 0

/-- The function of `b`: `even` is function 0, `odd` function 1. -/
def fid : Bool → FnId
  | true => 0
  | false => 1

/-- The logical call: the function, the argument, the call site's types. -/
abbrev PArg := Bool × BitVec 32 × List Ty

/-- The call of a logical call. -/
abbrev pcall (a : PArg) : CallTarget := ⟨.fn (fid a.1), [.int 32 (.val a.2.1)], a.2.2, {}⟩

theorem parV_zero (b : Bool) : parV b 0#32 = if b then 1#32 else 0#32 := by
  cases b <;> rfl

theorem parV_step (b : Bool) (n : BitVec 32) (hn : n ≠ 0) : parV (!b) (n - 1#32) = parV b n := by
  have hpos : 0 < n.toNat := by
    rcases Nat.eq_zero_or_pos n.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hn
    · exact h
  have h1 : (n - 1#32).toNat = n.toNat - 1 := by
    rw [BitVec.toNat_sub]; have := n.isLt; simp; omega
  unfold parV; rw [h1]
  have : (n.toNat - 1) % 2 = 0 ↔ ¬ n.toNat % 2 = 0 := by omega
  cases b <;> by_cases h : n.toNat % 2 = 0 <;> simp_all

/-- What every block of `f` keeps: an empty frame inside the call from `s₀`, `f` on top. -/
structure PFr (f : FnId) (s₀ s : St) : Prop where
  top : TopFrameEmpty s.mem
  inc : InCall s₀ s
  active : s.active = f :: s₀.active

theorem PFr.kept {f : FnId} {s₀ s s' : St} (h : PFr f s₀ s) (hk : St.Kept s s') : PFr f s₀ s' := by
  obtain ⟨fr, frs, hf, he⟩ := h.top
  exact ⟨⟨fr, frs, hk.frames.trans hf, he⟩, h.inc.kept hk, hk.active.trans h.active⟩

theorem PFr.activeOK {md : Module} {f : FnId} (hf : f < md.funcs.size) {s₀ s : St}
    (hfr : PFr f s₀ s) (ha : activeOK md s₀) : activeOK md s :=
  fun g hg => by
    rw [hfr.active] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hf
    · exact ha g hg

/-- The cut map of the activation of `f` (returning `parV b n` on `n`) called from `s₀`. Labels of
both functions: 0 `%entry`, 1 `%rec`, 2 `%yes`. -/
def pcut (f : FnId) (n : BitVec 32) (s₀ : St) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.int 32 (.val n)] ∧ PFr f s₀ s ∧ MProp.emp r
  | (1, ρ), _, s, _, r => ∃ c, ρ = #[.int 32 (.val n), c] ∧ n ≠ 0 ∧ PFr f s₀ s ∧ MProp.emp r
  | (2, ρ), _, s, _, r => ∃ c, ρ = #[.int 32 (.val n), c] ∧ n = 0 ∧ PFr f s₀ s ∧ MProp.emp r
  | _, _, _, _, _ => False

section
variable {w : Who}

/-- **`even`'s body**, given the contract of every call of `odd` below `n`. -/
theorem even_body (n : BitVec 32) (s₀ : St) (ha : activeOK parMod s₀)
    (hC : ∀ m tys, CallSpec (Module.call {} parMod ⟨.fn 1, [.int 32 (.val m)], tys, {}⟩)
      (fun s => m.toNat < n.toNat ∧ activeOK parMod s)
      (fun v => v = .ret (.int 32 (.val (parV false m)))) St.Kept MProp.emp (fun _ => MProp.emp)
      DivPost.total) :
    LTriple stL (runBM (fnBody {} parMod (Module.call {} parMod) 0 parMod.f0)
        (0, #[.int 32 (.val n)]))
      (fun _ s _ r => PFr 0 s₀ s ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (parV true n))) ∧ St.Kept s₀ s) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (pcut 0 n s₀) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hf, he⟩ => ⟨rfl, hf, he⟩
  match l with
  | 0 =>
    llvm_lvcgen [pcut]
    all_goals first
      | (simp [μ]; done)
      | simpa using ‹(n == 0#32) = true›
      | simpa using ‹¬(n == 0#32) = true›
  | 1 =>
    llvm_lvcgen [pcut] specs [fun m tys (hlt : m.toNat < n.toNat) => ltripleL_call_keep
      (Φ := PFr 0 s₀) (A := fun s => m.toNat < n.toNat ∧ activeOK parMod s)
      (fun _ h => ⟨hlt, h.activeOK (by decide) ha⟩) (fun _ _ h hk => h.kept hk) (hC m tys),
      ltripleL_popFrame_keptU s₀ (PFr 0 s₀) (fun _ h => ⟨h.inc, h.top⟩)]
      using PFr.top
    all_goals have hn : n ≠ 0 := ‹_›
    all_goals rw [show parV false (n - 1#32) = parV true n from parV_step true n hn]
  | 2 =>
    llvm_lvcgen [pcut] specs [ltripleL_popFrame_keptU s₀ (PFr 0 s₀) (fun _ h => ⟨h.inc, h.top⟩)]
      using PFr.top
    all_goals (subst ‹n = 0›; rfl)
  | _ + 3 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **`odd`'s body**, given the contract of every call of `even` below `n`. -/
theorem odd_body (n : BitVec 32) (s₀ : St) (ha : activeOK parMod s₀)
    (hC : ∀ m tys, CallSpec (Module.call {} parMod ⟨.fn 0, [.int 32 (.val m)], tys, {}⟩)
      (fun s => m.toNat < n.toNat ∧ activeOK parMod s)
      (fun v => v = .ret (.int 32 (.val (parV true m)))) St.Kept MProp.emp (fun _ => MProp.emp)
      DivPost.total) :
    LTriple stL (runBM (fnBody {} parMod (Module.call {} parMod) 1 parMod.f1)
        (0, #[.int 32 (.val n)]))
      (fun _ s _ r => PFr 1 s₀ s ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (parV false n))) ∧ St.Kept s₀ s) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (pcut 1 n s₀) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hf, he⟩ => ⟨rfl, hf, he⟩
  match l with
  | 0 =>
    llvm_lvcgen [pcut]
    all_goals first
      | (simp [μ]; done)
      | simpa using ‹(n == 0#32) = true›
      | simpa using ‹¬(n == 0#32) = true›
  | 1 =>
    llvm_lvcgen [pcut] specs [fun m tys (hlt : m.toNat < n.toNat) => ltripleL_call_keep
      (Φ := PFr 1 s₀) (A := fun s => m.toNat < n.toNat ∧ activeOK parMod s)
      (fun _ h => ⟨hlt, h.activeOK (by decide) ha⟩) (fun _ _ h hk => h.kept hk) (hC m tys),
      ltripleL_popFrame_keptU s₀ (PFr 1 s₀) (fun _ h => ⟨h.inc, h.top⟩)]
      using PFr.top
    all_goals have hn : n ≠ 0 := ‹_›
    all_goals rw [show parV true (n - 1#32) = parV false n from parV_step false n hn]
  | 2 =>
    llvm_lvcgen [pcut] specs [ltripleL_popFrame_keptU s₀ (PFr 1 s₀) (fun _ h => ⟨h.inc, h.top⟩)]
      using PFr.top
    all_goals (subst ‹n = 0›; rfl)
  | _ + 3 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **`even` and `odd`, mutually recursive, total correctness, over owned memory**: one family of
contracts over the logical call `(b, n)` (`b` names the function), by `ltripleL_call_rec_keep_total`
on the measure `n`: from a caller state whose active functions are the module's, the call returns
`parV b n` and gives the caller its state back; no outcome, no divergence. -/
theorem par_call : ∀ a : PArg, CallSpec (Module.call {} parMod (pcall a))
    (fun s => activeOK parMod s) (fun v => v = .ret (.int 32 (.val (parV a.1 a.2.1)))) St.Kept
    MProp.emp (fun _ => MProp.emp) DivPost.total :=
  ltripleL_call_rec_keep_total {} parMod pcall (fun a => a.2.1.toNat)
    (fun _ s => activeOK parMod s) (fun a v => v = .ret (.int 32 (.val (parV a.1 a.2.1))))
    (fun _ => St.Kept) (fun _ => MProp.emp) (fun _ _ => MProp.emp)
    fun ⟨b, n, _⟩ hC s₀ => by
      cases b
      · refine ltripleL_call_of_body (cfg := {}) (f := 1) (fn := parMod.f1) rfl rfl
          (A := fun s => s = s₀ ∧ activeOK parMod s)
          (fun _ hs => ⟨NorecOK.of_module rfl hs.2, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
          fun s₁ ⟨hs₁, ha⟩ => ?_
        subst hs₁
        rw [enterR_of_unrooted s₁ rfl]
        exact (odd_body n s₁ ha fun m tys => hC (true, m, tys)).pre fun _ _ _ _ ⟨hs, he⟩ =>
          ⟨hs ▸ ⟨enterSt_topFrameEmpty .., InCall.enter .., rfl⟩, he⟩
      · refine ltripleL_call_of_body (cfg := {}) (f := 0) (fn := parMod.f0) rfl rfl
          (A := fun s => s = s₀ ∧ activeOK parMod s)
          (fun _ hs => ⟨NorecOK.of_module rfl hs.2, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
          fun s₁ ⟨hs₁, ha⟩ => ?_
        subst hs₁
        rw [enterR_of_unrooted s₁ rfl]
        exact (even_body n s₁ ha fun m tys => hC (false, m, tys)).pre fun _ _ _ _ ⟨hs, he⟩ =>
          ⟨hs ▸ ⟨enterSt_topFrameEmpty .., InCall.enter .., rfl⟩, he⟩

/-- `par_call`'s precondition holds at a concrete caller state: the empty memory, no active
function. -/
example (a : PArg) :
    Applies (par_call (w := w) a { mem := Mem.empty }) { mem := Mem.empty } :=
  fun _ _ => ⟨Mem.Wf.empty, own_mono (fun _ h => ⟨⟨rfl, fun _ hg => by simp at hg⟩, h⟩)
    (own_emp _)⟩

/-- `even_body`'s precondition holds at the state entering `even(n)` from it, with the contract of
every smaller call of `odd` taken from `par_call`. -/
example (n : BitVec 32) :
    Applies (even_body (w := w) n { mem := Mem.empty } (fun _ hg => by simp at hg)
        fun m tys s₁ => (par_call (false, m, tys) s₁).pre fun _ _ _ _ ⟨⟨hs, _, ha⟩, he⟩ =>
          ⟨⟨hs, ha⟩, he⟩)
      (enterSt {} 0 {} { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨⟨enterSt_topFrameEmpty .., InCall.enter .., rfl⟩, h⟩) (own_emp _)⟩

/-- `odd_body`'s precondition holds at the state entering `odd(n)` from it. -/
example (n : BitVec 32) :
    Applies (odd_body (w := w) n { mem := Mem.empty } (fun _ hg => by simp at hg)
        fun m tys s₁ => (par_call (true, m, tys) s₁).pre fun _ _ _ _ ⟨⟨hs, _, ha⟩, he⟩ =>
          ⟨⟨hs, ha⟩, he⟩)
      (enterSt {} 1 {} { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨⟨enterSt_topFrameEmpty .., InCall.enter .., rfl⟩, h⟩) (own_emp _)⟩

end


/-! ## A recursive function that also calls a function proved apart, partial correctness

`sdbl n = 2 (0 + 1 + … + n)`: each activation calls itself on `n - 1` and `dbl` (proved apart,
its contract at `Module.call`) on `n`. By `ltripleL_call_rec_keep` the body runs at an approximant
`X` below `Module.call` (`X ⊑ Module.call`), so the call of `dbl` through `X` takes `dbl`'s own
contract (`callSpec_le`, `LTriple.of_le_partial`); `dbl` is not part of the family. -/

ll_def sdMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @dbl(i32 noundef %x) {
  %y = add i32 %x, %x
  ret i32 %y
}
define i32 @sdbl(i32 noundef %n) {
entry:
  %c = icmp eq i32 %n, 0
  br i1 %c, label %zero, label %rec
zero:
  ret i32 0
rec:
  %m = sub i32 %n, 1
  %r = call i32 @sdbl(i32 noundef %m)
  %d = call i32 @dbl(i32 noundef %n)
  %s = add i32 %r, %d
  ret i32 %s
}"

/-- `2 (0 + 1 + … + n)` (mod 2³²). -/
def sdblV (n : BitVec 32) : BitVec 32 := triV n + triV n

theorem sdbl_step (n : BitVec 32) (hn : n ≠ 0) : sdblV (n - 1#32) + (n + n) = sdblV n := by
  unfold sdblV
  rw [← tri_step n hn]
  bv_omega

/-- The cut map of `dbl`: one block. -/
def cutD (x : BitVec 32) (s₀ : St) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.int 32 (.val x)] ∧ PFr 0 s₀ s ∧ MProp.emp r
  | _, _, _, _, _ => False

section
variable {w : Who}

/-- **`dbl` over owned memory, partial correctness**: from a caller state whose active functions are
the module's, `dbl(x)` returns `x + x` and gives the caller its state back. -/
theorem dbl_call (x : BitVec 32) (tys : List Ty) :
    CallSpec (Module.call {} sdMod ⟨.fn 0, [.int 32 (.val x)], tys, {}⟩)
      (fun s => activeOK sdMod s) (fun v => v = .ret (.int 32 (.val (x + x)))) St.Kept
      MProp.emp (fun _ => MProp.emp) DivPost.partial := fun s₀ =>
  ltripleL_call_of_body (cfg := {}) (f := 0) (fn := sdMod.f0) rfl rfl
    (A := fun s => s = s₀ ∧ activeOK sdMod s)
    (fun _ hs => ⟨NorecOK.of_module rfl hs.2, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
    fun s₁ ⟨hs₁, _⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ rfl]
      refine (LTriple.runBM_partial_of (cutD x s₁) _ (fun ⟨l, ρ⟩ => ?_) _).pre
        fun _ _ _ _ ⟨hs, he⟩ => ⟨rfl, hs ▸ ⟨enterSt_topFrameEmpty .., InCall.enter .., rfl⟩, he⟩
      match l with
      | 0 =>
        llvm_lvcgen [cutD] specs [ltripleL_popFrame_keptU s₁ (PFr 0 s₁)
          (fun _ h => ⟨h.inc, h.top⟩)] using PFr.top
      | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **`sdbl`'s body at the approximant `X` below `Module.call`**, partial correctness: the recursive
call through `X`'s contract `ih`, the call of `dbl` through `X` with `dbl`'s own contract
(`callSpec_le hX`). -/
theorem sdbl_bodyP (n : BitVec 32) (s₀ : St) (ha : activeOK sdMod s₀) (X : CallTarget → M Ret)
    (hX : X ⊑ Module.call {} sdMod)
    (ih : ∀ m tys, CallSpec (X ⟨.fn 1, [.int 32 (.val m)], tys, {}⟩) (fun s => activeOK sdMod s)
      (fun v => v = .ret (.int 32 (.val (sdblV m)))) St.Kept MProp.emp (fun _ => MProp.emp)
      DivPost.partial) :
    LTriple stL (runBM (fnBody {} sdMod X 1 sdMod.f1) (0, #[.int 32 (.val n)]))
      (fun _ s _ r => PFr 1 s₀ s ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (sdblV n))) ∧ St.Kept s₀ s) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.partial := by
  refine (LTriple.runBM_partial_of (pcut 1 n s₀) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hf, he⟩ => ⟨rfl, hf, he⟩
  match l with
  | 0 =>
    llvm_lvcgen [pcut]
    all_goals first
      | simpa using ‹(n == 0#32) = true›
      | simpa using ‹¬(n == 0#32) = true›
  | 1 =>
    llvm_lvcgen [pcut] specs [fun m tys => ltripleL_call_keep (Φ := PFr 1 s₀)
        (A := fun s => activeOK sdMod s) (fun _ h => h.activeOK (by decide) ha)
        (fun _ _ h hk => h.kept hk) (ih m tys),
      fun x tys => ltripleL_call_keep (Φ := PFr 1 s₀) (A := fun s => activeOK sdMod s)
        (fun _ h => h.activeOK (by decide) ha) (fun _ _ h hk => h.kept hk)
        (callSpec_le hX _ (dbl_call x tys)),
      ltripleL_popFrame_keptU s₀ (PFr 1 s₀) (fun _ h => ⟨h.inc, h.top⟩)]
      using PFr.top
    all_goals have hn : n ≠ 0 := ‹_›
    all_goals rw [sdbl_step n hn]
  | 2 =>
    llvm_lvcgen [pcut] specs [ltripleL_popFrame_keptU s₀ (PFr 1 s₀) (fun _ h => ⟨h.inc, h.top⟩)]
      using PFr.top
    all_goals (subst ‹n = 0›; rfl)
  | _ + 3 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **`sdbl`, partial correctness, over owned memory**, by `ltripleL_call_rec_keep`: the family is
`sdbl`'s calls alone; `dbl` keeps its contract proved apart. -/
theorem sdbl_call_partial : ∀ a : BitVec 32 × List Ty,
    CallSpec (Module.call {} sdMod ⟨.fn 1, [.int 32 (.val a.1)], a.2, {}⟩)
      (fun s => activeOK sdMod s) (fun v => v = .ret (.int 32 (.val (sdblV a.1)))) St.Kept
      MProp.emp (fun _ => MProp.emp) DivPost.partial :=
  ltripleL_call_rec_keep {} sdMod
    (fun a : BitVec 32 × List Ty => ⟨.fn 1, [.int 32 (.val a.1)], a.2, {}⟩)
    (fun _ s => activeOK sdMod s) (fun a v => v = .ret (.int 32 (.val (sdblV a.1))))
    (fun _ => St.Kept) (fun _ => MProp.emp) (fun _ _ => MProp.emp)
    fun X hX ih ⟨n, _⟩ s₀ =>
      ltripleL_init_of_body (cfg := {}) X (f := 1) (fn := sdMod.f1) rfl rfl
        (A := fun s => s = s₀ ∧ activeOK sdMod s)
        (fun _ hs => ⟨NorecOK.of_module rfl hs.2, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
        fun s₁ ⟨hs₁, ha⟩ => by
          subst hs₁
          rw [enterR_of_unrooted s₁ rfl]
          exact (sdbl_bodyP n s₁ ha X hX fun m tys => ih (m, tys)).pre fun _ _ _ _ ⟨hs, he⟩ =>
            ⟨hs ▸ ⟨enterSt_topFrameEmpty .., InCall.enter .., rfl⟩, he⟩

/-- `sdbl_call_partial`'s precondition holds at the empty caller state. -/
example (a : BitVec 32 × List Ty) :
    Applies (sdbl_call_partial (w := w) a { mem := Mem.empty }) { mem := Mem.empty } :=
  fun _ _ => ⟨Mem.Wf.empty, own_mono (fun _ h => ⟨⟨rfl, fun _ hg => by simp at hg⟩, h⟩)
    (own_emp _)⟩

/-- `dbl_call`'s precondition holds there. -/
example (x : BitVec 32) (tys : List Ty) :
    Applies (dbl_call (w := w) x tys { mem := Mem.empty }) { mem := Mem.empty } :=
  fun _ _ => ⟨Mem.Wf.empty, own_mono (fun _ h => ⟨⟨rfl, fun _ hg => by simp at hg⟩, h⟩)
    (own_emp _)⟩

/-- `sdbl_bodyP`'s precondition holds at the state entering `sdbl(n)` from it, at the approximant
`Module.call` itself. -/
example (n : BitVec 32) :
    Applies (sdbl_bodyP (w := w) n { mem := Mem.empty } (fun _ hg => by simp at hg)
        (Module.call {} sdMod) PartialOrder.rel_refl fun m tys => sdbl_call_partial (m, tys))
      (enterSt {} 1 {} { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨⟨enterSt_topFrameEmpty .., InCall.enter .., rfl⟩, h⟩) (own_emp _)⟩

end

end LLVM2Lean.Tests.IR.Own.Recursion
