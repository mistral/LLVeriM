import LLVM2Lean.Tests.CaseStudies.F4.FactRecIR
import LLVM2Lean.Kit.Calls.Budget
import LLVM2Lean.Kit.Calls.Rec
import LLVM2Lean.IR.Own.CallOfBody
import LLVM2Lean.IR.Own.CallBody
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.Tests.Bench.OwnTests.Concrete

/-!
# F4 `fact_rec` over owned memory: the stack bound of a recursive factorial (`-O0`)

`LLVM2Lean/Tests/CaseStudies/F4/FactRec.lean`'s `fact_stack`, proved as a local triple through the lens `stL`
(`fact_call`) by `llvm_lvcgen`, with no whole-state proof underneath, then read back as the
original statement with `Mem.Wf` at the call (`IR/Own/Bridge.lean`). Under a budget, the frame
and its stack accounting are `LLVMKit.Calls`' (`BudgetFrame`, `StackRoom`); a strong induction on
the argument gives the recursive call its contract, used at its call site
(`ltripleL_call_keep`); the return gives the caller its state back, stack usage included
(`ltripleL_popFrame_keptU`). Only the module comes from the original
(`LLVM2Lean/Tests/CaseStudies/F4/FactRecIR.lean`); the card's statements are proved from this file.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open BenchProofs.B2 BenchProofs.B1 LLVMKit

namespace CaseStudies.Ported.F4.FactRec

open CaseStudies.F4.FactRec (factMod factMod.f0)

section
variable [Who]

/-- `n!` on `Nat`. -/
def factN : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factN n

/-- The result of `fact(x)` at width 32: `x! mod 2^32`. -/
def factBV (x : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (factN x.toNat)

/-- The number of `fact` frames of the call `fact(x)`: `x` for `x ≥ 1`, one for `x = 0`. -/
def depth (x : BitVec 32) : Nat := max x.toNat 1

/-- The call `fact(x)`. -/
def factCall (x : BitVec 32) (tys : List Ty) (site : FnAttrs) : CallTarget :=
  ⟨.fn 0, [.int 32 (.val x)], tys, site⟩

/-- The block measure: the blocks are acyclic. -/
def μ : Label × Env → Nat
  | (0, _) => 2
  | (1, _) => 1
  | (2, _) => 1
  | _ => 0

/-- The logical call `fact(x)`: the argument and the call site's types. -/
abbrev Call := BitVec 32 × List Ty

/-- The precondition of `fact(x)` under budget `b`: the active functions are the module's and the
`depth x` frames fit. -/
abbrev Pre (cfg : SemCfg) (b : Nat) (a : Call) : SemM.Assn St Event :=
  fun _ s _ => activeOK factMod s ∧ StackRoom b (cfg.cost.push 0) (depth a.1) s

/-- The cut map: the environment at each label's entry and the branch taken, in `fact`'s frame;
no owned memory. The elaborator numbers `%if.end` 1 and `%if.then` 2. -/
def cut (cfg : SemCfg) (x : BitVec 32) (s₀ : St) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.int 32 (.val x)] ∧ BudgetFrame cfg 0 s₀ s ∧ MProp.emp r
  | (1, ρ), _, s, _, r => ∃ c, ρ = #[.int 32 (.val x), c] ∧ 1 < x.toNat ∧
      BudgetFrame cfg 0 s₀ s ∧ MProp.emp r
  | (2, ρ), _, s, _, r => ∃ c, ρ = #[.int 32 (.val x), c] ∧ x.toNat ≤ 1 ∧
      BudgetFrame cfg 0 s₀ s ∧ MProp.emp r
  | (3, ρ), _, s, _, r => ∃ c, ρ = #[.int 32 (.val x), c, .int 32 (.val (factBV x))] ∧
      BudgetFrame cfg 0 s₀ s ∧ MProp.emp r
  | _, _, _, _, _ => False

/-- **The native contract of `fact(y)` from `s₁` under budget `b`**, under the pure fact `A`:
from `s₁` with the module's functions active and room for `depth y` frames, it returns
`y! mod 2^32` and gives the caller its state and stack usage back. -/
abbrev FactSpec (cfg : SemCfg) (b : Nat) (A : Prop) (y : BitVec 32) (tys : List Ty) (s₁ : St) :
    Prop :=
  LTriple stL (Module.call cfg factMod ⟨.fn 0, [.int 32 (.val y)], tys, {}⟩)
    (fun _ s _ r => (s = s₁ ∧ (A ∧ activeOK factMod s ∧ StackRoom b (cfg.cost.push 0) (depth y) s))
      ∧ MProp.emp r)
    (fun v _ s _ r => (v = .ret (.int 32 (.val (factBV y))) ∧ St.Kept s₁ s) ∧ MProp.emp r)
    (fun _ _ _ _ => False) DivPost.total

end

section
variable {w : Who}

theorem factBV_le_one {x : BitVec 32} (hx : x.toNat ≤ 1) : factBV x = 1#32 := by
  unfold factBV
  rcases (by omega : x.toNat = 0 ∨ x.toNat = 1) with h | h <;> simp [h, factN]

theorem factBV_rec {x : BitVec 32} (hx : 0 < x.toNat) : factBV x = x * factBV (x - 1#32) := by
  have h1 : (x - 1#32).toNat = x.toNat - 1 := by bv_omega
  obtain ⟨k, hk⟩ : ∃ k, x.toNat = k + 1 := ⟨x.toNat - 1, by omega⟩
  unfold factBV
  rw [h1, hk, factN, Nat.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, hk, Nat.mul_mod_mod]

/-- **`fact`'s body inside the call from `s₀`**, given the contract of every call below `x`: it
returns `x! mod 2^32` and gives the caller its state and stack usage back (`St.Kept s₀`). -/
theorem fact_body (cfg : SemCfg) (b : Nat) (x : BitVec 32) (s₀ : St) (ha : activeOK factMod s₀)
    (hb : StackRoom b (cfg.cost.push 0) (depth x) s₀)
    (hC : ∀ y tys s₁, FactSpec cfg b (y.toNat < x.toNat) y tys s₁) :
    LTriple stL (runBM (fnBody cfg factMod (Module.call cfg factMod) 0 factMod.f0)
        (0, #[.int 32 (.val x)]))
      (fun _ s _ r => BudgetFrame cfg 0 s₀ s ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (factBV x))) ∧ St.Kept s₀ s) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cut cfg x s₀) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hf, he⟩ => ⟨rfl, hf, he⟩
  match l with
  | 0 =>
    llvm_lvcgen [cut]
    vcs_eq 4
    all_goals first
      | (simp [μ]; done)
      | simpa [BitVec.ule] using ‹x.ule 1#32 = true›
      | (have h := ‹¬x.ule 1#32 = true›; simp [BitVec.ule] at h; omega)
  | 1 =>
    llvm_lvcgen [cut] specs [fun y tys (hlt : y.toNat < x.toNat)
      (hd : depth y + 1 ≤ depth x) => ltripleL_call_keep (Φ := BudgetFrame cfg 0 s₀)
      (A := fun s => y.toNat < x.toNat ∧ activeOK factMod s ∧
        StackRoom b (cfg.cost.push 0) (depth y) s)
      (fun _ h => ⟨hlt, h.activeOK (by decide) ha, h.room (hb.mono hd) (Nat.le_refl _)⟩)
      (fun _ _ h hk => h.kept hk) (hC y tys)]
      using BudgetFrame.top
    vcs_eq 3
    all_goals have hx : 1 < x.toNat := ‹_›
    all_goals first
      | (simp [μ]; done)
      | (have h1 : (x - 1#32).toNat = x.toNat - 1 := by bv_omega
         unfold depth; rw [h1]; omega)
      | exact ⟨‹Val›, by rw [factBV_rec (x := x) (by omega)]; simp [Env.jump]⟩
  | 2 =>
    llvm_lvcgen [cut]
    vcs_eq 2
    all_goals first
      | (simp [μ]; done)
      | exact ⟨‹Val›, by rw [factBV_le_one ‹x.toNat ≤ 1›]; simp [Env.jump]⟩
  | 3 =>
    llvm_lvcgen [cut] specs [ltripleL_popFrame_keptU s₀ (BudgetFrame cfg 0 s₀)
      (fun _ h => ⟨h.inc, h.top⟩)] using BudgetFrame.top
    vcs_eq 0
  | _ + 4 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **`fact` under a stack budget, over owned memory**, by strong induction on the argument: from a
caller state `s₀` whose active functions are the module's and with room for `depth x` frames,
`fact(x)` returns `x! mod 2^32` and gives the caller its state and stack usage back
(`St.Kept s₀`); any owned memory passes the call; no outcome, no divergence. -/
theorem fact_call (cfg : SemCfg) (b : Nat) (hcfg : cfg.budget = some b) (x : BitVec 32) :
    ∀ (tys : List Ty) (s₀ : St), FactSpec cfg b True x tys s₀ := by
  induction hn : x.toNat using Nat.strongRecOn generalizing x with
  | _ n ih =>
  subst hn
  intro tys s₀
  have hC : ∀ y tys s₁, FactSpec cfg b (y.toNat < x.toNat) y tys s₁ := fun y tys s₁ => by
    by_cases h : y.toNat < x.toNat
    · exact (ih _ h y rfl tys s₁).pre fun _ _ _ _ ⟨⟨hs, _, hr⟩, he⟩ => ⟨⟨hs, trivial, hr⟩, he⟩
    · exact LTriple.of_false fun _ _ _ _ hp => h hp.1.2.1
  refine ltripleL_call_of_body (cfg := cfg) (f := 0) (fn := factMod.f0) rfl rfl
    (A := fun s => s = s₀ ∧ True ∧ activeOK factMod s ∧ StackRoom b (cfg.cost.push 0) (depth x) s)
    (fun _ ⟨_, _, ha, hb⟩ => ⟨NorecOK.of_module rfl ha, .cons (Or.inl rfl) (.nil _ _),
      .of_budget hcfg (hb.fits (by unfold depth; omega) (Nat.le_refl _))⟩)
    fun s₁ ⟨hs₁, _, ha, hb⟩ => ?_
  subst hs₁
  rw [enterR_of_unrooted s₁ rfl]
  exact (fact_body cfg b x s₁ ha hb hC).pre fun _ _ _ _ ⟨hs, he⟩ =>
    ⟨hs ▸ BudgetFrame.enter cfg 0 _ s₁, he⟩

/-- **`fact_spec`**, the original's family of relational contracts under a stack budget, from the
native contract, for a caller state whose memory is well formed. -/
theorem fact_spec (cfg : SemCfg) (b : Nat) (hcfg : cfg.budget = some b) :
    ∀ (a : Call) (s₀ : St), s₀.mem.Wf →
      RelContract cfg factMod (fun a => factCall a.1 a.2 {}) (Pre cfg b)
        (fun a => .ret (.int 32 (.val (factBV a.1)))) (fun _ => St.Kept) a s₀ :=
  fun ⟨x, tys⟩ s₀ hw => triple_of_ltripleL_pure (fact_call cfg b hcfg x tys s₀)
    (fun _ s _ ⟨hs, ha, hb⟩ => ⟨hs ▸ hw, ⟨hs, trivial, ha, hb⟩, own_emp s.mem⟩)
    (fun _ _ _ _ _ _ _ _ hB => hB)

/-- **`fact_stack`** (card `fact_rec`, stack bound at `-O0`), the original's statement, for a
caller state whose memory is well formed: `fact(x)` is safe within any budget `b` that holds the
caller's stack usage plus `depth x` frames, under any cost model. -/
theorem fact_stack (cfg : SemCfg) (b : Nat) (x : BitVec 32) (tys : List Ty) (s₀ : St)
    (hw : s₀.mem.Wf) (ha : activeOK factMod s₀)
    (hb : s₀.mem.used + depth x * cfg.cost.push 0 ≤ b) :
    SafeCallWithinAt cfg b factMod (factCall x tys {}) s₀ :=
  safeCallWithinAt_of_contract (fact_spec (cfg.withBudget (some b)) b rfl (x, tys) s₀ hw)
    fun _ => ⟨ha, hb⟩

/-- `fact_call`'s precondition holds at a concrete caller state (the empty memory, no active
function) under a budget of room for 13 frames, at `fact(12)`. -/
example (tys : List Ty) :
    BenchProofs.OwnTests.Concrete.Applies
      (fact_call (w := w) (({} : SemCfg).withBudget (some (13 * ({} : SemCfg).cost.push 0)))
        (13 * ({} : SemCfg).cost.push 0) rfl 12#32 tys { mem := Mem.empty })
      { mem := Mem.empty } :=
  fun _ _ => ⟨Mem.Wf.empty, own_mono (fun _ h => ⟨⟨rfl, trivial, fun _ hg => by simp at hg,
    by simp [StackRoom, depth, Mem.empty]; omega⟩, h⟩) (own_emp _)⟩

/-- `fact_body`'s precondition holds at the state entering the call `fact(12)` from the same caller
state under the same budget, with the contract of every smaller call taken from `fact_call`. -/
example :
    BenchProofs.OwnTests.Concrete.Applies
      (fact_body (w := w) (({} : SemCfg).withBudget (some (13 * ({} : SemCfg).cost.push 0)))
        (13 * ({} : SemCfg).cost.push 0) 12#32 { mem := Mem.empty } (fun _ hg => by simp at hg)
        (by simp [StackRoom, depth, Mem.empty]; omega)
        fun y tys s₁ => (fact_call _ _ rfl y tys s₁).pre fun _ _ _ _ ⟨⟨hs, _, hr⟩, he⟩ =>
          ⟨⟨hs, trivial, hr⟩, he⟩)
      (enterSt (({} : SemCfg).withBudget (some (13 * ({} : SemCfg).cost.push 0))) 0 {}
        { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty
      (pushFrameB_of_room (FrameRoom.of_budget rfl (by simp [Mem.empty]; omega))),
    own_mono (fun _ h => ⟨BudgetFrame.enter _ 0 {} _, h⟩) (own_emp _)⟩

end

end CaseStudies.Ported.F4.FactRec
