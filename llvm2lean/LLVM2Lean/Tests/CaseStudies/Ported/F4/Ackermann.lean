import LLVM2Lean.Tests.CaseStudies.F4.AckermannIR
import LLVM2Lean.Kit.Calls.Rec
import LLVM2Lean.IR.Own.CallOfBody
import LLVM2Lean.IR.Own.CallBody
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.Tests.Bench.OwnTests.Concrete

/-!
# F4 `ackermann` over owned memory: termination by a lexicographic measure (`-O1`)

`LLVM2Lean/Tests/CaseStudies/F4/Ackermann.lean`'s `ack_total`, proved as a local triple through the lens `stL`
(`ack_call`) by `llvm_lvcgen`, with no whole-state proof underneath, then read back as the original
statement with `Mem.Wf` at the call (`IR/Own/Bridge.lean`). One well-founded induction on the
lexicographic measure `ProofKit.LexNat` of `(m, n)` gives the recursive call its contract below
`(m, n)`; the body walks each block once, the recursive call through that contract at its call site
(`ltripleL_call_keep`), the return through the frame pop that gives the caller its state back
(`ltripleL_popFrame_keptU`). Only the module comes from the original
(`LLVM2Lean/Tests/CaseStudies/F4/AckermannIR.lean`); the card's statements are proved from this file.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open BenchProofs.B2 BenchProofs.B1 LLVMKit

namespace CaseStudies.Ported.F4.Ackermann

open CaseStudies.F4.Ackermann (ackMod ackMod.f0)

/-- The logical call `ack(m, n)`: the two arguments and the call site's types. -/
abbrev Call := BitVec 32 × BitVec 32 × List Ty

/-- The Ackermann-Péter function at width 32 (`n + 1` wraps), by the lexicographic order on
`(m, n)`. -/
def ackBV (m n : BitVec 32) : BitVec 32 :=
  if hm : m = 0 then n + 1
  else if hn : n = 0 then ackBV (m - 1) 1
  else ackBV (m - 1) (ackBV m (n - 1))
termination_by (m.toNat, n.toNat)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; bv_omega)
    | (apply Prod.Lex.right; bv_omega)

theorem ackBV_zero (y : BitVec 32) : ackBV 0#32 y = y + 1#32 := by
  rw [ackBV]; simp

theorem ackBV_n0 {x : BitVec 32} (hx : x ≠ 0#32) : ackBV x 0#32 = ackBV (x - 1#32) 1#32 := by
  rw [ackBV]; simp [hx]

theorem ackBV_succ {x y : BitVec 32} (hx : x ≠ 0#32) (hy : y ≠ 0#32) :
    ackBV x y = ackBV (x - 1#32) (ackBV x (y - 1#32)) := by
  rw [ackBV]; simp [hx, hy]

section
variable [Who]

/-- The arguments of a call of `ack`. -/
def args (a b : BitVec 32) : List Val := [.int 32 (.val a), .int 32 (.val b)]

/-- The lexicographic order on calls: `(c, d) < (a, b)`. -/
def LexLt (c d a b : BitVec 32) : Prop :=
  c.toNat < a.toNat ∨ (c.toNat = a.toNat ∧ d.toNat < b.toNat)

/-- What every block keeps: an empty frame inside the call from `s₀`, `ack` on top. -/
structure Fr (s₀ s : St) : Prop where
  top : TopFrameEmpty s.mem
  inc : InCall s₀ s
  active : s.active = 0 :: s₀.active

/-- `(x, y)` is below `(a, b)` in the order the loop needs: `x < a`, or the first iteration. -/
def Lex (x y a b : BitVec 32) : Prop := x.toNat < a.toNat ∨ (x = a ∧ y = b)

/-- The cut map. Labels: 0 `%entry`, 1 `%tailrecurse` (phis `x = %m.tr`, `y = %n.tr`),
2 `%if.end`, 3 `%if.end3`, 4 `%if.then`. At every label `ack x y = ack a b`; no owned memory. -/
def cut (a b : BitVec 32) (s₀ : St) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = (args a b).toArray ∧ Fr s₀ s ∧ MProp.emp r
  | (1, ρ), _, s, _, r => ∃ x y, ρ = #[.int 32 (.val a), .int 32 (.val b), .int 32 (.val x),
      .int 32 (.val y)] ∧ Lex x y a b ∧ ackBV x y = ackBV a b ∧ Fr s₀ s ∧ MProp.emp r
  | (2, ρ), _, s, _, r => ∃ x y c, ρ = #[.int 32 (.val a), .int 32 (.val b), .int 32 (.val x),
      .int 32 (.val y), c] ∧ x ≠ 0#32 ∧ Lex x y a b ∧ ackBV x y = ackBV a b ∧ Fr s₀ s ∧
      MProp.emp r
  | (3, ρ), _, s, _, r => ∃ x y c c₁, ρ = #[.int 32 (.val a), .int 32 (.val b), .int 32 (.val x),
      .int 32 (.val y), c, c₁, .int 32 (.val (x - 1#32))] ∧ x ≠ 0#32 ∧ y ≠ 0#32 ∧
      Lex x y a b ∧ ackBV x y = ackBV a b ∧ Fr s₀ s ∧ MProp.emp r
  | (4, ρ), _, s, _, r => ∃ x y c, ρ = #[.int 32 (.val a), .int 32 (.val b), .int 32 (.val x),
      .int 32 (.val y), c] ∧ y + 1#32 = ackBV a b ∧ Fr s₀ s ∧ MProp.emp r
  | _, _, _, _, _ => False

/-- The block measure: `3 x + k` at the loop's labels (`x = %m.tr`, slot 2), above all of them at
the entry. -/
def μ : Label × Env → Nat
  | (0, _) => 3 * 2 ^ 32 + 3
  | (1, ρ) => 3 * Val.natD (ρ.getD 2 .unit) + 3
  | (2, ρ) => 3 * Val.natD (ρ.getD 2 .unit) + 2
  | (3, ρ) => 3 * Val.natD (ρ.getD 2 .unit) + 1
  | _ => 0

/-- The whole-state postcondition of the original: the result, the caller's state kept. -/
abbrev Post (a b : BitVec 32) (s₀ : St) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 32 (.val (ackBV a b))) ∧ St.Kept s₀ s

/-- **The native contract of `ack(c, d)` from `s₀`**, under the pure fact `A`: from `s₀` with
`ackMod`'s functions active only, it returns `ackBV c d` and gives the caller its state back. -/
abbrev AckSpec (A : Prop) (c d : BitVec 32) (tys : List Ty) (s₀ : St) : Prop :=
  LTriple stL (Module.call {} ackMod ⟨.fn 0, [.int 32 (.val c), .int 32 (.val d)], tys, {}⟩)
    (fun _ s _ r => (s = s₀ ∧ (A ∧ activeOK ackMod s)) ∧ MProp.emp r)
    (fun v _ s _ r => (v = .ret (.int 32 (.val (ackBV c d))) ∧ St.Kept s₀ s) ∧ MProp.emp r)
    (fun _ _ _ _ => False) DivPost.total

end

section
variable {w : Who}

theorem size_pos : 0 < ackMod.funcs.size := by decide

theorem Fr.kept {s₀ s s' : St} (h : Fr s₀ s) (hk : St.Kept s s') : Fr s₀ s' := by
  obtain ⟨fr, frs, hf, he⟩ := h.top
  exact ⟨⟨fr, frs, hk.frames.trans hf, he⟩, h.inc.kept hk, hk.active.trans h.active⟩

/-- The inner call `ack(x, y - 1)` is below `(a, b)`. -/
theorem lex_step {a b x y : BitVec 32} (hl : Lex x y a b) (hy : y ≠ 0#32) :
    LexLt x (y - 1#32) a b := by
  rcases hl with hl | ⟨rfl, rfl⟩
  · exact .inl hl
  · exact .inr ⟨rfl, by bv_omega⟩

theorem Fr.activeOK {s₀ s : St} (hfr : Fr s₀ s) (ha : activeOK ackMod s₀) : activeOK ackMod s :=
  fun g hg => by
    rw [hfr.active] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact size_pos
    · exact ha g hg

/-- The loop measure drops on the back edge from `%if.end3`. -/
theorem natD_dec {x : BitVec 32} (hx : x ≠ 0#32) :
    3 * (x - 1#32).toNat + 3 < 3 * x.toNat + 1 := by bv_omega

/-- **`ack`'s body inside the call from `s₀`**, given the contract of every call below `(a, b)`:
it returns `ackBV a b` and gives the caller its state back (`St.Kept s₀`). -/
theorem ack_body (a b : BitVec 32) (s₀ : St) (ha : activeOK ackMod s₀)
    (hC : ∀ c d tys s₁, AckSpec (LexLt c d a b) c d tys s₁) :
    LTriple stL (runBM (fnBody {} ackMod (Module.call {} ackMod) 0 ackMod.f0)
        (0, (args a b).toArray))
      (fun _ s _ r => Fr s₀ s ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (ackBV a b))) ∧ St.Kept s₀ s) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cut a b s₀) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hf, he⟩ => ⟨rfl, hf, he⟩
  match l with
  | 0 =>
    llvm_lvcgen [cut, args]
    vcs_eq 2
    all_goals first | (simp [μ, Env.jump, Val.natD]; omega) | exact .inr ⟨rfl, rfl⟩
  | 1 =>
    llvm_lvcgen [cut]
    vcs_eq 3
    all_goals first
      | (simp [μ, Env.jump, Val.natD]; done)
      | (have hx : x = 0#32 := by simpa using ‹(x == 0#32) = true›
         subst hx; rw [← ackBV_zero, ‹ackBV 0#32 y = ackBV a b›])
  | 2 =>
    llvm_lvcgen [cut]
    vcs_eq 4
    all_goals first
      | (simp [μ, Env.jump, Val.natD]; done)
      | (have hy : y = 0#32 := by simpa using ‹(y == 0#32) = true›
         have hx : x ≠ 0#32 := ‹_›
         subst hy
         first
           | (simp [μ, Env.jump, Val.natD]; bv_omega)
           | (rcases ‹Lex x 0#32 a b› with hl | ⟨rfl, -⟩ <;> left <;> bv_omega)
           | rw [← ackBV_n0 hx, ‹ackBV x 0#32 = ackBV a b›])
  | 3 =>
    llvm_lvcgen [cut] specs [fun c d tys (hlt : LexLt c d a b) => ltripleL_call_keep
      (Φ := Fr s₀) (A := fun s => LexLt c d a b ∧ activeOK ackMod s)
      (fun _ h => ⟨hlt, h.activeOK ha⟩) (fun _ _ h hk => h.kept hk) (hC c d tys)]
      using Fr.top
    vcs_eq 4
    all_goals
      have hx : x ≠ 0#32 := ‹_›
      have hy : y ≠ 0#32 := ‹_›
      have hl : Lex x y a b := ‹_›
    all_goals first
      | exact lex_step hl hy
      | (simp only [μ, Env.jump, Val.natD]; simp; exact natD_dec hx)
      | (rcases hl with hl | ⟨rfl, -⟩ <;> left <;> bv_omega)
      | rw [← ackBV_succ hx hy, ‹ackBV x y = ackBV a b›]
  | 4 =>
    llvm_lvcgen [cut] specs [ltripleL_popFrame_keptU s₀ (Fr s₀) (fun _ h => ⟨h.inc, h.top⟩)]
      using Fr.top
    vcs_eq 0
  | _ + 5 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **`ack` over owned memory**, by well-founded induction on the lexicographic measure of
`(m, n)` (`ProofKit.LexNat`): from a caller state `s₀` whose active functions are the module's,
`ack(m, n)` returns `ackBV m n` and gives the caller its state back (`St.Kept s₀`); any owned
memory passes the call; no outcome, no divergence. -/
theorem ack_call (p : BitVec 32 × BitVec 32) : ∀ (tys : List Ty) (s₀ : St),
    LTriple stL (Module.call {} ackMod ⟨.fn 0, args p.1 p.2, tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ activeOK ackMod s) ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (ackBV p.1 p.2))) ∧ St.Kept s₀ s) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  induction p using (ProofKit.LexNat.wf (fun p : BitVec 32 × BitVec 32 => p.1.toNat)
    (fun p => p.2.toNat)).induction with
  | _ p ih =>
  obtain ⟨a, b⟩ := p
  intro tys s₀
  have hC : ∀ c d tys s₁, AckSpec (LexLt c d a b) c d tys s₁ := fun c d tys s₁ => by
    by_cases h : LexLt c d a b
    · exact (ih (c, d) h tys s₁).pre fun _ _ _ _ ⟨⟨hs, _, ha⟩, he⟩ => ⟨⟨hs, ha⟩, he⟩
    · exact LTriple.of_false fun _ _ _ _ hp => h hp.1.2.1
  refine ltripleL_call_of_body (cfg := {}) (f := 0) (fn := ackMod.f0) rfl rfl
    (A := fun s => s = s₀ ∧ activeOK ackMod s)
    (fun _ hs => ⟨NorecOK.of_module rfl hs.2, .cons (Or.inl rfl) (.cons (Or.inl rfl) (.nil _ _)),
      trivial⟩) fun s₁ ⟨hs₁, ha⟩ => ?_
  subst hs₁
  rw [enterR_of_unrooted s₁ rfl]
  exact (ack_body a b s₁ ha hC).pre fun _ _ _ _ ⟨hs, he⟩ =>
    ⟨hs ▸ ⟨enterSt_topFrameEmpty .., InCall.enter .., rfl⟩, he⟩

/-- **`ack_contract`**, the original's family of relational contracts, from the native contract,
for a caller state whose memory is well formed. -/
theorem ack_contract : ∀ (a : Call) (s₀ : St), s₀.mem.Wf →
    RelContract {} ackMod (fun a => ⟨.fn 0, args a.1 a.2.1, a.2.2, {}⟩)
      (fun _ _ s _ => activeOK ackMod s) (fun a => .ret (.int 32 (.val (ackBV a.1 a.2.1))))
      (fun _ => St.Kept) a s₀ :=
  fun ⟨a, b, tys⟩ s₀ hw => triple_of_ltripleL_pure (ack_call (a, b) tys s₀)
    (fun _ s _ ⟨hs, ha⟩ => ⟨hs ▸ hw, ⟨hs, ha⟩, own_emp s.mem⟩) (fun _ _ _ _ _ _ _ _ hB => hB)

/-- **`ack_total`** (card `ackermann`, termination at `-O1`), the original's statement, for a
caller state whose memory is well formed: for all `m n`, from any caller state whose active
functions are the module's, `ack(m, n)` returns `ackBV m n`, keeps the caller's state, and ends in
no outcome and no divergence (`ET`). -/
theorem ack_total (a b : BitVec 32) (tys : List Ty) (s₀ : St) (hw : s₀.mem.Wf) :
    ⦃fun _ s _ => s = s₀ ∧ activeOK ackMod s⦄
      Module.call {} ackMod ⟨.fn 0, args a b, tys, {}⟩
    ⦃Post a b s₀; ET⦄ :=
  ack_contract (a, b, tys) s₀ hw

/-- `ack_call`'s precondition holds at a concrete caller state: the empty memory, no active
function. -/
example (a b : BitVec 32) (tys : List Ty) :
    BenchProofs.OwnTests.Concrete.Applies (ack_call (w := w) (a, b) tys { mem := Mem.empty })
      { mem := Mem.empty } :=
  fun _ _ => ⟨Mem.Wf.empty, own_mono (fun _ h => ⟨⟨rfl, fun _ hg => by simp at hg⟩, h⟩)
    (own_emp _)⟩

/-- `ack_body`'s precondition holds at the state entering `ack` from the same caller state, with
the contract of every smaller call taken from `ack_call`. -/
example (a b : BitVec 32) :
    BenchProofs.OwnTests.Concrete.Applies
      (ack_body (w := w) a b { mem := Mem.empty } (fun _ hg => by simp at hg)
        fun c d tys s₁ => (ack_call (c, d) tys s₁).pre fun _ _ _ _ ⟨⟨hs, _, ha⟩, he⟩ =>
          ⟨⟨hs, ha⟩, he⟩)
      (enterSt {} 0 {} { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨⟨enterSt_topFrameEmpty .., InCall.enter .., rfl⟩, h⟩) (own_emp _)⟩

end

end CaseStudies.Ported.F4.Ackermann
