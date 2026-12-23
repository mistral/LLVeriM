import LLVM2Lean.Tests.CaseStudies.F6.FloatToIntIR
import LLVM2Lean.Kit.Values.Float
import LLVM2Lean.IR.Own.Float
import LLVM2Lean.IR.Own.CallOfBody
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.Tests.Bench.OwnTests.Concrete

/-!
# Ported F6 `float_to_int`: `to_i32_spec` (what the kit changed), over owned memory

The original's mathematical side (`toI32` against the double's rational value: `ratOf_den_pos`,
`toI32_eq`, `toI32_of_inI32`, `toI32_of_not_inI32`,
over the 76-line `LLVM2Lean/Tests/CaseStudies/Kit/FloatConv/Float.lean`)
is three kit lemmas here (`LLVMKit.Values.fptoi_of_fits`, `fptoi_of_not_fits`,
`fptoi_of_fpRat_none`), and the card's range is `ProofKit.Values.FitsTrunc` as written.

The block is a local triple through the lens `stL`, by `llvm_lvcgen`, `fptosi` by its
specification (`IR/Own/Float.lean`: a `match` on `FP.fptoi`, poison where it is `none`); the call
from it by the native entry rule (`ltripleL_call_of_body`). The contract (`to_i32_kept`) passes
any owned memory and carries the caller's state (`St.Kept`) as a pure fact of its postcondition.
The card's whole-state statements follow with `Mem.Wf` at the call (`IR/Own/Bridge.lean`), and
the card (`LLVM2Lean/Tests/CaseStudies/F6/FloatToInt.lean`) proves its own from them; the module is
`LLVM2Lean/Tests/CaseStudies/F6/FloatToIntIR.lean`'s. The range, the truncation, the arguments and the
postcondition restated here are that module's (`PortCheck`), and the card reads its statements back
through these equalities.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
  LLVMKit.Values ProofKit.Values

namespace CaseStudies.Ported.F6.FloatToInt

open CaseStudies.F6.FloatToInt (ftiMod ftiMod.f0)

/-- `x` truncated toward zero (`0` for a NaN or an infinity, never used there). -/
def trunc (x : BitVec 64) : Int := match fpRat .double x with | some q => truncQ q | none => 0

/-- The card's precondition, `-2^31 - 1 < x < 2^31` on the value of a finite `x`. -/
def InI32 (x : BitVec 64) : Prop :=
  ∃ ng n d, fpRat .double x = some (ng, n, d) ∧ FitsTrunc true 32 (ng, n, d)

/-- What `fptosi double %x to i32` computes (`Spec.fptosi_double`). -/
def toI32 (x : BitVec 64) : PVal 32 :=
  match FP.fptoi true 32 .double x with
  | some r => .val r
  | none => .poison

theorem toI32_of_inI32 {x : BitVec 64} (h : InI32 x) :
    toI32 x = .val (BitVec.ofInt 32 (trunc x)) := by
  obtain ⟨ng, n, d, hq, hr⟩ := h
  simp only [toI32, trunc, fptoi_double_of_fits hq hr, hq]

theorem toI32_of_not_inI32 {x : BitVec 64} (h : ¬ InI32 x) : toI32 x = .poison := by
  unfold toI32
  rcases hq : fpRat .double x with _ | ⟨ng, n, d⟩
  · rw [fptoi_double_of_fpRat_none hq]
  · rw [fptoi_double_of_not_fits hq fun hr => h ⟨ng, n, d, hq, hr⟩]

section
variable [Who]

/-- The arguments of a call of `to_i32`. -/
def args (x : BitVec 64) : List Val := [.int 64 (.val x)]

/-- The cut map: the single block `%entry`, entered with the argument, inside the call from `s₀`,
the innermost frame owning no block, no owned memory. -/
def cut (x : BitVec 64) (s₀ : St) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = (args x).toArray ∧ (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp r
  | _, _, _, _, _ => False

/-- No loop: the measure is constant. -/
def μ : Label × Env → Nat := fun _ => 0

/-- What the call gives: `fptosi`'s result, and the caller's state back. -/
abbrev Post (x : BitVec 64) (s₀ : St) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 32 (toI32 x)) ∧ St.Kept s₀ s

end

section
variable {w : Who}

/-- **The body**: from inside the call from `s₀`, it returns `toI32 x` and gives the caller its
state back. -/
theorem to_i32_body (s₀ : St) (mdl : Module) (g : FnId) (x : BitVec 64)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g ftiMod.f0) (0, (args x).toArray))
      (fun _ s _ r => (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp r)
      (fun v o s hi r => Post x s₀ v o s hi ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cut x s₀) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨ht, he⟩ => ⟨rfl, ht, he⟩
  match l with
  | 0 =>
    llvm_lvcgen [cut, args] specs [ltripleL_popFrame_keptU s₀ (fun s => InCall s₀ s ∧
      TopFrameEmpty s.mem) (fun _ h => h)]
    vcs_eq 2
    all_goals simp_all [toI32]
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **The contract over owned memory**, in any containing module: from a caller state `s₀` where
`g` is not active, the call returns `fptosi`'s result `toI32 x` and gives the caller its state back;
any owned memory passes it, and there is no UB. -/
theorem to_i32_kept (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ftiMod.f0)
    (x : BitVec 64) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args x, tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active) ∧ MProp.emp r)
      (fun v o s hi r => Post x s₀ v o s hi ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_of_body (cfg := {}) hg rfl (A := fun s => s = s₀ ∧ g ∉ s.active)
    (fun _ hs => ⟨NorecOK.of_not_mem hs.2, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
    fun s₁ ⟨hs₁, _⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ rfl]
      exact (to_i32_body s₁ mdl g x _).pre fun _ _ _ _ ⟨hs, he⟩ =>
        ⟨hs ▸ ⟨InCall.enter .., enterSt_topFrameEmpty ..⟩, he⟩

/-- **The call** (whole state, from the contract): the call returns `toI32 x` and keeps the
caller's state, with `Mem.Wf` at the call. -/
theorem to_i32_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ftiMod.f0)
    (x : BitVec 64) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args x, tys, {}⟩
    ⦃Post x s₀; ET⦄ := by
  llvm_from_native (to_i32_kept mdl g hg x tys s₀)

/-- **`to_i32_spec`** (the card's target): for a double `x` with `-2^31 - 1 < x < 2^31`, the call
returns `x` truncated toward zero, not poison, keeps the caller's state, and has no UB. -/
theorem to_i32_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ftiMod.f0)
    (x : BitVec 64) (hx : InI32 x) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args x, tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (BitVec.ofInt 32 (trunc x)))) ∧ St.Kept s₀ s; ET⦄ := by
  rw [← toI32_of_inI32 hx]; exact to_i32_call mdl g hg x tys s₀

/-- **Outside the range, poison**: the call still returns, with poison, and has no UB itself. -/
theorem to_i32_poison (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ftiMod.f0)
    (x : BitVec 64) (hx : ¬ InI32 x) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args x, tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 .poison) ∧ St.Kept s₀ s; ET⦄ := by
  rw [← toI32_of_not_inI32 hx]; exact to_i32_call mdl g hg x tys s₀

end

section PortCheck
variable {w : Who}

/-! The definitions the card's statements use, restated above, are the IR module's
(`LLVM2Lean/Tests/CaseStudies/F6/FloatToIntIR.lean`); the card reads its statements back through these
equalities. -/

/-- The range is the card's. -/
theorem inI32_eq : InI32 = CaseStudies.F6.FloatToInt.InI32 := rfl

/-- The truncation is the card's. -/
theorem trunc_eq : trunc = CaseStudies.F6.FloatToInt.trunc := rfl

/-- The arguments are the card's. -/
theorem args_eq : args = CaseStudies.F6.FloatToInt.args := rfl

/-- The postcondition (`fptosi`'s result, the caller's state kept) is the card's. -/
theorem post_eq : Post = CaseStudies.F6.FloatToInt.Post := rfl

end PortCheck

/-! ## The contracts apply

Each native contract's precondition, nothing framed, holds at a concrete state with a well-formed
memory (`Applies`): the empty state for the call, the state entering the call from it for the body;
the re-derived precondition, `Mem.Wf` included, holds at the empty state. -/

section Applies
variable {w : Who}
open BenchProofs.OwnTests.Concrete (Applies)
open BenchProofs.B1 (stEmpty)

theorem to_i32_kept_applies (x : BitVec 64) :
    Applies (to_i32_kept (w := w) ftiMod 0 rfl x [] stEmpty) stEmpty := by
  concrete_applies

theorem to_i32_body_applies (x : BitVec 64) :
    Applies (to_i32_body (w := w) stEmpty ftiMod 0 x (Module.call {} ftiMod))
      (enterSt {} 0 {} stEmpty) := by
  concrete_applies

example (x : BitVec 64) :
    wp (Module.call {} ftiMod ⟨.fn 0, args x, [], {}⟩ : M Ret) (Post x stEmpty) ET Orc.zero
      stEmpty [] :=
  (to_i32_call (w := w) ftiMod 0 rfl x [] stEmpty).le_wp Orc.zero stEmpty []
    ⟨rfl, List.not_mem_nil, Mem.Wf.empty⟩

end Applies

end CaseStudies.Ported.F6.FloatToInt
