import LLVM2Lean.Tests.CaseStudies.F6.NewtonSqrtIR
import LLVM2Lean.Kit.VC.OwnNamed
import LLVM2Lean.IR.Own.Float
import LLVM2Lean.IR.Own.CallOfBody
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.Tests.Bench.OwnTests.Concrete

/-!
# `newton_sqrt` (family F6), over owned memory

The contract of `LLVM2Lean/Tests/CaseStudies/F6/NewtonSqrt.lean` (`newton_call`) on the same IR (`nsMod`, imported).
The body is a local triple through the lens `stL`, block by block, by `llvm_lvcgen`, with the cut
map and the measure keyed on source labels (`llvm_labels`: `L.entry`, `L.if_end`, `L.for_body`,
`L.return_` of `nsMod.f0`) and the call from it by the native entry rule (`ltripleL_call_of_body`).
The floating-point steps go through `IR/Own/Float.lean`: a comparison and a `select` are
deterministic; an arithmetic step whose result is not a NaN gives its bits and keeps the state,
which the loop block (`blk_for_body`) shows from the loop on the bits (`go_succ`). The contract
(`newton_kept`) passes any owned memory and carries the caller's state (`St.Kept`) as a pure fact of
its postcondition; the card's whole-state statements follow with `Mem.Wf` at the call
(`IR/Own/Bridge.lean`), and the card proves its own from them. Only the IR is taken from the
original (`LLVM2Lean/Tests/CaseStudies/F6/NewtonSqrtIR.lean`, `open … (nsMod nsMod.f0)`); the bit-level spec
(`step`, `go`, `newton`) is restated and checked against the original's in `PortCheck`.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
  BenchProofs.B2

llvm_labels CaseStudies.F6.NewtonSqrt.nsMod

namespace CaseStudies.Ported.F6.NewtonSqrt

open CaseStudies.F6.NewtonSqrt (nsMod nsMod.f0)
open CaseStudies.F6.NewtonSqrt.nsMod.f0

/-- LLVM2Lean's NaN default (`SemCfg`'s `fp`, `{}`). -/
abbrev nd : NanDefault := ({} : SemCfg).fp.nan

/-- `0.5` as the `.ll` spells it. -/
abbrev half : BitVec 64 := 0x3FE0000000000000#64
/-- `1.0` as the `.ll` spells it. -/
abbrev one : BitVec 64 := 0x3FF0000000000000#64

/-- One step, `0.5 * (x + a / x)` as the `.ll` computes it (`fdiv`, `fadd`, `fmul` by `0.5`): the
bits, or `none` when a result is a NaN. -/
def step (a x : BitVec 64) : Option (BitVec 64) :=
  match FBinOp.fdiv.bits nd .double a x with
  | .bits d => match FBinOp.fadd.bits nd .double x d with
    | .bits t => match FBinOp.fmul.bits nd .double t half with
      | .bits m => some m
      | _ => none
    | _ => none
  | _ => none

/-- The loop from `x` with `k` iterations left: stop at `x` when the step gives `x` back
(`fcmp oeq`), at the step's value when the 64th iteration ends. -/
def go (a : BitVec 64) : Nat → BitVec 64 → Option (BitVec 64)
  | 0, x => some x
  | k + 1, x => match step a x with
    | some m => if FCmpPred.oeq.bits .double m x then some x else if k = 0 then some m else go a k m
    | none => none

/-- `newton_sqrt` on the bits: `0.0` unless `a > 0` or `a` is a NaN (`fcmp ugt`); the start is
`a` when `a > 1` (`fcmp ogt`), else `1.0`. -/
def newton (a : BitVec 64) : Option (BitVec 64) :=
  if FCmpPred.ugt.bits .double a 0#64 then
    go a 64 (if FCmpPred.ogt.bits .double a one then a else one)
  else some 0

/-- **`newton_spec`'s value** (card): `newton 2.0 = 1.4142135623730949`, by evaluation. -/
theorem newton_two : newton 0x4000000000000000#64 = some 0x3FF6A09E667F3BCC#64 := by
  decide +kernel

/-- A step that is `some m` is three operations without a NaN. -/
theorem step_some {a x m : BitVec 64} (h : step a x = some m) :
    ∃ d t : BitVec 64, FBinOp.fdiv.bits nd .double a x = .bits d ∧
      FBinOp.fadd.bits nd .double x d = .bits t ∧ FBinOp.fmul.bits nd .double t half = .bits m := by
  unfold step at h
  generalize hd : FBinOp.fdiv.bits nd .double a x = rd at h
  cases rd with
  | bits d =>
    simp only at h
    generalize ht : FBinOp.fadd.bits nd .double x d = rt at h
    cases rt with
    | bits t =>
      simp only at h
      generalize hm : FBinOp.fmul.bits nd .double t half = rm at h
      cases rm with
      | bits m' => cases h; exact ⟨d, t, rfl, ht, hm⟩
      | _ => simp at h
    | _ => simp at h
  | _ => simp at h

/-- One more iteration of a loop that gives `r`: its three operations have no NaN. -/
theorem go_succ {a x r : BitVec 64} {k : Nat} (h : go a (k + 1) x = some r) :
    ∃ d t m : BitVec 64, FBinOp.fdiv.bits nd .double a x = .bits d ∧
      FBinOp.fadd.bits nd .double x d = .bits t ∧ FBinOp.fmul.bits nd .double t half = .bits m ∧
      (if FCmpPred.oeq.bits .double m x then some x else if k = 0 then some m else go a k m) =
        some r := by
  unfold go at h
  generalize hs : step a x = rs at h
  cases rs with
  | some m =>
    obtain ⟨d, t, hd, ht, hm'⟩ := step_some hs
    exact ⟨d, t, m, hd, ht, hm', h⟩
  | none => simp at h

section
variable [Who]

/-- The argument of a call of `newton_sqrt`. -/
def args (a : BitVec 64) : List Val := [.int 64 (.val a)]

/-- The cut map, keyed on source labels, inside the call from `s₀`, the innermost frame owning no
block, no owned memory. -/
def cut (a r : BitVec 64) (s₀ : St) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (L.entry, ρ), _, s, _, rs => ρ = (args a).toArray ∧ newton a = some r ∧
      (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp rs
  | (L.if_end, ρ), _, s, _, rs => (∃ c, ρ = #[.int 64 (.val a), c]) ∧
      FCmpPred.ugt.bits .double a 0#64 ∧ newton a = some r ∧
      (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp rs
  | (L.for_body, ρ), _, s, _, rs => (∃ (c c1 c2 : Val) (i : BitVec 32) (x : BitVec 64),
      ρ = #[.int 64 (.val a), c, c1, c2, .int 32 (.val i), .int 64 (.val x)] ∧ i.toNat < 64 ∧
      go a (64 - i.toNat) x = some r) ∧ (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp rs
  | (L.return_, ρ), _, s, _, rs => (∃ c, ρ = #[.int 64 (.val a), c, .int 64 (.val r)]) ∧
      (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp rs
  | _, _, _, _, _ => False

/-- The measure, keyed on source labels: the iterations left. -/
def μ : Label × Env → Nat
  | (L.entry, _) => 200
  | (L.if_end, _) => 100
  | (L.for_body, ρ) => 64 - Val.natD (ρ.getD 4 .unit)
  | _ => 0

/-- The postcondition: the result `r`, the caller's state kept. -/
abbrev Post (r : BitVec 64) (s₀ : St) : Ret → SemM.Assn St Event :=
  fun v _ s _ => v = .ret (.int 64 (.val r)) ∧ St.Kept s₀ s

/-- A block's local triple: from inside the call, the postcondition at a return, the cut map with a
smaller measure at a jump (`blockPost`). -/
abbrev BT (mdl : Module) (g : FnId) (a r : BitVec 64) (s₀ : St) (l : Label) (ρ : Env)
    (call : CallTarget → M Ret) : Prop :=
  LTriple stL (fnBody {} mdl call g nsMod.f0 (l, ρ)).run
    (fun _ s _ rs => (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp rs)
    (blockPost (cut a r s₀) μ (fun v o s hi rs => Post r s₀ v o s hi ∧ MProp.emp rs) (l, ρ))
    (fun _ _ _ _ => False) DivPost.total

end

section
variable {w : Who}

/-- The loop counter's step `i + 1` (`add nuw nsw`) below 64: no overflow. -/
theorem counter {i : BitVec 32} (hi : i.toNat < 64) :
    i.saddOverflow 1#32 = false ∧ i.uaddOverflow 1#32 = false ∧
      (i + 1#32).toNat = i.toNat + 1 := by
  refine ⟨?_, ?_, by rw [BitVec.toNat_add]; simp; omega⟩
  · simp only [BitVec.saddOverflow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    have := BitVec.toInt_eq_toNat_of_msb (x := i) (by
      simp only [BitVec.msb_eq_false_iff_two_mul_lt]; omega)
    rw [this]; simp; omega
  · simp only [BitVec.uaddOverflow, decide_eq_false_iff_not]; simp; omega

/-- **`%for.body` when the step gives `x` back** (`fcmp oeq`): `%return` with `x`. The step's
three operations give `d`, `t`, `m`, none a NaN. -/
theorem blk_for_body_eq (s₀ : St) (mdl : Module) (g : FnId) (a : BitVec 64) (c c1 c2 : Val)
    (i : BitVec 32) (x d t m : BitVec 64) (hi : i.toNat < 64)
    (hd : FBinOp.fdiv.bits NanDefault.preferred .double a x = .bits d)
    (ht : FBinOp.fadd.bits NanDefault.preferred .double x d = .bits t)
    (hm : FBinOp.fmul.bits NanDefault.preferred .double t half = .bits m)
    (hc : FCmpPred.oeq.bits .double m x = true) (call : CallTarget → M Ret) :
    BT mdl g a x s₀ L.for_body #[.int 64 (.val a), c, c1, c2, .int 32 (.val i), .int 64 (.val x)]
      call := by
  obtain ⟨hs, hu, -⟩ := counter hi
  unfold BT
  llvm_lvcgen [cut, FTy.width, dflt_bits, isNaN_bits, selectWith_ofBool, blockPost, Env.jump,
    hs, hu, hd, ht, hm, hc]
  vcs_eq 1
  simp [μ]; omega

/-- **`%for.body` when the step does not give `x` back**: `%return` with the step's value `m` at
the 64th iteration (`k = 0`), else `%for.body` from `m`. -/
theorem blk_for_body_ne (s₀ : St) (mdl : Module) (g : FnId) (a r : BitVec 64) (c c1 c2 : Val)
    (i : BitVec 32) (x d t m : BitVec 64) (k : Nat) (hi : i.toNat < 64)
    (hk : 64 - i.toNat = k + 1)
    (hd : FBinOp.fdiv.bits NanDefault.preferred .double a x = .bits d)
    (ht : FBinOp.fadd.bits NanDefault.preferred .double x d = .bits t)
    (hm : FBinOp.fmul.bits NanDefault.preferred .double t half = .bits m)
    (hc : FCmpPred.oeq.bits .double m x = false)
    (hgo : (if k = 0 then some m else go a k m) = some r) (call : CallTarget → M Ret) :
    BT mdl g a r s₀ L.for_body #[.int 64 (.val a), c, c1, c2, .int 32 (.val i), .int 64 (.val x)]
      call := by
  obtain ⟨hs, hu, hi1⟩ := counter hi
  unfold BT
  llvm_lvcgen [cut, FTy.width, dflt_bits, isNaN_bits, selectWith_ofBool, blockPost, Env.jump,
    hs, hu, hd, ht, hm, hc]
  vcs_eq 3
  · simp [μ]; omega
  · have he : i + 1#32 = 64#32 := beq_iff_eq.mp ‹(i + 1#32 == 64#32) = true›
    have hk0 : k = 0 := by
      have := congrArg BitVec.toNat he; rw [hi1] at this; simp at this; omega
    simp only [hk0, ↓reduceIte, Option.some.injEq] at hgo; subst hgo
    exact ⟨c, rfl⟩
  · simp [μ, Val.natD, hi1]; omega

/-- **`%for.body`**: one step of the loop from `x` (`go_succ`: no NaN), then `%return` when the
step gives `x` back (`fcmp oeq`) or at the 64th iteration, else `%for.body` again. -/
theorem blk_for_body (s₀ : St) (mdl : Module) (g : FnId) (a r : BitVec 64) (c c1 c2 : Val)
    (i : BitVec 32) (x : BitVec 64) (hi : i.toNat < 64) (h : go a (64 - i.toNat) x = some r)
    (call : CallTarget → M Ret) :
    BT mdl g a r s₀ L.for_body #[.int 64 (.val a), c, c1, c2, .int 32 (.val i), .int 64 (.val x)]
      call := by
  obtain ⟨k, hk⟩ : ∃ k, 64 - i.toNat = k + 1 := ⟨63 - i.toNat, by omega⟩
  rw [hk] at h
  obtain ⟨d, t, m, hd, ht, hm, hgo⟩ := go_succ h
  cases hc : FCmpPred.oeq.bits .double m x
  · simp only [hc, Bool.false_eq_true, ite_false] at hgo
    exact blk_for_body_ne s₀ mdl g a r c c1 c2 i x d t m k hi hk hd ht hm hc hgo call
  · simp only [hc, ite_true, Option.some.injEq] at hgo; subst hgo
    exact blk_for_body_eq s₀ mdl g a c c1 c2 i x d t m hi hd ht hm hc call

/-- **The body**: from inside the call from `s₀`, when the loop on the bits gives `r`, it returns
`r` at every oracle and gives the caller its state back. -/
theorem newton_body (s₀ : St) (mdl : Module) (g : FnId) (a r : BitVec 64)
    (h : newton a = some r) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g nsMod.f0) (L.entry, (args a).toArray))
      (fun _ s _ rs => (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp rs)
      (fun v o s hi rs => Post r s₀ v o s hi ∧ MProp.emp rs)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cut a r s₀) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨ht, he⟩ => ⟨rfl, h, ht, he⟩
  match l with
  | L.entry =>
    llvm_lvcs [cut, args, FTy.width]
    case if_end.dec => simp [μ]
    case return_.dec => simp [μ]
    case return_.inv =>
      simp only [newton, h_cmp, Bool.false_eq_true, ite_false, Option.some.injEq] at h
      exact h
  | L.if_end =>
    llvm_lvcs [cut, FTy.width]
    case for_body.dec => simp [μ, Val.natD]
    case for_body.inv =>
      simp only [newton, h_cond, ite_true] at h
      by_cases hc : FCmpPred.ogt.bits .double a one
      · exact ⟨a, by simp [PVal.selectWith, hc], by simpa [hc] using h⟩
      · exact ⟨one, by simp [PVal.selectWith, hc], by simpa [hc] using h⟩
  | L.for_body =>
    refine (LTriple.exists (A := Val × Val × Val × BitVec 32 × BitVec 64)
      (P := fun ⟨c, c1, c2, i, x⟩ _ s _ rs => (ρ = #[.int 64 (.val a), c, c1, c2,
        .int 32 (.val i), .int 64 (.val x)] ∧ i.toNat < 64 ∧ go a (64 - i.toNat) x = some r) ∧
        (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp rs)
      fun ⟨c, c1, c2, i, x⟩ => LTriple.pure_pre fun ⟨hρ, hi, hgo⟩ => hρ ▸
        (blk_for_body s₀ mdl g a r c c1 c2 i x hi hgo call).post
          fun v _ _ _ _ h => by cases v <;> exact h).pre
      fun _ _ _ _ ⟨⟨c, c1, c2, i, x, h⟩, hs⟩ => ⟨⟨c, c1, c2, i, x⟩, h, hs⟩
  | L.return_ =>
    llvm_lvcs [cut] specs [ltripleL_popFrame_keptU s₀ (fun s => InCall s₀ s ∧
      TopFrameEmpty s.mem) (fun _ h => h)]
  | _ + 4 => exact LTriple.of_false fun _ _ _ _ h => h

end

section
variable {w : Who}

/-- **The contract over owned memory**, in any containing module: from a caller state `s₀` where
`g` is not active, when the loop on the bits gives `r`, the call returns `r` at every oracle and
gives the caller its state back; any owned memory passes it, and there is no UB and no
divergence. -/
theorem newton_kept (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some nsMod.f0)
    (a r : BitVec 64) (h : newton a = some r) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args a, tys, {}⟩ : M Ret)
      (fun _ s _ rs => (s = s₀ ∧ g ∉ s.active) ∧ MProp.emp rs)
      (fun v o s hi rs => Post r s₀ v o s hi ∧ MProp.emp rs)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_of_body (cfg := {}) hg rfl (A := fun s => s = s₀ ∧ g ∉ s.active)
    (fun _ hs => ⟨NorecOK.of_not_mem hs.2, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
    fun s₁ ⟨hs₁, _⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ rfl]
      exact (newton_body s₁ mdl g a r h _).pre fun _ _ _ _ ⟨hs, he⟩ =>
        ⟨hs ▸ ⟨InCall.enter .., enterSt_topFrameEmpty ..⟩, he⟩

/-- **`newton_sqrt` at `-O1`, bit for bit** (whole state, from the contract): when the loop on the
bits gives `r`, the call returns `r` at every oracle, keeps the caller's state, and has no UB, no
`unsupported` outcome and no divergence, from a caller state whose memory is well formed. -/
theorem newton_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some nsMod.f0)
    (a r : BitVec 64) (h : newton a = some r) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args a, tys, {}⟩
    ⦃Post r s₀; ET⦄ := by
  llvm_from_native (newton_kept mdl g hg a r h tys s₀)

/-- **`newton_spec`**: `newton_sqrt(2.0)` returns `0x3FF6A09E667F3BCC`, totally, at every
oracle. -/
theorem newton_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some nsMod.f0)
    (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args 0x4000000000000000#64, tys, {}⟩
    ⦃Post 0x3FF6A09E667F3BCC#64 s₀; ET⦄ :=
  newton_call mdl g hg _ _ newton_two tys s₀

end

section PortCheck
variable {w : Who}

/-- The step is the original's. -/
theorem step_eq : step = CaseStudies.F6.NewtonSqrt.step := rfl

/-- The loop is the original's. -/
theorem go_eq : go = CaseStudies.F6.NewtonSqrt.go := by
  funext a k x
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [go, CaseStudies.F6.NewtonSqrt.go, step_eq, ih]
    all_goals rfl

/-- `newton` is the original's. -/
theorem newton_eq : newton = CaseStudies.F6.NewtonSqrt.newton := by
  funext a; unfold newton CaseStudies.F6.NewtonSqrt.newton; rw [go_eq]

end PortCheck

/-! ## The contracts apply

Each native contract's precondition, nothing framed, holds at a concrete state with a well-formed
memory (`Applies`): the empty state for the call, the state entering the call from it for the body;
the re-derived precondition, `Mem.Wf` included, holds at the empty state. -/

section Applies
variable {w : Who}
open BenchProofs.OwnTests.Concrete (Applies)
open BenchProofs.B1 (stEmpty)

theorem newton_kept_applies :
    Applies (newton_kept (w := w) nsMod 0 rfl _ _ newton_two [] stEmpty) stEmpty := by
  concrete_applies

theorem newton_body_applies :
    Applies (newton_body (w := w) stEmpty nsMod 0 _ _ newton_two (Module.call {} nsMod))
      (enterSt {} 0 {} stEmpty) := by
  concrete_applies

example :
    wp (Module.call {} nsMod ⟨.fn 0, args 0x4000000000000000#64, [], {}⟩ : M Ret)
      (Post 0x3FF6A09E667F3BCC#64 stEmpty) ET Orc.zero stEmpty [] :=
  (newton_spec (w := w) nsMod 0 rfl [] stEmpty).le_wp Orc.zero stEmpty []
    ⟨rfl, List.not_mem_nil, Mem.Wf.empty⟩

end Applies

end CaseStudies.Ported.F6.NewtonSqrt
