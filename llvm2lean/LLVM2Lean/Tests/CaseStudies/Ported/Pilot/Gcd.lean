import LLVM2Lean.Tests.CaseStudies.Pilot.GcdIR
import LLVM2Lean.Kit.VC.OwnNamed
import LLVM2Lean.IR.Own.CallOfBody
import LLVM2Lean.IR.Own.CallBody
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.Tests.Bench.OwnTests.Concrete
import LLVM2Lean.IR.Progress.AliasMd

/-!
# Pilot `gcd` (family F1), over owned memory

The contracts of `LLVM2Lean/Tests/CaseStudies/Pilot/Gcd.lean` (`gcd_spec`, `main_spec`, `main_safe`) on the same IR
(`gcdMod`, imported), as local triples through the lens `stL` with no whole-state proof underneath:
`gcd`'s body block by block by `llvm_lvcs` (the cut map and the measure keyed on source labels,
`llvm_labels`: `L.entry`, `L.while_body`, `L.while_end` of `gcdMod.f0`), `main`'s one block by
`llvm_lvcgen` with `gcd`'s contract at its three calls (`ltripleL_call_keep`), each call from its
body by the native entry rule (`ltripleL_call_of_body`). The contracts pass any owned memory and
carry the caller's state (`St.Kept`) as a pure fact of their postconditions (`gcd_kept`,
`main_kept`); the original statements follow with `Mem.Wf` at the call (`IR/Own/Bridge.lean`), and
the card proves its own from them. The IR is `LLVM2Lean/Tests/CaseStudies/Pilot/GcdIR.lean`'s.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
  BenchProofs.B2

llvm_labels CaseStudies.Pilot.Gcd.gcdMod

namespace CaseStudies.Ported.Pilot.Gcd

open CaseStudies.Pilot.Gcd (gcdMod gcdMod.f0 gcdMod.f1)
open CaseStudies.Pilot.Gcd.gcdMod.f0

section
variable [Who]

/-- The arguments of a call of `gcd`. -/
def args (a b : BitVec 32) : List Val := [.int 32 (.val a), .int 32 (.val b)]

/-- The mathematical result, at width 32. -/
def gcdBV (a b : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (Nat.gcd a.toNat b.toNat)

/-- The cut map, keyed on source labels, inside the call from `s₀`, the innermost frame owning no
block, no owned memory. At `%while.body` the phis hold
`x = %a.addr.06` and `y = %b.addr.05`, with `y ≠ 0` and `gcd x y = gcd a b`; at `%while.end` the phi
is the result. -/
def cut (a b : BitVec 32) (s₀ : St) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (L.entry, ρ), _, s, _, rs => ρ = (args a b).toArray ∧ (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧
      MProp.emp rs
  | (L.while_body, ρ), _, s, _, rs => (∃ c x y, ρ = #[.int 32 (.val a), .int 32 (.val b), c,
      .int 32 (.val x), .int 32 (.val y)] ∧ y ≠ 0 ∧
      Nat.gcd x.toNat y.toNat = Nat.gcd a.toNat b.toNat) ∧ (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧
      MProp.emp rs
  | (L.while_end, ρ), _, s, _, rs => (∃ c, ρ = #[.int 32 (.val a), .int 32 (.val b), c,
      .int 32 (.val (gcdBV a b))]) ∧ (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp rs
  | _, _, _, _, _ => False

/-- The measure, keyed on source labels: at `%while.body`, the divisor `y` plus one, which
decreases at each iteration. -/
def μ : Label × Env → Nat
  | (L.entry, _) => 2 ^ 32 + 1
  | (L.while_body, ρ) => Val.natD (ρ.getD 4 .unit) + 1
  | _ => 0

/-- The postcondition: the result `gcd a b`, the caller's state kept. -/
abbrev Post (a b : BitVec 32) (s₀ : St) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 32 (.val (gcdBV a b))) ∧ St.Kept s₀ s

/-- A block's local triple: from inside the call, the postcondition at a return, the cut map with a
smaller measure at a jump (`blockPost`). -/
abbrev BT (mdl : Module) (g : FnId) (a b : BitVec 32) (s₀ : St) (l : Label) (ρ : Env)
    (call : CallTarget → M Ret) : Prop :=
  LTriple stL (fnBody {} mdl call g gcdMod.f0 (l, ρ)).run
    (fun _ s _ rs => (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp rs)
    (blockPost (cut a b s₀) μ (fun v o s hi rs => Post a b s₀ v o s hi ∧ MProp.emp rs) (l, ρ))
    (fun _ _ _ _ => False) DivPost.total

end

section
variable {w : Who}

/-- `gcd x y` where `x % y = 0` is `y`. -/
theorem gcd_of_umod_zero (x y : BitVec 32) (h : x.umod y = 0#32) :
    Nat.gcd x.toNat y.toNat = y.toNat := by
  have hm : x.toNat % y.toNat = 0 := by
    have := congrArg BitVec.toNat h; simpa [BitVec.toNat_umod] using this
  exact Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero hm)

/-- Euclid's step on the bits. -/
theorem gcd_step (x y : BitVec 32) :
    Nat.gcd y.toNat (x.umod y).toNat = Nat.gcd x.toNat y.toNat := by
  have h : (x.umod y).toNat = x.toNat % y.toNat := BitVec.toNat_umod
  rw [h, Nat.gcd_comm y.toNat, ← Nat.gcd_rec, Nat.gcd_comm]

/-- **`%while.body`**: Euclid's step on `x`, `y` (`y ≠ 0`), then `%while.end` with `y` when the
remainder is zero, else `%while.body` again. -/
theorem blk_while_body (s₀ : St) (mdl : Module) (g : FnId) (a b : BitVec 32) (c : Val)
    (x y : BitVec 32) (hy : y ≠ 0) (hg : Nat.gcd x.toNat y.toNat = Nat.gcd a.toNat b.toNat)
    (call : CallTarget → M Ret) :
    BT mdl g a b s₀ L.while_body
      #[.int 32 (.val a), .int 32 (.val b), c, .int 32 (.val x), .int 32 (.val y)] call := by
  llvm_lvcs [cut, blockPost]
  vcs_eq 4
  case while_end.dec => simp [μ]
  case while_end.inv =>
    rw [gcdBV, ← hg, gcd_of_umod_zero x y (by simpa using h_cmp_not_2)]; simp
  case while_body.dec =>
    have : (x.umod y).toNat = x.toNat % y.toNat := BitVec.toNat_umod
    have := Nat.mod_lt x.toNat (Nat.pos_of_ne_zero (by simpa [← BitVec.toNat_inj] using hy))
    simp [μ, Val.natD]; omega
  case while_body.inv => rw [gcd_step, hg]

/-- **`gcd`'s body**: from inside the call from `s₀`, it returns `gcd a b` and gives the caller
its state back. -/
theorem gcd_body (s₀ : St) (mdl : Module) (g : FnId) (a b : BitVec 32)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g gcdMod.f0) (L.entry, (args a b).toArray))
      (fun _ s _ rs => (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp rs)
      (fun v o s hi rs => Post a b s₀ v o s hi ∧ MProp.emp rs)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cut a b s₀) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨ht, he⟩ => ⟨rfl, ht, he⟩
  match l with
  | L.entry =>
    llvm_lvcs [cut, args]
    vcs_eq 3
    case while_end.dec => simp [μ]
    case while_end.inv =>
      simp only [beq_iff_eq] at h_cmp_not4; subst h_cmp_not4
      simp [gcdBV]
    case while_body.dec => simp [μ, Val.natD]; omega
  | L.while_body =>
    refine (LTriple.exists (A := Val × BitVec 32 × BitVec 32)
      (P := fun ⟨c, x, y⟩ _ s _ rs => (ρ = #[.int 32 (.val a), .int 32 (.val b), c,
        .int 32 (.val x), .int 32 (.val y)] ∧ y ≠ 0 ∧
        Nat.gcd x.toNat y.toNat = Nat.gcd a.toNat b.toNat) ∧
        (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp rs)
      fun ⟨c, x, y⟩ => LTriple.pure_pre fun ⟨hρ, hy, hg⟩ => hρ ▸
        (blk_while_body s₀ mdl g a b c x y hy hg call).post
          fun v _ _ _ _ h => by cases v <;> exact h).pre
      fun _ _ _ _ ⟨⟨c, x, y, h⟩, hs⟩ => ⟨⟨c, x, y⟩, h, hs⟩
  | L.while_end =>
    llvm_lvcs [cut] specs [ltripleL_popFrame_keptU s₀ (fun s => InCall s₀ s ∧
      TopFrameEmpty s.mem) (fun _ h => h)]
    vcs_eq 0
  | _ + 3 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **`gcd`'s contract over owned memory**, in any containing module: from a caller state `s₀`
where `gcd` is not active, the call returns `Nat.gcd a b` (at width 32) and gives the caller its
state back; any owned memory passes it, and there is no UB and no divergence. -/
theorem gcd_kept (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some gcdMod.f0)
    (a b : BitVec 32) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args a b, tys, {}⟩ : M Ret)
      (fun _ s _ rs => (s = s₀ ∧ g ∉ s.active) ∧ MProp.emp rs)
      (fun v _ s _ rs => (v = .ret (.int 32 (.val (gcdBV a b))) ∧ St.Kept s₀ s) ∧ MProp.emp rs)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_of_body (cfg := {}) hg rfl (A := fun s => s = s₀ ∧ g ∉ s.active)
    (fun _ hs => ⟨NorecOK.of_not_mem hs.2,
      .cons (Or.inl rfl) (.cons (Or.inl rfl) (.nil _ _)), trivial⟩)
    fun s₁ ⟨hs₁, _⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ rfl]
      exact (gcd_body s₁ mdl g a b _).pre fun _ _ _ _ ⟨hs, he⟩ =>
        ⟨hs ▸ ⟨InCall.enter .., enterSt_topFrameEmpty ..⟩, he⟩

/-- **`gcd`, total correctness at `-O1`** (whole state, from the contract): in any module whose
function `g` is this `gcd`, from any caller state where `gcd` is not active and whose memory is well
formed, the call returns `Nat.gcd a b` (at width 32), keeps the caller's state, and has no UB, no
`unsupported` outcome and no divergence. -/
theorem gcd_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some gcdMod.f0)
    (a b : BitVec 32) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args a b, tys, {}⟩
    ⦃Post a b s₀; ET⦄ := by
  llvm_from_native (gcd_kept mdl g hg a b tys s₀)

/-- `gcd_spec` as a continuation-style call rule: the caller continues at the result, its facts
kept through `St.Kept`, from a well-formed memory. -/
theorem gcd_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some gcdMod.f0)
    (a b : BitVec 32) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, args a b, tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ s.mem.Wf) ⊓ fun o s _ => ∀ s' h', St.Kept s s' →
        Q (.ret (.int 32 (.val (gcdBV a b)))) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_rel_total (fun s₀ => gcd_spec mdl g hg a b tys s₀) Q EU

end

section
variable [Who]

/-- What `main`'s block keeps between its calls: its frame holds no block, it is in the call from
`s₀`, and `gcd` is not active. -/
structure Inv (s₀ s : St) : Prop where
  /-- `main`'s frame holds no block. -/
  top : TopFrameEmpty s.mem
  /-- In the call from `s₀`. -/
  inc : InCall s₀ s
  /-- `gcd` is not active. -/
  na : 0 ∉ s.active

/-- The cut map of `main`: its one block, from its entry. -/
def cutM (s₀ : St) : Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, rs => ρ = #[] ∧ Inv s₀ s ∧ MProp.emp rs
  | _, _, _, _, _ => False

end

section
variable {w : Who}

theorem Inv.kept {s₀ s s' : St} (h : Inv s₀ s) (hk : St.Kept s s') : Inv s₀ s' := by
  obtain ⟨fr, frs, hf, he⟩ := h.top
  exact ⟨⟨fr, frs, hk.frames.trans hf, he⟩, h.inc.kept hk, by rw [hk.active]; exact h.na⟩

open MProp in
/-- `gcd`'s contract at a call inside `main`'s block: `main`'s facts kept (`ltripleL_call_keep`). -/
theorem gcd_keep (s₀ : St) {a b : BitVec 32} {tys : List Ty}
    (G : MProp BlockId (BlockId × Nat) (Option Byte) Live)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) :
    LTriple stL (Module.call {} gcdMod ⟨.fn 0, [.int 32 (.val a), .int 32 (.val b)], tys, {}⟩)
      (fun _ s _ r => Inv s₀ s ∧ (MProp.emp ∗ G) r)
      (fun v _ s _ r => v = .ret (.int 32 (.val (gcdBV a b))) ∧ Inv s₀ s ∧ (MProp.emp ∗ G) r)
      QE DivPost.total :=
  ltripleL_call_keep (fun _ h => h.na) (fun _ _ h hk => h.kept hk)
    (gcd_kept gcdMod 0 rfl a b tys) G QE

/-- **`main`'s body**: three calls by `gcd`'s contract, then `33` returned, the caller's state
given back. -/
theorem main_body (s₀ : St) :
    LTriple stL (runBM (fnBody {} gcdMod (Module.call {} gcdMod) 1 gcdMod.f1) (0, #[]))
      (fun _ s _ rs => Inv s₀ s ∧ MProp.emp rs)
      (fun v _ s _ rs => (v = .ret (.int 32 (.val 33#32)) ∧ St.Kept s₀ s) ∧ MProp.emp rs)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cutM s₀) (fun _ => 0) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨ht, he⟩ => ⟨rfl, ht, he⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutM] specs [gcd_keep s₀, ltripleL_popFrame_keptU s₀ (Inv s₀)
      (fun _ h => ⟨h.inc, h.top⟩)] using Inv.top
    vcs_eq 0
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **`main`'s contract over owned memory**: from a caller state `s₀` where neither `main` nor `gcd`
is active, the call returns `33` and gives the caller its state back; any owned memory passes it. -/
theorem main_kept (s₀ : St) :
    LTriple stL (Module.call {} gcdMod ⟨.fn 1, [], [], {}⟩ : M Ret)
      (fun _ s _ rs => (s = s₀ ∧ 1 ∉ s.active ∧ 0 ∉ s.active) ∧ MProp.emp rs)
      (fun v _ s _ rs => (v = .ret (.int 32 (.val 33#32)) ∧ St.Kept s₀ s) ∧ MProp.emp rs)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_of_body (cfg := {}) (f := 1) rfl rfl
    (A := fun s => s = s₀ ∧ 1 ∉ s.active ∧ 0 ∉ s.active)
    (fun _ hs => ⟨NorecOK.of_not_mem hs.2.1, .nil _ _, trivial⟩)
    fun s₁ ⟨hs₁, _, h0⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ rfl]
      exact (main_body s₁).pre fun _ _ _ _ ⟨hs, he⟩ =>
        ⟨hs ▸ ⟨enterSt_topFrameEmpty .., InCall.enter .., by simpa [enterSt] using h0⟩, he⟩

/-- **`main` returns 33** (total correctness at `-O1`; whole state, from the contract): from any
state where neither `main` nor `gcd` is active and whose memory is well formed, by `gcd`'s contract
at its three calls. -/
theorem main_spec (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 1 ∉ s.active ∧ 0 ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} gcdMod ⟨.fn 1, [], [], {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val 33#32)) ∧ St.Kept s₀ s; ET⦄ := by
  llvm_from_native (main_kept s₀)

/-- **`main` is safe** (`SafeCall`, with the module's alias table `gcdMod.aa`, which has no
statement): by `main_spec` and `safeCallAt_of_wp_total`, from a state with nothing active and a
well-formed memory. -/
theorem main_safe (s₀ : St) (hs : s₀.active = []) (hw : s₀.mem.Wf) :
    SafeCall gcdMod gcdMod.aa ⟨.fn 1, [], [], {}⟩ s₀ := by
  refine .of_strip (by rfl) ?_
  apply safeCallAt_of_wp_total
  intro o
  have := (main_spec (w := w) s₀).le_wp o s₀ [] ⟨rfl, by simp [hs], by simp [hs], hw⟩
  exact Memory.wp_mono (fun _ _ _ _ _ => trivial) (fun _ _ _ h => h.elim) this

end

/-! ## The contracts apply

Each native contract's precondition, nothing framed, holds at a concrete state with a well-formed
memory (`Applies`): the empty state for the calls, the state entering a call from it for the bodies;
`main_safe` at the empty state. -/

section Applies
variable {w : Who}
open BenchProofs.OwnTests.Concrete (Applies)
open BenchProofs.B1 (stEmpty)

theorem gcd_kept_applies (a b : BitVec 32) :
    Applies (gcd_kept (w := w) gcdMod 0 rfl a b [] stEmpty) stEmpty := by
  concrete_applies

theorem gcd_body_applies (a b : BitVec 32) :
    Applies (gcd_body (w := w) stEmpty gcdMod 0 a b (Module.call {} gcdMod))
      (enterSt {} 0 {} stEmpty) := by
  concrete_applies

theorem main_kept_applies : Applies (main_kept (w := w) stEmpty) stEmpty := by
  concrete_applies

theorem main_body_applies :
    Applies (main_body (w := w) stEmpty) (enterSt {} 1 {} stEmpty) := fun _ _ =>
  ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨⟨enterSt_topFrameEmpty .., InCall.enter .., by simp [enterSt, stEmpty]⟩,
      h⟩) (own_emp _)⟩

/-- `main` is safe from the empty state. -/
theorem main_safe_empty : SafeCall gcdMod gcdMod.aa ⟨.fn 1, [], [], {}⟩ stEmpty :=
  main_safe (w := w) stEmpty rfl Mem.Wf.empty

end Applies

end CaseStudies.Ported.Pilot.Gcd
