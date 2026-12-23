import LLVM2Lean.IR.Own.Bytes
import LLVM2Lean.IR.Own.Policy

/-!
# A load's effect check at the access policy's verdict

Under an activation that restricts accesses (a `memory(argmem: read)` function), the effect check of
a plain `load` is the access policy's `read` request (`checkRead_eq_policy`,
`IR/Spec/MemModel/Policy.lean`). Where the policy answers the read with the policy state as it
was, no byte masked and nothing to poison (`PolRead`), the check returns `([], none)` and keeps the
whole state, so any fact on it crosses (`ltripleL_checkInstEffect_load_policed`), on the fast path
as off it. A read that every live activation lets pass or exempts (`StG.passesPtr`) is such a read
(`polRead_of_passesPtr`): the facts the rooted entry gives (`ArgPassR`) give it.

The specification is the uniform check's (`ltripleL_checkInstEffect_policed`,
`IR/Own/Policy.lean`) at a `load`, with the fact `Φ` and the verdict `PolRead` kept: a `PolRead`
read is a `PolPass` one that keeps the policy state (`polPass_of_polRead`). The load itself is
specified apart (`ltripleL_loadInt8_ownBytes`).

`ltripleL_keep` is the rule behind it: a step that, wherever a fact `Φ` on the state holds, returns
`a` and leaves the state as it is, has the local triple with any owned frame that keeps `Φ`.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable [Who]

/-- **The policy lets a read of `n` bytes through `q` pass unchanged**: at the policy state and the
fixed fields of `q`'s block, the answer is the same policy state, no byte masked, nothing to
poison. -/
def PolRead (s : St) (q : Ptr) (n : Nat) : Prop :=
  pol (polA.get s) (s.mem.fixedOf q.blk) (.read (.val q) n) = .ok (polA.get s, ([], none))

end

section
variable {w : Who}

/-- **A step that returns `a` and keeps the state wherever `Φ` holds** keeps any owned frame and
`Φ`, and never fails. -/
theorem ltripleL_keep {α : Type} {x : M α} {a : α} (Φ : St → Prop)
    (h : ∀ o s, Φ s → x.run o s = .ret [] (.ok a, s)) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL x (fun _ s _ r => Φ s ∧ F r) (fun v _ s _ r => v = a ∧ Φ s ∧ F r)
      QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hΦ, hF⟩ => ?_⟩
  rw [wp_eq, h o s hΦ]
  exact ⟨hwf, b, c, hj, r₁, r₂, hr, hR, by simp, hΦ, hF⟩

/-- The check of a read at the policy's verdict, run: `([], none)`, the state as it was. -/
theorem checkRead_run_of_polRead {s : St} {q : Ptr} {n : Nat} (h : PolRead s q n) (o : Orc) :
    (checkRead (.val q) n : M (List Nat × Option InitPz)).run o s =
      .ret [] (.ok ([], none), s) := by
  rw [checkRead_eq_policy, run_policyStepObs]
  dsimp only [LReq.blk, ptrBlk]
  rw [h]
  show T.ret [] (Except.ok ([], none), polA.set (polA.get s) s) = _
  rw [polA.set_get]

/-- **A read every live activation lets pass or exempts** (`StG.passesPtr`, what `ArgPassR` and
`StG.CallerPasses` give) passes the policy unchanged. -/
theorem polRead_of_passesPtr {s : St} {q : Ptr} (n : Nat) (h : s.passesPtr q false = true) :
    PolRead s q n := by
  have hc := checkEffect_passesPtr_run n false Orc.zero s h
  have hr := checkRead_run_ok hc
  rw [unmarkedInits_of_run_nil hc, checkRead_eq_policy, run_policyStepObs] at hr
  unfold PolRead
  revert hr
  dsimp only [LReq.blk, ptrBlk]
  cases hp : pol (polA.get s) (s.mem.fixedOf q.blk) (.read (.val q) n) with
  | error e => intro hr; cases hr
  | ok pd =>
    obtain ⟨p', d⟩ := pd
    intro hr
    simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq, true_and] at hr
    obtain ⟨hd, hs⟩ := hr
    subst hd
    have := congrArg polA.get hs
    rw [polA.get_set] at this
    rw [this]

/-- **A read the policy lets pass unchanged** (`PolRead`) is a `PolPass` read that keeps the policy
state: the `read` request's answer is the `access` request's with the unmarked bytes. -/
theorem polPass_of_polRead {Φ : St → Prop} {s : St} {q : Ptr} {n : Nat} (hΦ : Φ s)
    (h : PolRead s q n) : PolPass Φ s q n false := by
  unfold PolRead at h
  obtain ⟨ha, hu⟩ := accessAt_of_readNone h
  exact ⟨polA.get s, [], ha, fun _ => ⟨rfl, hu⟩, by rw [polA.set_get]; exact hΦ⟩

/-- **The effect check of a plain `load` through a local, at the policy's verdict** (`llvm_lvcgen`'s
form): where the local holds a pointer whose read the policy lets pass unchanged (`PolRead`), the
check returns `([], none)`; the owned frame `F` and any fact `Φ` on the state are kept; no error.
Under any activations: on the fast path the check is skipped. The uniform check
(`ltripleL_checkLoad_policed`) with `Φ` and the verdict as the fact kept. -/
theorem ltripleL_checkInstEffect_load_policed (ρ : Env) (t : Ty) (lvl al : Nat) (md : ValMd) (sp : AccSpace) (Φ : St → Prop) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (checkInstEffect ρ (.load t (.loc lvl) al false md none sp) :
        M (List Nat × Option InitPz))
      (fun _ s _ r =>
        (Φ s ∧ ∃ q, ρ[lvl]? = some (.ptr (.val q)) ∧ PolRead s q t.storeSize) ∧ F r)
      (fun d _ s _ r => d = ([], none) ∧
        (Φ s ∧ ∃ q, ρ[lvl]? = some (.ptr (.val q)) ∧ PolRead s q t.storeSize) ∧ F r)
      QE D :=
  (ltripleL_checkLoad_policed ρ t lvl al md sp
    (fun s => Φ s ∧ ∃ q, ρ[lvl]? = some (.ptr (.val q)) ∧ PolRead s q t.storeSize) F QE D).pre
    fun _ _ _ _ ⟨hP, hF⟩ =>
      ⟨⟨hP, let ⟨q, hρ, hq⟩ := hP.2; ⟨q, hρ, polPass_of_polRead hP hq⟩⟩, hF⟩

end

end LLVM2Lean.IR.Own
