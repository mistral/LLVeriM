import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Spec.Call

/-!
# A call inside a body, for `llvm_lvcgen`

A body that calls a defined function costs one specification at the call: the callee's contract,
a local triple of `call t` (or `Module.call cfg m t`), passed to `llvm_lvcgen … specs [..]`.
Everything else the call instruction runs goes through this module's rules:

* **the flattening** (`run_stepI_call`, `IR/Own/CallFlat.lean`, applied by `llvm_bm_flat`): the
  instruction's run as a program of `M`, the block's rest inside its branches;
* **the begin** (`beginCall`) of a direct call to a defined function: the callee's lookups
  decided on the literal module (`Spec.beginCall_defined`), the arguments' check pass, an
  integer's `noundef` (`Spec.checkAttrsAll_int`, `Spec.checkAbi_int`) and a pointer's
  `PtrArgsOK` (`Spec.checkArg_ptrArgs`), no `byval` charge (`Spec.chargeCopies_call`); a step
  that reads the state and keeps it, so the caller's facts on the state pass it;
* **a `tail` call's hide and reveal** of a frame that owns no block (`triple_hideFrame_empty`):
  `Mem.setFrameHidden` and the marks of the hide LLVM exploits change nothing there (`TopFrameEmpty`);
* **the callee's return attributes** (`Spec.callTarget_retAttrs`, `Spec.code_retAttrs_fn`);
* **the resumption after a return** (`triple_resumeI_ret`): no charge to give back
  (`Spec.releaseCopies_call`), the reveal, and the result's checks (`triple_callResult`): each
  argument that ends nothing after the call (`triple_checkReturnedArgs_quiet`: not `returned`, no
  `byval` copy, not `dead_on_return`, whether its record is `plain` or not, as a `noundef nonnull`
  one), then the result against its sources (`Spec.checkAttrsAll_int_val` for a defined integer,
  `plain` sources or a `range` that holds of it; `Spec.checkAttrsAll_int` for any other integer on
  `plain` sources; `Spec.checkAttrsAll_unit` for a `void` callee's unit result).

**The order of the table.** The walk takes the first lift whose program matches and leaves its side
conditions as VCs, without trying the next one. So the lifts keyed on a defined value come first
(`Spec.checkAttrsAll_int_val` before `Spec.checkAttrsAll_int`), and the argument's lift covers every
record that ends nothing: the side condition is false only on a record that does end something
(a `byval` copy to end, `dead_on_return` memory to poison, a `returned` result to compare), which
no lift over owned memory takes.

The callee's contract states what it keeps of the caller's state as a relation (`St.KeptR s₀ s`
in a call-level contract, `IR/Own/Ret.lean`); at the call site the caller names its own state
predicate `Φ` before the call and `Ψ` after it, `Ψ` following from `Φ` through that relation
(`ltripleL_call_keepTo`; `ltripleL_call_keep` when `Ψ` is `Φ`): the contract becomes a
specification of the call that passes the caller's facts and any owned frame.

**A returned integer under a `range`** (`triple_checkAttrsFull_int`): `Spec.checkAttrs_int` leaves
attributes that are not `plain` to `checkAttrsFull`; under a record that is `plain` but for a
`range`, the value passes unchanged when a defined value is in the range and a poison one meets no
`noundef`. It is keyed on any integer, defined or not (an `nsw` result is a `poisonIf` the walk
does not evaluate), so the walk never unfolds `checkAttrs`; the range is the VC.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

/-! ## The call's steps, for the walk -/

attribute [lspec_pres] Spec.beginCall_defined Spec.chargeCopies_call Spec.releaseCopies_call
  Spec.checkArg_ptrArgs Spec.checkAttrsAll_int_val Spec.checkAttrsAll_int Spec.checkAttrsAll_unit
  Spec.checkAbi_int Spec.callTarget_retAttrs Spec.code_retAttrs_fn Spec.checkReturnedArgs_nil
  Spec.checkReturnedArgs_cons_nil

/-- **An argument that ends nothing after its call returned** (`checkReturnedArgs`, `argAtExit`
without unwinding): not `returned`, no `byval` copy, not `dead_on_return`. Every `plain` record
that is not `returned` is (`ParamAttrs.abi_of_plain` gives the rest), and so is a `noundef
nonnull` one. Decided on a literal call by `rfl`. -/
def Arg.quiet (a : Arg) : Bool :=
  !a.attrs.returned && a.attrs.byval.isNone && !a.attrs.deadOnReturn

section
variable {w : Who}

/-- **A `tail` call's hide or reveal of a frame that owns no block** (and of no `byval` copy):
nothing changes (`St.hideMem_of_empty`). -/
@[lspec_pres] theorem triple_hideFrame_empty (fn : Func) (ρ : Env) (hd : Bool)
    (hb : fn.paramAttrs.all (·.byval.isNone) = true) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (hideFrame fn ρ hd : M Unit) ((fun _ s _ => TopFrameEmpty s.mem) ⊓ Q ()) Q E :=
  ⟨fun o s hist hp => by
    rw [meet_apply_3] at hp
    apply (Spec.hideFrameM fn ρ hd Q E).le_wp
    rw [meet_apply_3]
    refine ⟨hb, ?_⟩
    rw [St.hideMem_of_empty hp.1]; exact hp.2⟩

/-- **The resumption after a callee returned `v`** (`resumeI … (.ret v)`): the copies' charge given
back, a `tail` call's reveal, the result's checks; the value goes on to the block's rest. -/
@[lspec_pres] theorem triple_resumeI_ret (fn : Func) (ρ : Env) (c : Call) (cra : ParamAttrs)
    (vs : List Val) (late : CalleeLate) (tl : Bool) (n : Nat) (v : Val)
    (Q : Val ⊕ Ret → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (resumeI fn ρ c cra vs late tl n (.ret v))
      (wp (releaseCopies n >>= fun _ =>
        (if tl = true then hideFrame fn ρ false else (pure () : M Unit)) >>= fun _ =>
        callResult c cra vs v late >>= fun w => (pure (.inl w) : M (Val ⊕ Ret))) Q E) Q E := by
  apply triple_of_eq
  cases tl <;> simp [resumeI]

/-- **An argument after its call returned that ends nothing** (`Arg.quiet`: not `returned`, no
`byval` copy, not `dead_on_return`; its record `plain` or not): nothing to check and nothing to end;
the next argument. The condition is decided on the literal call. -/
@[lspec_pres] theorem triple_checkReturnedArgs_quiet (ret : Ty) (v : Val) (t : Ty) (o : Opd)
    (a : ParamAttrs) (as : List Arg) (x : Val) (xs : List Val) (h : Arg.quiet ⟨t, o, a⟩ = true)
    (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkReturnedArgs ret v (⟨t, o, a⟩ :: as) (x :: xs))
      (wp (checkReturnedArgs ret v as xs) Q E) Q E := by
  apply triple_of_eq
  simp only [Arg.quiet, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨-, hb⟩, hd⟩ := h
  conv => lhs; unfold checkReturnedArgs
  simp [argAtExit, ParamAttrs.siteExtent, ParamAttrs.deadExtent, hb, hd]

/-- **A call's result back in the caller**, the call site not `noreturn`: the arguments' ends, one
check against the callee's and the call site's return attributes and the call's metadata, then
the call site's `returned` (`returnedArgsBad`), the callee's (`CalleeLate.retdBad`) and its other
claims (`late`, `CalleeLate.why?`), which the walk's literal set decides on the literal call and
callee. -/
@[lspec_pres] theorem triple_callResult (callee : Callee) (fty : FnTy) (args : List Arg)
    (attrs : FnAttrs) (ra : ParamAttrs) (tk : TailKind) (md : ValMd) (cc : Option CallConv)
    (cra : ParamAttrs) (vs : List Val) (v : Val) (late : CalleeLate) (h : attrs.noreturn = false)
    (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (callResult ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ cra vs v late)
      (wp (do
        checkReturnedArgs fty.ret v args vs
        let w ← checkAttrsAll "call result" [cra, ra] md v
        if returnedArgsBad fty.ret v args vs then
          ub "returned: the call's result is not its argument (LLVM replaces the result by it)"
        if late.retdBad v then
          ub "returned: the result is not the argument (LLVM replaces the call's result by it)"
        match late.why? v with
        | some why => unsupported why
        | none => return w : M Val) Q E) Q E := by
  apply triple_of_eq
  simp only [callResult, h, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **Boundary attributes, `plain` but for a `range`, on an integer**, defined or poison: the
value passes unchanged when a defined value is in the range and a poison one meets no `noundef`
(`LangRef c46feed:1945-1946`: a value outside the range would be poison). -/
theorem checkAttrs_int_rangeAny (what : String) {a : ParamAttrs}
    (ha : ({ a with range := none } : ParamAttrs).plain = true) {w : Nat} (x : PVal w)
    (hu : a.noundef = true → x ≠ .poison)
    (hr : ∀ b, x = .val b → a.range.all (fun r => inRange b r.1 r.2) = true) :
    checkAttrs what a (.int w x) = pure (.int w x) := by
  cases x with
  | val b => exact checkAttrs_int_range what ha b (hr b rfl)
  | poison =>
    have hn : a.noundef = false := by
      cases h : a.noundef
      · rfl
      · exact absurd rfl (hu h)
    obtain ⟨nu, nn, wr, na, ro, wo, rn, nf, nfo, ret, dou, dor, al, de, dn, cp, cra, r, re, sr, by_,
      ini, dbn, ab, nfc⟩ := a
    simp only at hn
    subst hn
    simp only [ParamAttrs.plain, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
      beq_iff_eq, List.isEmpty_iff, Bool.or_eq_false_iff, and_assoc] at ha
    rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
    simp only [checkAttrs, ParamAttrs.unchecked, Val.noFPClass_none]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_self, ne_eq]
    rw [show (Max.max 0 0 : Nat) = 0 from rfl]
    simp only [not_true_eq_false, ↓reduceIte]
    cases r <;> simp [ValMd.applyPoison, ValMd.applyLeaf]

/-- **A boundary check that is not `plain` only by a `range`**, on any integer (what
`Spec.checkAttrs_int` leaves to `checkAttrsFull`): the value, the state unchanged; the guard is
the VC that a defined value is in the range (and that a poison one meets no `noundef`). -/
@[lspec_pres] theorem triple_checkAttrsFull_int (what : String) (a : ParamAttrs) {w : Nat}
    (x : PVal w) (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkAttrsFull what a (.int w x))
      ((fun _ _ _ => ({ a with range := none } : ParamAttrs).plain = true ∧
        (a.noundef = true → x ≠ .poison) ∧
        ∀ b, x = .val b → a.range.all (fun r => inRange b r.1 r.2) = true) ⊓ Q (.int w x)) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    obtain ⟨⟨ha, hu, hr⟩, hq⟩ := hp
    rw [checkAttrsFull, checkAttrs_int_rangeAny what ha x hu hr, M.wp_pure]
    exact hq⟩

end

/-! ## The callee's contract at the call site -/

section
variable {w : Who}

/-- **A call-level contract used at a call site, the caller's fact before the call and another
after it**: from a contract relative to the state `s₀` it starts in (`s = s₀ ∧ A s` before, `R s₀ s`
after, no outcome), a caller whose fact `Φ` before the call gives `A`, and whose fact `Ψ` after it
follows from `Φ` through `R`, gets a specification of the call from `Φ` to `Ψ` that passes any owned
frame `G`, with any error assertion. A fact the relation does not keep (`St.KeptR` says nothing of
the address table) is asked before the call and left out of `Ψ`. -/
theorem ltripleL_call_keepTo {α : Type} {x : M α} {Φ Ψ A : St → Prop} {R : St → St → Prop}
    {B : α → Prop} {F : MProp BlockId (BlockId × Nat) (Option Byte) Live}
    {F' : α → MProp BlockId (BlockId × Nat) (Option Byte) Live} {D : DivPost Event}
    (hA : ∀ s, Φ s → A s) (hΦ : ∀ s s', Φ s → R s s' → Ψ s')
    (h : ∀ s₀, LTriple stL x (fun _ s _ r => (s = s₀ ∧ A s) ∧ F r)
      (fun v _ s _ r => (B v ∧ R s₀ s) ∧ F' v r) (fun _ _ _ _ => False) D)
    (G : MProp BlockId (BlockId × Nat) (Option Byte) Live)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) :
    LTriple stL x (fun _ s _ r => Φ s ∧ (F ∗ G) r) (fun v _ s _ r => B v ∧ Ψ s ∧ (F' v ∗ G) r)
      QE D := by
  refine (LTriple.exists (A := St) (P := fun s₀ _ s _ r =>
    Φ s₀ ∧ s = s₀ ∧ (F ∗ G) r) fun s₀ => ?_).pre
    fun _ s _ _ ⟨hΦs, hr⟩ => ⟨s, hΦs, rfl, hr⟩
  refine LTriple.pure_pre (φ := Φ s₀) fun hΦ₀ => ?_
  refine (LTriple.frame G (h s₀)).conseq ?_ ?_ ?_
  · rintro _ s _ r ⟨rfl, hr⟩
    rw [MProp.sep_comm] at hr
    obtain ⟨a, b, hj, hG, hF⟩ := hr
    exact ⟨a, b, hj, hG, ⟨rfl, hA _ hΦ₀⟩, hF⟩
  · rintro v _ s _ r ⟨a, b, hj, hG, ⟨hB, hR⟩, hF⟩
    refine ⟨hB, hΦ _ _ hΦ₀ hR, ?_⟩
    rw [MProp.sep_comm]
    exact ⟨a, b, hj, hG, hF⟩
  · rintro _ _ _ r ⟨_, _, _, _, hf⟩
    exact hf.elim

/-- **A call-level contract used at a call site, the caller's state predicate kept**
(`ltripleL_call_keepTo` with `Ψ := Φ`): a caller whose state predicate `Φ` gives `A` and is kept by
`R` gets a specification of the call that passes `Φ` and any owned frame `G`. -/
theorem ltripleL_call_keep {α : Type} {x : M α} {Φ A : St → Prop} {R : St → St → Prop}
    {B : α → Prop} {F : MProp BlockId (BlockId × Nat) (Option Byte) Live}
    {F' : α → MProp BlockId (BlockId × Nat) (Option Byte) Live} {D : DivPost Event}
    (hA : ∀ s, Φ s → A s) (hΦ : ∀ s s', Φ s → R s s' → Φ s')
    (h : ∀ s₀, LTriple stL x (fun _ s _ r => (s = s₀ ∧ A s) ∧ F r)
      (fun v _ s _ r => (B v ∧ R s₀ s) ∧ F' v r) (fun _ _ _ _ => False) D)
    (G : MProp BlockId (BlockId × Nat) (Option Byte) Live)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) :
    LTriple stL x (fun _ s _ r => Φ s ∧ (F ∗ G) r) (fun v _ s _ r => B v ∧ Φ s ∧ (F' v ∗ G) r)
      QE D :=
  ltripleL_call_keepTo hA hΦ h G QE

end

end LLVM2Lean.IR.Own
