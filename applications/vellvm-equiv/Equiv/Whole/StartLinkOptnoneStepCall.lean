import Equiv.Whole.StartLinkOptnoneStepInst

/-!
# c4 FnStepArm: the call path (`optC_beginCall`)

`optC_beginCall` proves that `beginCall cfg m fn ρ c` commutes with `withOpt b` (`OptC b`) for
every F4 call site (`callL4 ha c`) whose argument operands return top-level stamp-free values
(`hargs`). It closes `StartLinkOptnoneFnStep.BeginCallC` as
`fun b _ cfg m fn ρ c ha hc hargs => optC_beginCall cfg m fn ρ c ha hc hargs`.

Route: the argument pass (`evalCallArgs`) is `OptC` leaf by leaf, and it returns `TopNS` values
(`rets_evalCallArgs_topNS`, through `PreNS` of `checkArg`/`makeCopies`). A direct callee
(`.defined`/`.external`) resolves purely. The memcpy/memmove/memset intrinsics resolve their
pointer arguments with `optC_resolveP_of` at those `TopNS` values. No premise beyond `hc`/`hargs`.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkOptnone
set_option autoImplicit false

open Equiv.Whole.StateMapComm

variable {b : Bool}

theorem optC_abiCheck [Who] (what : String) (as : List ParamAttrs) (need : Nat) (p : Ptr) :
    OptC b (abiCheck what as need p : M ArgPre) := by
  unfold abiCheck byvalForbidden storeBackRead checkRead
  owalk

theorem optC_checkAbi [Who] (what : String) (as : List ParamAttrs) (v : Val) :
    OptC b (checkAbi what as v : M ArgPre) := by
  unfold checkAbi
  owalk
  all_goals exact optC_abiCheck _ _ _ _

theorem optC_checkArg [Who] (what : String) (as : List ParamAttrs) {v : Val} (hv : TopNS v) :
    OptC b (checkArg what as v : M ArgPre) := by
  unfold checkArg
  exact optC_bind (optC_checkAttrsAll what as {} hv true) fun _ => optC_checkAbi _ _ _

theorem optC_checkCallArgs [Who] (ρ : Env) (ps : List ParamAttrs) :
    ∀ (i : Nat) (args : List Arg), (∀ a ∈ args, Rets TopNS (a.val.eval ρ : M Val)) →
      OptC b (checkCallArgs ρ ps i args : M (List ArgPre))
  | _, [], _ => by unfold checkCallArgs; exact optC_pure _
  | i, ⟨t, o, a⟩ :: as, h => by
    unfold checkCallArgs
    refine optC_bind_of (optC_opdEval ρ o) (h _ List.mem_cons_self) fun v hv => ?_
    refine optC_bind (optC_checkArg _ _ hv) fun x => ?_
    exact optC_bind (optC_checkCallArgs ρ ps (i + 1) as fun y hy =>
      h y (List.mem_cons_of_mem _ hy)) fun _ => optC_pure _

theorem optC_checkStoreBacks [Who] : ∀ (pre : List ArgPre), OptC b (checkStoreBacks pre : M Unit)
  | [] => by unfold checkStoreBacks; owalk
  | x :: xs => by
    cases x <;> unfold checkStoreBacks <;> owalk <;> exact optC_checkStoreBacks xs

theorem optC_raiseRefused [Who] (pend : Option String) :
    ∀ (pre : List ArgPre), OptC b (raiseRefused pend pre : M Unit)
  | [] => by unfold raiseRefused; owalk
  | x :: xs => by
    cases x <;> unfold raiseRefused <;> owalk <;> exact optC_raiseRefused pend xs

private theorem optC_poisonInits' [Who] (pz : Option InitPz) :
    OptC b (poisonInits pz : M Unit) := by
  unfold poisonInits; owalk

theorem optC_makeCopies [Who] (pre : List ArgPre) :
    ∀ (xs : List ArgPre), OptC b (makeCopies pre xs : M (List Val))
  | [] => by unfold makeCopies; owalk
  | x :: xs => by
    cases x <;> unfold makeCopies <;> owalk <;>
      first | exact optC_makeCopies pre xs | exact optC_poisonInits' _

theorem optC_evalCallArgs [Who] (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs)
    (i : Nat) (args : List Arg) (pend : Option String)
    (h : ∀ a ∈ args, Rets TopNS (a.val.eval ρ : M Val)) :
    OptC b (evalCallArgs cfg n ρ ps i args pend : M (List Val)) := by
  unfold evalCallArgs
  refine optC_bind (optC_checkCallArgs ρ ps i args h) fun pre => ?_
  refine optC_bind (optC_checkStoreBacks pre) fun _ => ?_
  refine optC_bind (optC_raiseRefused pend pre) fun _ => ?_
  refine optC_bind (by unfold chargeCopies; owalk) fun _ => ?_
  exact optC_makeCopies pre pre

/-! ## The values an argument pass returns -/

/-- `asPtr` of a value without a top-level stamp returns a stamp-free pointer. -/
theorem rets_asPtr_topNS' {v : Val} (hv : TopNS v) :
    Rets (fun q : PPtr => Val.noStamp (.ptr q) = true) (v.asPtr : M PPtr) := by
  cases v with
  | ptr q =>
    refine Rets.pure ?_
    cases q with
    | noprov _ _ _ st => simp only [TopNS] at hv; simp [Val.noStamp, hv]
    | _ => simp [Val.noStamp]
  | _ => exact Rets.throw _

/-- An argument of the check pass whose value, if it is passed as is, has no top-level stamp. -/
def PreNS (x : ArgPre) : Prop := ∀ w, x = .val w → TopNS w

/-- The `Rets` walk of a computation whose returned values are an input's or plainly stamp-free. -/
macro "rwalk" : tactic => `(tactic| repeat (first
  | exact Rets.throw _
  | exact Rets.pure (by first | assumption | trivial | simp_all [TopNS])
  | (refine Rets.bind fun _ => ?_)
  | split
  | (unfold ub)
  | (unfold unsupported)
  | (unfold throwIllFormed)
  | (dsimp only)
  | (intro _)))

theorem rets_checkDeref_topNS [Who] (what : String) (deref orNull : Nat) {v : Val} (hv : TopNS v)
    (as : List ParamAttrs) (pend : Bool) :
    Rets TopNS (checkDeref what deref orNull v as pend : M Val) := by
  unfold checkDeref
  rwalk

theorem rets_checkAttrsAll_topNS [Who] (what : String) (as : List ParamAttrs) (md : ValMd)
    {v : Val} (hv : TopNS v) (pend : Bool) :
    Rets TopNS (checkAttrsAll what as md v pend : M Val) := by
  unfold checkAttrsAll
  refine Rets.bind fun _ => ?_
  refine Rets.bind_of
    (rets_foldlM (P := TopNS) (fun c a hc => rets_applyPoison _ (topNS_prep _ _ hc)) as v hv)
    fun va hva => ?_
  refine Rets.bind_of (rets_applyPoison _ hva) fun vm hvm => ?_
  dsimp only
  repeat (first
    | exact rets_checkDeref_topNS _ _ _ hvm _ _
    | exact Rets.throw _
    | (refine Rets.bind fun _ => ?_)
    | split
    | (unfold ub)
    | (dsimp only)
    | (intro _))

theorem preNS_argPre (what : String) (as : List ParamAttrs) {v : Val} (hv : TopNS v) :
    PreNS (argPre what as v) := by
  intro w hw
  unfold argPre at hw
  split at hw
  · split at hw
    · cases hw
    · cases hw; assumption
  · cases hw; exact hv

theorem rets_abiCheck_preNS [Who] (what : String) (as : List ParamAttrs) (need : Nat) (p : Ptr) :
    Rets PreNS (abiCheck what as need p : M ArgPre) := by
  intro o s l a s' h w hw
  subst hw
  exact (by
    have : Rets (fun x : ArgPre => ∀ w, x = .val w → w = .ptr (.val p))
        (abiCheck what as need p : M ArgPre) := by
      unfold abiCheck
      repeat (first
        | exact Rets.throw _
        | exact Rets.pure (by intro w hw; cases hw; rfl)
        | exact Rets.pure (by intro w hw; cases hw)
        | (refine Rets.bind fun _ => ?_)
        | split
        | (dsimp only)
        | (intro _))
    rw [this o s l _ s' h w rfl]; trivial)

theorem rets_checkAbi_preNS [Who] (what : String) (as : List ParamAttrs) {v : Val} (hv : TopNS v) :
    Rets PreNS (checkAbi what as v : M ArgPre) := by
  unfold checkAbi
  split
  · split
    · split
      · exact rets_abiCheck_preNS _ _ _ _
      · exact Rets.pure (by intro w hw; cases hw; exact hv)
    · exact Rets.pure (preNS_argPre _ _ hv)
  · exact Rets.pure (preNS_argPre _ _ hv)

theorem rets_checkArg_preNS [Who] (what : String) (as : List ParamAttrs) {v : Val} (hv : TopNS v) :
    Rets PreNS (checkArg what as v : M ArgPre) := by
  unfold checkArg
  exact Rets.bind_of (rets_checkAttrsAll_topNS what as {} hv true) fun w hw =>
    rets_checkAbi_preNS _ _ hw

theorem rets_checkCallArgs_preNS [Who] (ρ : Env) (ps : List ParamAttrs) :
    ∀ (i : Nat) (args : List Arg), (∀ a ∈ args, Rets TopNS (a.val.eval ρ : M Val)) →
      Rets (fun pre => ∀ x ∈ pre, PreNS x) (checkCallArgs ρ ps i args : M (List ArgPre))
  | _, [], _ => by unfold checkCallArgs; exact Rets.pure (by simp)
  | i, ⟨t, o, a⟩ :: as, h => by
    unfold checkCallArgs
    refine Rets.bind_of (h _ List.mem_cons_self) fun v hv => ?_
    refine Rets.bind_of (rets_checkArg_preNS _ _ hv) fun x hx => ?_
    refine Rets.bind_of (rets_checkCallArgs_preNS ρ ps (i + 1) as fun y hy =>
      h y (List.mem_cons_of_mem _ hy)) fun xs hxs => ?_
    exact Rets.pure (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hxs y hy)

theorem cons_ptr_topNS {q : Ptr} {vs : List Val} (h : ∀ v ∈ vs, TopNS v) :
    ∀ v ∈ (Val.ptr (.val q) :: vs), TopNS v := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · trivial
  · exact h w hw

theorem rets_makeCopies_topNS [Who] (pre : List ArgPre) :
    ∀ (xs : List ArgPre), (∀ x ∈ xs, PreNS x) →
      Rets (fun vs => ∀ v ∈ vs, TopNS v) (makeCopies pre xs : M (List Val))
  | [], _ => by unfold makeCopies; exact Rets.pure (by simp)
  | x :: xs, h => by
    have ih := rets_makeCopies_topNS pre xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases x with
    | val v =>
      unfold makeCopies
      refine Rets.bind_of ih fun vs hvs => Rets.pure ?_
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact h _ List.mem_cons_self _ rfl
      · exact hvs w hw
    | refused why => unfold makeCopies; exact Rets.throw _
    | _ =>
      unfold makeCopies
      repeat (first
        | exact Rets.throw _
        | exact Rets.bind_of ih fun vs hvs => Rets.pure (cons_ptr_topNS hvs)
        | (refine Rets.bind fun _ => ?_)
        | split
        | (dsimp only)
        | (intro _))

theorem rets_evalCallArgs_topNS [Who] (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs)
    (i : Nat) (args : List Arg) (pend : Option String)
    (h : ∀ a ∈ args, Rets TopNS (a.val.eval ρ : M Val)) :
    Rets (fun vs => ∀ v ∈ vs, TopNS v) (evalCallArgs cfg n ρ ps i args pend : M (List Val)) := by
  unfold evalCallArgs
  refine Rets.bind_of (rets_checkCallArgs_preNS ρ ps i args h) fun pre hpre => ?_
  refine Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ => ?_
  exact rets_makeCopies_topNS pre pre hpre

/-! ## The callee arm -/

theorem optC_resolve_direct [Who] (m : Module) (ρ : Env) (c : Call) (callee : Callee)
    (h : ∀ q, callee ≠ .indirect q) :
    OptC b (callee.resolve m ρ c : M (Code ⊕ String)) := by
  cases callee with
  | indirect q => exact absurd rfl (h q)
  | _ => unfold Callee.resolve; owalk

theorem optC_codeParamAttrs [Who] (m : Module) (c : Code) :
    OptC b (c.paramAttrs m : M (List ParamAttrs)) := by
  cases c <;> unfold Code.paramAttrs <;> owalk

theorem optC_codeRetAttrs' [Who] (m : Module) (c : Code) :
    OptC b (c.retAttrs m : M ParamAttrs) := by
  unfold Code.retAttrs; owalk

theorem optC_vaNoteCall [Who] (fty : FnTy) (code : Code) (args : List Arg) :
    OptC b (vaNoteCall fty code args : M Unit) := by
  unfold vaNoteCall; owalk

theorem optC_beginCall_direct [Who] (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call)
    (hd : ∀ i, c.callee ≠ .intrinsic i) (hq : ∀ q, c.callee ≠ .indirect q)
    (hargs : ∀ a ∈ c.args, Rets TopNS (a.val.eval ρ : M Val)) :
    OptC b (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  cases callee with
  | intrinsic i => exact absurd rfl (hd i)
  | indirect q => exact absurd rfl (hq q)
  | _ =>
    unfold beginCall
    dsimp only
    refine optC_bind (optC_resolve_direct _ _ _ _ (by simp)) fun r => ?_
    rcases r with code | why
    · dsimp only
      refine optC_bind (optC_codeTy m code) fun fty' => ?_
      refine optC_bind (optC_codeParamAttrs m code) fun ps => ?_
      refine optC_bind (optC_codeRetAttrs' m code) fun r => ?_
      owalk
      all_goals first
        | exact optC_checkCallArgs ρ _ 0 args hargs
        | exact optC_evalCallArgs cfg _ ρ _ 0 args _ hargs
        | exact optC_checkStoreBacks _
        | exact optC_vaNoteCall _ _ _
    · dsimp only
      owalk
      all_goals first
        | exact optC_checkCallArgs ρ _ 0 args hargs
        | exact optC_checkStoreBacks _

/-! ## The intrinsic arm -/

theorem optC_memLen [Who] (w : Nat) (v : Val) : OptC b (memLen w v : M Nat) := by
  unfold memLen; owalk

theorem optC_immBool [Who] (v : Val) : OptC b (immBool v : M Bool) := by
  unfold immBool; owalk

theorem optC_copyOverlapUB [Who] (d s : PPtr) (n : Nat) : OptC b (copyOverlapUB d s n : M Unit) := by
  unfold copyOverlapUB; owalk

theorem optC_checkRead' [Who] (q : PPtr) (n : Nat) : OptC b (checkRead q n : M _) := by
  unfold checkRead; owalk

theorem optC_checkAtomicWrite [Who] (q : PPtr) (n : Nat) : OptC b (checkAtomicWrite q n : M _) := by
  unfold checkAtomicWrite checkWrite; owalk

theorem optC_volatileBulk [Who] (vb : Bool) (i : Intrinsic) (d : PPtr) (s : Option PPtr) (n : Nat) :
    OptC b (volatileBulk vb i d s n : M Unit) := by
  unfold volatileBulk; owalk
  all_goals first
    | exact optC_checkAtomicWrite _ _
    | exact optC_checkRead' _ _
    | exact optC_copyOverlapUB _ _ _

theorem optC_volatileAfter [Who] (vb : Bool) : OptC b (volatileAfter vb : M Unit) := by
  unfold volatileAfter; owalk

theorem optC_checkInlineRanges [Who] (i : Intrinsic) (d s : PPtr) (n : Nat) :
    OptC b (checkInlineRanges i d s n : M Unit) := by
  unfold checkInlineRanges; owalk

theorem optC_resolveP_of [Who] {v : Val} (hv : TopNS v) {β : Type} (n : Nat)
    (k : PPtr → M β) (hk : ∀ x, OptC b (k x)) :
    OptC b (do let q ← v.asPtr; let r ← q.resolveP n; k r) :=
  optC_bind_of (optC_asPtr _) (rets_asPtr_topNS' hv) fun q hq =>
    optC_bind (optC_resolveP q hq n false) hk

attribute [local semwalk] optC_memLen optC_immBool optC_volatileBulk optC_volatileAfter
  optC_checkInlineRanges optC_copyOverlapUB optC_checkRead' optC_poisonInits' in
theorem optC_exec_mem [Who] (i : Intrinsic) (hi : i = .memcpy ∨ i = .memmove ∨ i = .memset)
    (args : List Val) (hargs : ∀ v ∈ args, TopNS v) (fty : FnTy) (cfg : SemCfg) :
    OptC b (Intrinsic.exec i args fty cfg : M Val) := by
  rcases hi with rfl | rfl | rfl
  all_goals
    match args, hargs with
    | [d, s, n, vol], h => ?_
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _ :: _, _ =>
      simp only [Intrinsic.exec]; owalk
  all_goals
    have hd : TopNS d := h _ (by simp)
    have hs : TopNS s := h _ (by simp)
    simp only [Intrinsic.exec]
    refine optC_bind_of (optC_asPtr _) (rets_asPtr_topNS' hd) fun dq hdq => ?_
  all_goals try refine optC_bind_of (optC_asPtr _) (rets_asPtr_topNS' hs) fun sq hsq => ?_
  all_goals owalk
  all_goals first
    | exact optC_resolveP _ ‹Val.noStamp (.ptr dq) = true› _ _
    | exact optC_resolveP _ ‹Val.noStamp (.ptr sq) = true› _ _

theorem rets_exec_topNS [Who] (i : Intrinsic) (hi : i = .memcpy ∨ i = .memmove ∨ i = .memset)
    (args : List Val) (fty : FnTy) (cfg : SemCfg) :
    Rets TopNS (Intrinsic.exec i args fty cfg : M Val) := by
  rcases hi with rfl | rfl | rfl
  all_goals
    match args with
    | [d, s, n, vol] =>
      simp only [Intrinsic.exec]
      repeat (first
        | exact Rets.throw _
        | exact Rets.pure trivial
        | (refine Rets.bind fun _ => ?_)
        | split
        | (unfold ub)
        | (unfold unsupported)
        | (unfold throwIllFormed)
        | (intro _))
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [Intrinsic.exec]; exact Rets.throw _

theorem optC_vaTailTag [Who] (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    OptC b (vaTailTag fn ρ tl i args : M Unit) := by
  unfold vaTailTag; owalk

theorem optC_beginCall_intr [Who] (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call)
    (i : Intrinsic) (hci : c.callee = .intrinsic i)
    (hi : i = .memcpy ∨ i = .memmove ∨ i = .memset)
    (hargs : ∀ a ∈ c.args, Rets TopNS (a.val.eval ρ : M Val)) :
    OptC b (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  simp only at hci
  subst hci
  unfold beginCall
  dsimp only
  split
  · exact optC_throw _
  · split
    · exact optC_bind (optC_checkCallArgs ρ [] 0 args hargs) fun _ =>
        optC_bind (optC_checkStoreBacks _) fun _ => optC_throw _
    · refine optC_bind_of (optC_evalCallArgs cfg 0 ρ [] 0 args _ hargs)
        (rets_evalCallArgs_topNS cfg 0 ρ [] 0 args _ hargs) fun vs hvs => ?_
      have kont : ∀ v, TopNS v → OptC b (do
          let w ← callResult ⟨.intrinsic i, fty, args, attrs, ra, tk, md, cc⟩ {} vs v
          match (⟨.intrinsic i, fty, args, attrs, ra, tk, md, cc⟩ : Call).intrinsicRefusal? with
          | some why => unsupported why
          | none => (pure (Sum.inr w) : M (CallTarget ⊕ Val))) := fun v hv =>
        optC_bind (optC_callResult _ _ _ hv _) fun w => by
          split
          · exact optC_throw _
          · exact optC_pure _
      split
      · refine optC_bind (optC_hideFrame _ _ _) fun _ => ?_
        refine optC_bind_of (optC_exec_mem i hi vs hvs fty cfg) (rets_exec_topNS i hi vs fty cfg)
          fun v hv => ?_
        exact optC_bind (optC_hideFrame _ _ _) fun _ => kont v hv
      · refine optC_bind (optC_vaTailTag _ _ _ _ _) fun _ => ?_
        refine optC_bind_of (optC_exec_mem i hi vs hvs fty cfg) (rets_exec_topNS i hi vs fty cfg)
          fun v hv => ?_
        exact kont v hv

/-- **`beginCall` of an F4 call commutes with `withOpt b`** when its operands have no top-level
stamp: the callee arm's only resolutions are the arguments' `dereferenceable` checks
(`optC_evalCallArgs`); the memory intrinsics' are of their pointer arguments, which the argument
pass keeps stamp-free (`rets_evalCallArgs_topNS`). -/
theorem optC_beginCall [Who] (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) (ha : Bool)
    (hc : Equiv.Corr.callL4 ha c = true)
    (hargs : ∀ a ∈ c.args, Rets TopNS (a.val.eval ρ : M Val)) :
    OptC b (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)) := by
  have hcal : (match c.callee with
      | .defined _ | .external _ => true
      | .intrinsic .memcpy | .intrinsic .memmove | .intrinsic .memset => true
      | _ => false) = true := by
    simp only [Equiv.Corr.callL4, Bool.and_eq_true] at hc
    exact hc.1.1.1.1.1.1.1.1.1.1
  cases hcallee : c.callee with
  | intrinsic i =>
    rw [hcallee] at hcal
    have hi : i = .memcpy ∨ i = .memmove ∨ i = .memset := by
      cases i <;> simp at hcal ⊢
    exact optC_beginCall_intr cfg m fn ρ c i hcallee hi hargs
  | indirect q => rw [hcallee] at hcal; simp at hcal
  | _ =>
    exact optC_beginCall_direct cfg m fn ρ c (by simp [hcallee]) (by simp [hcallee]) hargs

end Equiv.Whole.StartLinkOptnone
