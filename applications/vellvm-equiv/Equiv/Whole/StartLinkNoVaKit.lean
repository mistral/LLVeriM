import Equiv.Ops.PlainActsF4Leaves
import Equiv.Whole.PlainActsOpd

/-!
# The `NoVa` kit: no live activation has a `va_start` area

`StartLinkHideFrame.StartActNoVa_stmt` asks that the last activation of every reached linked
configuration, the start function's `sa` (`StRen.acts`), have `va = none`. It is `hva` of
`hideMem_ren`, `StRen.hideMem` and `rrAt_hideFrame`.

**Invariant.** The fact is proved for **every** live activation: `NoVa acts := acts.all noVaB`,
`noVaB a := a.va.isNone`. It is acts-local, so it rides on the plain-activations walk
(`PlainActsWalk.Arms lm (fun s => PF s && NoVa s.acts) FrameInv.free`),
and `getLast?` is a corollary (`noVa_getLast`).

**Writers of `Act.va`.** In LLVM2Lean the only writer of `va` is `Act.vaSet`
(`IR/Sem/VaList.lean`), called by `vaBuild` (:274) from `vaAreas` from `vaStartExec`, the
`llvm.va_start` intrinsic (`IR/Sem/Intrinsic.lean:529`). On the linked module of an F4 program it is
never reached: every call is `CallPlain` (its intrinsics are memcpy/memmove/memset,
`CallPlain.intr`, from `InF4`/`CorrP` via `callFacts_of_corrP` for `m`'s functions and from
`startFunc` for the start function), which is the same premise `p_exec` takes. Nothing beyond `Hyp`.

Every other writer of the activations met on the walk keeps `NoVa` (leaves below):
* pushes of a fresh activation whose `va` is the default `none`: `FnAttrs.act` (`pushAct`),
  `FnAttrs.envAct` (`withLimits`), `StG.holdArgs`, `StG.pushInits`, `Act.pushExt`;
* pops: `acts.tail` (`popFrame`, `exitLimits`, `envRelease`), `StG.releaseFrame`, `StG.popExt`;
* head rewrites of other fields: `Act.setCbLate`, `Act.vaSetCall`, `Act.vaSetPrep`,
  `Act.vaAddLive`, `Act.vaDropLive`, `bindRoots`' `{top with id, params}`;
* maps and zips of other fields: `Act.exitView`/`Act.unexit`, `Act.errnoView`/`Act.unerrno`,
  `Act.relaxNone`/`Act.keepRights`, `Act.readsAllowed`, `Act.noteWrite`, `StG.exemptRelax`.
  (On the fast path `checkEffect` does not run them at all; they are listed for completeness.)

Only `Act.vaSet` breaks it.

No premise beyond the stated ones; no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkNoVa

/-! ## The predicate -/

/-- An activation without a `va_start` area. -/
def noVaB (a : Act) : Bool := a.va.isNone

/-- **No live activation has a `va_start` area.** -/
def NoVa (acts : List Act) : Bool := acts.all noVaB

theorem NoVa_iff (acts : List Act) : NoVa acts = true ↔ ∀ a ∈ acts, a.va = none := by
  simp [NoVa, noVaB, Option.isNone_iff_eq_none]

theorem noVa_nil : NoVa [] = true := rfl

/-- **The corollary the statement asks for**: the last activation has no `va_start` area. -/
theorem noVa_getLast {acts : List Act} (h : NoVa acts = true) :
    ∀ a ∈ acts.getLast?, a.va = none := by
  intro a ha
  exact (NoVa_iff acts).1 h a (List.mem_of_getLast? ha)

/-! ## Pushes -/

theorem noVa_cons {a : Act} {acts : List Act} (ha : a.va = none) (h : NoVa acts = true) :
    NoVa (a :: acts) = true := by
  simp only [NoVa, List.all_cons, Bool.and_eq_true]
  exact ⟨by simp [noVaB, ha], h⟩

theorem FnAttrs.act_va (a : FnAttrs) (k : Nat) : (a.act k).va = none := rfl

theorem FnAttrs.envAct_va (a : FnAttrs) (k : Nat) : (a.envAct k).va = none := rfl

/-- `pushAct`'s push. -/
theorem noVa_act_cons (a : FnAttrs) (k : Nat) {acts : List Act} (h : NoVa acts = true) :
    NoVa (a.act k :: acts) = true := noVa_cons (FnAttrs.act_va a k) h

/-- `withLimits`' push. -/
theorem noVa_envAct_cons (a : FnAttrs) (k : Nat) {acts : List Act} (h : NoVa acts = true) :
    NoVa (a.envAct k :: acts) = true := noVa_cons (FnAttrs.envAct_va a k) h

theorem noVa_pushExt (acts : List Act) (held : Bool) (L : ExtLimits) (h : NoVa acts = true) :
    NoVa (Act.pushExt acts held L) = true := by
  unfold Act.pushExt
  split
  · exact h
  · split
    · cases acts with
      | nil => rfl
      | cons a as =>
        simp only [NoVa, List.all_cons, Bool.and_eq_true] at h ⊢
        exact ⟨by simpa [noVaB] using h.1, h.2⟩
    · exact noVa_cons rfl h

theorem noVa_holdArgs {H : Type} [LHeap H] [HeapReg H] (s : StG H) (hs : List (Nat × Ptr × Keep))
    (h : NoVa s.acts = true) : NoVa (s.holdArgs hs).acts = true := by
  unfold StG.holdArgs
  simp only [StG.setEnvHeld]
  exact noVa_cons rfl h

theorem noVa_pushInits {H : Type} (s : StG H) (sh : List ParamShadow)
    (h : NoVa s.acts = true) : NoVa (s.pushInits sh).acts = true := by
  unfold StG.pushInits
  exact noVa_cons rfl h

/-! ## Pops -/

theorem noVa_tail {acts : List Act} (h : NoVa acts = true) : NoVa acts.tail = true := by
  cases acts with
  | nil => rfl
  | cons a as =>
    simp only [NoVa, List.all_cons, Bool.and_eq_true] at h
    exact h.2

theorem noVa_of_sublist {acts acts' : List Act} (hs : acts'.Sublist acts) (h : NoVa acts = true) :
    NoVa acts' = true := by
  rw [NoVa_iff] at h ⊢
  exact fun a ha => h a (hs.subset ha)

theorem noVa_releaseFrame {H : Type} (s : StG H) (h : NoVa s.acts = true) :
    NoVa s.releaseFrame.acts = true := by
  unfold StG.releaseFrame
  simp only [StG.setEnvHeld, StG.setActs]
  split
  · exact noVa_tail h
  · exact h

theorem noVa_popExt {H : Type} (s : StG H) (h : NoVa s.acts = true) :
    NoVa s.popExt.acts = true := by
  unfold StG.popExt
  simp only [StG.setActs]
  revert h
  cases s.acts with
  | nil => intro _; rfl
  | cons a as =>
    intro h
    dsimp only
    split
    · exact noVa_tail (acts := a :: as) h
    · exact h

/-! ## Head rewrites of other fields -/

/-- **A rewrite of the head that keeps its `va`** keeps `NoVa`. -/
theorem noVa_head {g : Act → Act} (hg : ∀ a, (g a).va = a.va) :
    ∀ {acts : List Act}, NoVa acts = true →
      NoVa (match acts with | a :: rest => g a :: rest | [] => []) = true
  | [], _ => rfl
  | a :: rest, h => by
    simp only [NoVa, List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨by simpa [noVaB, hg a] using h.1, h.2⟩

theorem noVa_setCbLate (l : CalleeLate) {acts : List Act} (h : NoVa acts = true) :
    NoVa (Act.setCbLate l acts) = true := by
  cases acts with
  | nil => rfl
  | cons a as => exact noVa_head (g := fun a => { a with cbLate := l }) (fun _ => rfl) h

theorem noVa_vaSetCall (v : Option (List (Ty × Option (Nat × Nat)))) {acts : List Act}
    (h : NoVa acts = true) : NoVa (Act.vaSetCall v acts) = true := by
  cases acts with
  | nil => rfl
  | cons a as => exact noVa_head (g := fun a => { a with vaCall := v }) (fun _ => rfl) h

theorem noVa_vaSetPrep (pr : VaPrep) {acts : List Act} (h : NoVa acts = true) :
    NoVa (Act.vaSetPrep pr acts) = true := by
  cases acts with
  | nil => rfl
  | cons a as => exact noVa_head (g := fun a => { a with vaPrep := some pr }) (fun _ => rfl) h

theorem noVa_vaAddLive (k : BlockId × Nat) {acts : List Act} (h : NoVa acts = true) :
    NoVa (Act.vaAddLive k acts) = true := by
  cases acts with
  | nil => rfl
  | cons a as => exact noVa_head (g := fun a => { a with vaLive := k :: a.vaLive }) (fun _ => rfl) h

theorem noVa_vaDropLive (k : BlockId × Nat) {acts : List Act} (h : NoVa acts = true) :
    NoVa (Act.vaDropLive k acts) = true := by
  cases acts with
  | nil => rfl
  | cons a as => exact noVa_head (g := fun a => { a with vaLive := a.vaLive.erase k }) (fun _ => rfl) h

/-- `bindRoots`' rewrite of the head (`{top with id, params}`, `IR/Sem/Frame.lean:390`). -/
theorem noVa_bindRootsTop (top : Act) (rest : List Act) (i : Nat) (ps : List ParamShadow)
    (h : NoVa (top :: rest) = true) : NoVa ({ top with id := i, params := ps } :: rest) = true := by
  simp only [NoVa, List.all_cons, Bool.and_eq_true] at h ⊢
  exact ⟨by simpa [noVaB] using h.1, h.2⟩

/-! ## Maps and zips of other fields -/

theorem noVa_map {g : Act → Act} (hg : ∀ a, (g a).va = a.va) {acts : List Act}
    (h : NoVa acts = true) : NoVa (acts.map g) = true := by
  rw [NoVa_iff] at h ⊢
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  rw [hg b]; exact h b hb

theorem noVa_exitView {acts : List Act} (h : NoVa acts = true) :
    NoVa (acts.map Act.exitView) = true := noVa_map (g := Act.exitView) (fun _ => rfl) h

theorem noVa_errnoView {acts : List Act} (h : NoVa acts = true) :
    NoVa (acts.map Act.errnoView) = true := noVa_map (g := Act.errnoView) (fun _ => rfl) h

theorem noVa_relaxNone {acts : List Act} (h : NoVa acts = true) :
    NoVa (acts.map Act.relaxNone) = true := noVa_map (g := Act.relaxNone) (fun _ => rfl) h

theorem noVa_readsAllowed {acts : List Act} (h : NoVa acts = true) :
    NoVa (acts.map Act.readsAllowed) = true := noVa_map (g := Act.readsAllowed) (fun _ => rfl) h

theorem noVa_noteWrite (since : Nat → BlockId → Bool) (b : BlockId) (k : BlockMeta) (x n : Nat)
    {acts : List Act} (h : NoVa acts = true) :
    NoVa (acts.map (Act.noteWrite since b k x n)) = true :=
  noVa_map (fun a => by unfold Act.noteWrite; split <;> rfl) h

/-- `Act.keepRights` keeps the first list's activations but their `params`. -/
theorem noVa_keepRights : ∀ {acts acts' : List Act}, NoVa acts = true →
    NoVa (Act.keepRights acts acts') = true
  | [], _, h => by simpa [Act.keepRights] using h
  | _ :: _, [], h => by simpa [Act.keepRights] using h
  | a :: as, a' :: as', h => by
    simp only [Act.keepRights, NoVa, List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨by simpa [noVaB] using h.1, noVa_keepRights (acts' := as') h.2⟩

/-- `Act.unexit` takes the second list's activations (but their rights). -/
theorem noVa_unexit : ∀ {acts acts' : List Act}, NoVa acts' = true →
    NoVa (Act.unexit acts acts') = true
  | [], _, h => by simpa [Act.unexit] using h
  | _ :: _, [], h => by simpa [Act.unexit] using h
  | a :: as, a' :: as', h => by
    simp only [Act.unexit, NoVa, List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨by simpa [noVaB] using h.1, noVa_unexit (acts := as) h.2⟩

/-- `Act.unerrno` takes the second list's activations (but their rights). -/
theorem noVa_unerrno : ∀ {acts acts' : List Act}, NoVa acts' = true →
    NoVa (Act.unerrno acts acts') = true
  | [], _, h => by simpa [Act.unerrno] using h
  | _ :: _, [], h => by simpa [Act.unerrno] using h
  | a :: as, a' :: as', h => by
    simp only [Act.unerrno, NoVa, List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨by simpa [noVaB] using h.1, noVa_unerrno (acts := as) h.2⟩

/-! ## The one writer that breaks it (for the record) -/

/-- `Act.vaSet` (`vaBuild`, from `llvm.va_start`) is the one writer that sets a `va`: on a
non-empty list it breaks `NoVa`. The walk never reaches it (`CallPlain.intr`). -/
theorem not_noVa_vaSet (r : VaRec) (a : Act) (as : List Act) :
    NoVa (Act.vaSet r (a :: as)) = false := by
  simp [Act.vaSet, NoVa, noVaB]



/-! ## The state predicate: `PF` with `NoVa` -/

open Equiv.Ops

/-- **The fast path, plain activations, and no `va_start` area.** `PF` alone does not suffice for
the walk: `checkEffect` is a no-op only under `accessFree`, so the `NoVa` half is carried with it. -/
def PV (s : St) : Bool := PF s && NoVa s.acts

theorem PV_iff (s : St) : PV s = true ↔ PF s = true ∧ NoVa s.acts = true := by
  simp [PV]

theorem PF_of_PV {s : St} (h : PV s = true) : PF s = true := ((PV_iff s).1 h).1

theorem noVa_of_PV {s : St} (h : PV s = true) : NoVa s.acts = true := ((PV_iff s).1 h).2

theorem accessFree_of_PV {s : St} (h : PV s = true) : s.accessFree = true :=
  accessFree_of_PF (PF_of_PV h)

theorem PV_mk {s : St} (h1 : PF s = true) (h2 : NoVa s.acts = true) : PV s = true :=
  (PV_iff s).2 ⟨h1, h2⟩

theorem PV_of_afProj {s s' : St} (h : afProj s' = afProj s) : PV s' = PV s := by
  have h1 := PF_of_afProj h
  simp only [afProj, Prod.mk.injEq] at h
  simp only [PV, h1, h.2.1]

/-- **`x` keeps `PV`.** -/
abbrev KeepsPV {α : Type} (x : M α) : Prop := FixesFrom PV true x

theorem KeepsPV.of_afProj {α : Type} {x : M α} (h : Fixes afProj x) : KeepsPV x :=
  fun _ _ _ _ _ hv hr => (PV_of_afProj (h.run hr)).trans hv

theorem KeepsPV.map {α β : Type} {x : M α} {g : α → β} (h : KeepsPV x) :
    KeepsPV (g <$> x) := by
  rw [map_eq_pure_bind]
  exact FixesFrom.bind h fun _ => FixesFrom.of_fixes (Fixes.pure' _)

theorem KeepsPV.discard {α : Type} {x : M α} (h : KeepsPV x) :
    KeepsPV (Functor.discard x) := by
  unfold Functor.discard; rw [map_const]; exact h.map

theorem KeepsPV.seq_right {α β : Type} {x : M α} {y : M β} (hx : KeepsPV x)
    (hy : KeepsPV y) : KeepsPV (x *> y) := by
  rw [seqRight_eq_bind]; exact FixesFrom.bind hx fun _ => hy

/-- `KeepsPV` gives `KeepsPF` (the `PF` half of the end state). -/
theorem KeepsPV.pf {α : Type} {x : M α} (h : KeepsPV x) {o : Orc} {s s' : St}
    {l : List Event} {r : Except Outcome α} (hs : PV s = true) (hr : x.run o s = .ret l (r, s')) :
    PF s' = true :=
  PF_of_PV (h o s l r s' hs hr)

theorem keepsPV_checkEffect {p : PPtr} {n : Nat} {write defer : Bool} :
    KeepsPV (checkEffect p n write defer : M (List Nat)) := by
  intro o s l r s' hv hr
  rw [run_checkEffect_free (accessFree_of_PV hv)] at hr
  cases hr; exact hv

theorem keepsPV_modify {g : St → St} (hg : ∀ s, PV s = true → PV (g s) = true) :
    KeepsPV (modify g : M Unit) := by
  intro o s l r s' hv hr
  have : (modify g : M Unit).run o s = .ret [] (.ok (), g s) := rfl
  rw [this] at hr
  simp only [T.ret.injEq, Prod.mk.injEq] at hr
  rw [← hr.2.2]; exact hg s hv

/-- A `modify` that keeps `PF` and rewrites the activations keeping `NoVa`. -/
theorem keepsPV_modify_of {g : St → St} (hf : ∀ s, PF s = true → PF (g s) = true)
    (hn : ∀ s, PV s = true → NoVa (g s).acts = true) : KeepsPV (modify g : M Unit) :=
  keepsPV_modify fun s h => PV_mk (hf s (PF_of_PV h)) (hn s h)

theorem keepsPV_throw_bind {α β : Type} (e : Outcome) (g : α → M β) :
    KeepsPV ((throw e : M α) >>= g) := by
  intro o s l r s' hv hr
  rw [SemM.run_bind, SemM.run_throw] at hr
  simp only [T.ret_bind, T.pure_eq, T.prepend_ret, T.ret.injEq, Prod.mk.injEq] at hr
  rw [← hr.2.2]; exact hv

theorem keepsPV_nh {α : Type} {x : M α} (h : Fixes StG.nonHeap x) : KeepsPV x :=
  KeepsPV.of_afProj (Fixes.afProj_of_nonHeap h)

/-- **A `KeepsPF` step whose end activations keep `NoVa`** keeps `PV`. -/
theorem KeepsPV.of_pf {α : Type} {x : M α} (hx : KeepsPF x)
    (hn : ∀ o s l r s', PV s = true → x.run o s = .ret l (r, s') → NoVa s'.acts = true) :
    KeepsPV x :=
  fun o s l r s' hv hr => PV_mk (hx o s l r s' (PF_of_PV hv) hr) (hn o s l r s' hv hr)

/-- **A proof of `KeepsPV` that follows the code** (`pf_steps`' twin). -/
syntax "pv_steps" : tactic
macro_rules
  | `(tactic| pv_steps) => `(tactic| repeat' (first
    | with_reducible exact keepsPV_checkEffect
    | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
    | with_reducible refine KeepsPV.map ?_
    | with_reducible refine KeepsPV.seq_right ?_ ?_
    | with_reducible refine KeepsPV.discard ?_
    | (dsimp only; done)
    | (dsimp only)
    | split
    | (refine KeepsPV.of_afProj ?_; af_fixes; done)))

/-! ## The activations' writers at `PV` -/

theorem PV_setActs_cons {s : St} {a : Act} (ha : a.mem = .readwrite)
    (he : a.errnomem = .readwrite) (hp : plainB a = true) (hva : a.va = none) (h : PV s = true) :
    PV (s.setActs (a :: s.acts)) = true :=
  PV_mk (PF_setActs_cons ha he hp (PF_of_PV h)) (noVa_cons hva (noVa_of_PV h))

theorem PV_setActs_tail {s : St} (h : PV s = true) : PV (s.setActs s.acts.tail) = true :=
  PV_mk (PF_setActs_tail (PF_of_PV h)) (noVa_tail (noVa_of_PV h))

theorem PV_setCbLate {s : St} (l : CalleeLate) (h : PV s = true) :
    PV (s.setActs (Act.setCbLate l s.acts)) = true :=
  PV_mk (PF_setCbLate l (PF_of_PV h)) (noVa_setCbLate l (noVa_of_PV h))

section
variable [Who]

theorem keepsPV_pushAct (a : FnAttrs) (ha : a.mem = {}) : KeepsPV (pushAct a : M Unit) := by
  have hk : KeepsPV (do
      let mark ← LHeap.access ‹Who› (CReq.actMark a.nofree)
      modify fun s => s.setActs (a.act mark :: s.acts) : M Unit) := by
    refine FixesFrom.bind (KeepsPV.of_afProj (Fixes.afProj_of_nonHeap (LHeapFrame.access _ _)))
      fun mark => keepsPV_modify fun s h =>
        PV_setActs_cons (FnAttrs.act_rw ha mark).1 (FnAttrs.act_rw ha mark).2
          (FnAttrs.act_plain ha mark) (FnAttrs.act_va _ _) h
  unfold pushAct
  dsimp only
  split
  · exact FixesFrom.bind (keepsPV_nh (fixes_unsupported _)) fun _ => hk
  · exact hk

theorem keepsPV_popFrame : KeepsPV (popFrame : M Unit) := by
  unfold popFrame
  refine FixesFrom.bind (KeepsPV.of_afProj (Fixes.afProj_of_nonHeap (LHeapFrame.access _ _)))
    fun _ => ?_
  refine FixesFrom.bind (KeepsPV.of_afProj (Fixes.afProj_of_nonHeap (LHeapFrame.access _ _)))
    fun _ => ?_
  refine keepsPV_modify fun s h => ?_
  have h' : PV (s.setActive s.active.tail) = true := by
    rw [← h]; exact PV_of_afProj rfl
  exact PV_setActs_tail h'

end

/-- **`bindRoots` at `{}` parameters** keeps the state. -/
theorem keepsPV_bindRoots (cfg : SemCfg) (ps : List ParamAttrs) (args : List Val)
    (hps : ∀ a ∈ ps, a = {}) :
    KeepsPV (bindRoots cfg ({} : MemEffects) ps args : M (List Val)) := by
  intro o s l r s' hv hr
  rw [bindRoots_run] at hr
  simp only [T.ret.injEq, Prod.mk.injEq] at hr
  rw [← hr.2.2]
  have h : (argPairs ps args).any (fun (v, a) => needsRoot cfg false v a) = false := by
    rw [List.any_eq_false]
    rintro ⟨v, a⟩ hp
    have ha := List.of_mem_zip hp |>.2
    have : a = {} := by
      rcases List.mem_append.1 ha with h | h
      · exact hps a h
      · exact List.eq_of_mem_replicate h
    subst this
    simp [needsRoot_empty']
  unfold bindRootsSt
  have : ({} : MemEffects).rootKinds (s.errnoArg args) = false := by
    cases s.errnoArg args <;> decide
  rw [this, h]; exact hv

/-- **`vaNoteCall` keeps `PV`**: it writes only `vaCall` of the innermost activation. -/
theorem keepsPV_vaNoteCall (fty : FnTy) (code : Code) (args : List Arg) :
    KeepsPV (vaNoteCall fty code args : M Unit) := by
  refine KeepsPV.of_pf (keepsPF_vaNoteCall fty code args) fun o s l r s' hv hr => ?_
  have hn := noVa_of_PV hv
  unfold vaNoteCall at hr
  split at hr
  · split at hr
    · simp only [SemM.run_modify, T.ret.injEq, Prod.mk.injEq] at hr
      rw [← hr.2.2]
      exact noVa_vaSetCall _ hn
    · cases hr; exact hn
  · cases hr; exact hn

/-! ## Operands -/

open Equiv.Whole.ArgvStrEq in
theorem keepsPV_of_memFree {α : Type} {x : M α} (h : MemFree x) : KeepsPV x :=
  FixesFrom.of_fixes (fixes_of_memFree h)

section
variable [Who]
open Equiv.Whole.ArgvStrEq

theorem keepsPV_constEval {c : Const} (hc : ConstPlain c) : KeepsPV (c.eval : M Val) :=
  keepsPV_of_memFree (MemFree.constEval c hc)

theorem keepsPV_constEvalList {cs : List Const} (hc : ∀ c ∈ cs, ConstPlain c) :
    KeepsPV (Const.evalList cs : M (List Val)) :=
  keepsPV_of_memFree (MemFree.constEvalList cs hc)

theorem keepsPV_opdEval (ρ : Env) {a : Opd} (h : OpdPlain a) : KeepsPV (a.eval ρ : M Val) :=
  keepsPV_of_memFree (MemFree.opdEval ρ h)

theorem keepsPV_opdEvalList (ρ : Env) {os : List Opd} (h : ∀ a ∈ os, OpdPlain a) :
    KeepsPV (Opd.evalList ρ os : M (List Val)) :=
  keepsPV_of_memFree (MemFree.opdEvalList ρ h)

end

end Equiv.Whole.StartLinkNoVa
