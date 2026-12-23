import Equiv.Whole.ArgvStrAccessFree

/-!
# `AccessFreeStmt`: the `init`, `fnResume` and `EnvFrame.resume` arms

Three of the five fields of `FreeArms m` (`ArgvStrAccessFree`).

Each arm keeps `St.accessFree` (`Equiv.Ops.KeepsFree`) and returns frames that keep `FreeMS`.

* `freeInit_of_ctx` (`init`), at `InF6 p ∧ CorrP p m`. It goes through `freeInit`, which takes two
  module facts:
  * `FnsFree m`: every definition has the default `memory(...)`, `{}` parameter attributes and is
    not variadic (`fnsFree_of_ctx`: `attrs_inert`, `hA_of_inF6`, `FuncRel`).
  * `DeclsFree m`: every declaration has the default `memory(...)` (`declsFree_of_ctx`: `declOkD`
    and `declAttrs_mem_of_inert`).

  A definition's `pushAct (fn.attrs.meet {})` then pushes a `readwrite` activation, and
  `bindRoots` adds no root, since no `{}` parameter is rooted (`keepsFree_initFn`). A
  declaration's frame gets `dc.attrs.meet {}`, whose `mem` is `{}`.
* `freeFnResume` (`fnResume`), at a frame with `k = .inst` (`SuspOk`). Every piece fixes
  `StG.nonHeap`: `releaseCopies`, `hideFrame`, `callResult` and, on unwinding, `unwindArgs`,
  `unwindCopies`, `vaExit` and `exitParams true true`. `padFor _ _ .inst _` is `pure none`.
  `popFrame` drops the head activation (`keepsFree_popFrame`).
* `freeEnvResume` (`EnvFrame.resume`): `setCbLate` keeps every activation's `mem`.

Nothing here is assumed.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Ops

theorem setCbLate_mem (l : CalleeLate) (acts : List Act) :
    ∀ a ∈ Act.setCbLate l acts, ∃ b ∈ acts, a.mem = b.mem := by
  intro a ha
  cases acts with
  | nil => simp [Act.setCbLate] at ha
  | cons b rest =>
    simp only [Act.setCbLate, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨b, List.mem_cons_self .., rfl⟩
    · exact ⟨a, List.mem_cons_of_mem _ ha, rfl⟩

/-- As `setCbLate_mem`, for `errnomem` (`Act.setCbLate` rewrites only `cbLate`,
`IR/Sem/State.lean:390-392`). -/
theorem setCbLate_mem_errno (l : CalleeLate) (acts : List Act) :
    ∀ a ∈ Act.setCbLate l acts, ∃ b ∈ acts, a.errnomem = b.errnomem := by
  intro a ha
  cases acts with
  | nil => simp [Act.setCbLate] at ha
  | cons b rest =>
    simp only [Act.setCbLate, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨b, List.mem_cons_self .., rfl⟩
    · exact ⟨a, List.mem_cons_of_mem _ ha, rfl⟩

theorem accessFree_setCbLate {s : St} (l : CalleeLate) (h : s.accessFree = true) :
    (s.setActs (Act.setCbLate l s.acts)).accessFree = true := by
  rw [accessFree_iff] at h ⊢
  refine ⟨h.1, fun a ha => ?_, h.2.2.imp id fun he a ha => ?_⟩
  · obtain ⟨b, hb, e⟩ := setCbLate_mem l s.acts a ha
    exact e.trans (h.2.1 b hb)
  · obtain ⟨b, hb, e⟩ := setCbLate_mem_errno l s.acts a ha
    exact e.trans (he b hb)

theorem freeEnvResume (e : EnvFrame) (r : Ret) (he : e.attrs.mem = {}) :
    (letI : Who := Who.main; KeepsFree (EnvFrame.resume (H := Mem) e r : M (CallFrame ⊕ Ret))) ∧
    (letI : Who := Who.main; Rets ResumeOk (EnvFrame.resume (H := Mem) e r : M (CallFrame ⊕ Ret))) := by
  letI : Who := Who.main
  constructor
  · cases r with
    | ret v =>
      simp only [EnvFrame.resume]
      split
      · exact FixesFrom.bind (keepsFree_modify fun s h => by
          rw [accessFree_iff] at h ⊢; exact h) fun _ => FixesFrom.of_fixes (Fixes.pure' _)
      · exact FixesFrom.of_fixes (Fixes.pure' _)
      · simp only [wholeMem_mem]
        refine FixesFrom.bind (KeepsFree.of_afProj (Fixes.get')) fun _ => ?_
        refine FixesFrom.bind (KeepsFree.of_afProj ?_) fun _ => ?_
        · af_fixes
        refine FixesFrom.bind (keepsFree_modify fun s h => accessFree_setCbLate _ h) fun _ => ?_
        refine FixesFrom.bind (KeepsFree.of_afProj ?_) fun _ => ?_
        · af_fixes
        refine FixesFrom.bind (KeepsFree.of_afProj ?_) fun _ => ?_
        · af_fixes
        exact FixesFrom.of_fixes (Fixes.pure' _)
    | unwind p =>
      simp only [EnvFrame.resume]
      refine KeepsFree.of_afProj ?_
      af_fixes
  · cases r with
    | ret v =>
      simp only [EnvFrame.resume]
      split
      · exact Rets.bind fun _ => Rets.pure (show EnvMemOk (.env _) from he)
      · exact Rets.pure (show EnvMemOk (.env _) from he)
      · simp only [wholeMem_mem]
        exact Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ =>
          Rets.bind fun _ => Rets.pure (show EnvMemOk (.env _) from he)
    | unwind p =>
      simp only [EnvFrame.resume]
      split
      · exact Rets.bind fun _ => Rets.throw _
      · exact Rets.throw _

section Enter
variable [Who]


omit [Who] in
theorem needsRoot_empty (cfg : SemCfg) (v : Val) : needsRoot cfg false v {} = false := by
  unfold needsRoot; split
  · simp [ParamAttrs.rooted]
  · rfl

omit [Who] in
theorem any_needsRoot_false (cfg : SemCfg) (ps : List ParamAttrs) (args : List Val)
    (hps : ∀ a ∈ ps, a = {}) :
    (argPairs ps args).any (fun (v, a) => needsRoot cfg false v a) = false := by
  rw [List.any_eq_false]
  rintro ⟨v, a⟩ hp
  have ha := List.of_mem_zip hp |>.2
  have : a = {} := by
    rcases List.mem_append.1 ha with h | h
    · exact hps a h
    · exact List.eq_of_mem_replicate h
  subst this
  simp [needsRoot_empty]

omit [Who] in
theorem keepsFree_bindRoots (cfg : SemCfg) (ps : List ParamAttrs) (args : List Val)
    (hps : ∀ a ∈ ps, a = {}) :
    KeepsFree (bindRoots cfg ({} : MemEffects) ps args : M (List Val)) := by
  intro o s l r s' hv hr
  rw [bindRoots_run] at hr
  simp only [T.ret.injEq, Prod.mk.injEq] at hr
  rw [← hr.2.2]
  have h := any_needsRoot_false cfg ps args hps
  unfold bindRootsSt
  -- `bindRootsSt` (`IR/Spec/Call.lean:965-974`) asks `rootKinds` (`IR/Syntax/Ast.lean:661`),
  -- false at `{}` whatever `errnoArg` is.
  have : ({} : MemEffects).rootKinds (s.errnoArg args) = false := by
    cases s.errnoArg args <;> decide
  rw [this, h]; exact hv


theorem keepsFree_pushAct (a : FnAttrs) (ha : a.mem = {}) : KeepsFree (pushAct a : M Unit) := by
  have hk : KeepsFree (do
      let mark ← LHeap.access ‹Who› (CReq.actMark a.nofree)
      modify fun s => s.setActs (a.act mark :: s.acts) : M Unit) := by
    refine FixesFrom.bind (KeepsFree.of_afProj (Fixes.afProj_of_nonHeap (LHeapFrame.access _ _)))
      fun mark => keepsFree_modify fun s h =>
        accessFree_setActs_cons (FnAttrs.act_rw ha mark).1 (FnAttrs.act_rw ha mark).2 h
  unfold pushAct
  dsimp only
  split
  · exact FixesFrom.bind (KeepsFree.of_afProj (Equiv.Ops.Fixes.afProj_of_nonHeap (fixes_unsupported _))) fun _ => hk
  · exact hk

omit [Who] in
theorem fixes_enterActive (m : Module) (f : FnId) : Fixes afProj (enterActive m f : M Unit) := by
  unfold enterActive
  refine Fixes.bind (Fixes.get') fun _ => Fixes.bind ?_ fun _ => ?_
  · refine Fixes.forIn_list fun _ _ => ?_
    unfold Module.func?
    af_fixes
  · exact Fixes.modify' fun _ => rfl



local macro "fx_leaf" : tactic => `(tactic| first
  | exact fixes_ub _ | exact fixes_unsupported _ | exact LHeapFrame.access _ _
  | exact Fixes.throw' _ | exact fixes_chooseInt)

theorem fixes_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    Fixes StG.nonHeap (checkDerefBytes what attr p n : M Unit) := by
  unfold checkDerefBytes; fixes_steps; all_goals fx_leaf

theorem fixes_applyLeaf (md : ValMd) (v : Val) :
    Fixes StG.nonHeap (md.applyLeaf v : M Val) := by
  unfold ValMd.applyLeaf; fixes_steps
  all_goals (try unfold PPtr.fixedR); all_goals (try fixes_steps); all_goals fx_leaf

theorem fixes_applyPoison (md : ValMd) (v : Val) :
    Fixes StG.nonHeap (md.applyPoison v : M Val) := by
  unfold ValMd.applyPoison; fixes_steps
  all_goals exact fixes_applyLeaf _ _

omit [Who] in
theorem fixes_resolveR (p : PPtr) (n al : Nat) (call : Bool) :
    Fixes StG.nonHeap (p.resolveR n al call : M _) := by
  unfold PPtr.resolveR; fixes_steps; all_goals fx_leaf

omit [Who] in
theorem fixes_resolveP (p : PPtr) (n : Nat) (call : Bool) :
    Fixes StG.nonHeap (p.resolveP n call : M _) := by
  unfold PPtr.resolveP; fixes_steps; all_goals exact fixes_resolveR _ _ _ _

set_option maxHeartbeats 1000000 in
theorem fixes_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    Fixes StG.nonHeap (checkAttrs what a v : M Val) := by
  unfold checkAttrs
  repeat' (first
    | with_reducible refine Fixes.bind ?_ fun _ => ?_
    | with_reducible refine Fixes.ite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.dite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible exact Fixes.pure' _
    | with_reducible exact Fixes.get'
    | exact fixes_ub _ | exact fixes_unsupported _ | exact Fixes.throw' _
    | exact fixes_applyPoison _ _ | exact fixes_checkDerefBytes _ _ _ _
    | exact fixes_resolveP _ _ _
    | split)

theorem keepsFree_initFn (m : Module) (f : FnId) (fn : Func) (args : List Val)
    (hf : m.funcs[f]? = some fn) (hmem : fn.attrs.mem = {}) (hps : ∀ a ∈ fn.paramAttrs, a = {}) :
    KeepsFree (initFn {} m f args : M FnFrame) := by
  have hk : KeepsFree (do
      let args ← List.mapM (fun x => checkAttrs "parameter" x.snd.forEntry x.fst)
            (args.zip (fn.paramAttrs ++ List.replicate args.length ({} : ParamAttrs)))
      enterActive m f
      pushAct fn.attrs
      let args ← bindRoots ({} : SemCfg) ({} : MemEffects) fn.paramAttrs args
      LHeap.access ‹Who› (CReq.pushFrame ({} : SemCfg) f)
      pure ({ fn := f, blk := 0, pc := 0, env := Env.jump #[] 0 args } : FnFrame) : M FnFrame) := by
    refine FixesFrom.bind (KeepsFree.of_afProj (Equiv.Ops.Fixes.afProj_of_nonHeap ?_)) fun _ => ?_
    · exact Fixes.mapM_list fun _ => fixes_checkAttrs _ _ _
    refine FixesFrom.bind (KeepsFree.of_afProj (fixes_enterActive m f)) fun _ => ?_
    refine FixesFrom.bind (keepsFree_pushAct _ hmem) fun _ => ?_
    refine FixesFrom.bind (keepsFree_bindRoots _ _ _ hps) fun _ => ?_
    exact FixesFrom.bind (KeepsFree.of_afProj (Equiv.Ops.Fixes.afProj_of_nonHeap
      (LHeapFrame.access _ _))) fun _ => FixesFrom.of_fixes (Fixes.pure' _)
  unfold initFn
  simp only [Module.func?, hf, pure_bind, FnAttrs.meet_default]
  rw [hmem]
  split
  · exact hk
  · exact FixesFrom.bind (FixesFrom.of_fixes (Fixes.throw' _)) fun _ => hk



end Enter

theorem keepsFree_throw_bind {α β : Type} (e : Outcome) (g : α → M β) :
    KeepsFree ((throw e : M α) >>= g) := by
  intro o s l r s' hv hr
  rw [SemM.run_bind, SemM.run_throw] at hr
  simp only [T.ret_bind, T.pure_eq, T.prepend_ret, T.ret.injEq, Prod.mk.injEq] at hr
  rw [← hr.2.2]; exact hv

def FnsFree (m : Module) : Prop :=
  ∀ (f : FnId) (fn : Func), m.funcs[f]? = some fn →
    fn.attrs.mem = {} ∧ (∀ a ∈ fn.paramAttrs, a = {}) ∧ fn.ty.varargs = false
def DeclsFree (m : Module) : Prop := ∀ (d : DeclId) (dc : Decl), m.decls[d]? = some dc → dc.attrs.mem = {}

theorem freeInit {m : Module} (hF : FnsFree m) (hD : DeclsFree m) (c : CallTarget)
    (hs : c.site = {}) :
    (letI : Who := Who.main; KeepsFree (IR.init (H := Mem) {} m c : M CallFrame)) ∧
    (letI : Who := Who.main; Rets EnvMemOk (IR.init (H := Mem) {} m c : M CallFrame)) := by
  letI : Who := Who.main
  rcases c with ⟨code, args, argTys, site⟩
  simp only at hs
  subst hs
  cases code with
  | fn f =>
    cases hf : m.funcs[f]? with
    | none =>
      simp only [IR.init, Module.func?, hf, throwIllFormed]
      exact ⟨keepsFree_throw_bind _ _,
        Rets.bind_of (Q := fun _ => False) (fun _ _ _ _ _ h => by cases h)
          fun _ h => h.elim⟩
    | some fn =>
      obtain ⟨hm, hps, hv⟩ := hF f fn hf
      simp only [IR.init, Module.func?, hf, pure_bind, hv, Bool.false_and, Bool.false_eq_true,
        ite_false]
      exact ⟨FixesFrom.bind (keepsFree_initFn m f fn args hf hm hps) fun _ =>
        FixesFrom.of_fixes (Fixes.pure' _), Rets.bind fun _ => Rets.pure (show EnvMemOk (.fn _) from trivial)⟩
  | decl d =>
    cases hd : m.decls[d]? with
    | none =>
      simp only [IR.init, Module.decl?, hd, throwIllFormed]
      exact ⟨keepsFree_throw_bind _ _,
        Rets.bind_of (Q := fun _ => False) (fun _ _ _ _ _ h => by cases h)
          fun _ h => h.elim⟩
    | some dc =>
      simp only [IR.init, Module.decl?, hd, pure_bind]
      exact ⟨FixesFrom.of_fixes (Fixes.pure' _), Rets.pure (by
        show (dc.attrs.meet {}).mem = ({} : MemEffects)
        rw [FnAttrs.meet_default]; exact hD d dc hd)⟩
  | block b l =>
    simp only [IR.init]
    exact ⟨FixesFrom.of_fixes (Fixes.throw' _), Rets.throw _⟩

/-! ## Resuming a function frame -/

section R
variable [Who]

theorem fixes_argAtExit (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes StG.nonHeap (argAtExit a u x : M Unit) := by
  unfold argAtExit freeCopy poisonArg; fixes_steps

theorem fixes_checkReturnedArgs (ret : Ty) (v : Val) :
    ∀ (as : List Arg) (xs : List Val), Fixes StG.nonHeap (checkReturnedArgs ret v as xs : M Unit)
  | [], _ => by unfold checkReturnedArgs; fixes_steps
  | _ :: _, [] => by unfold checkReturnedArgs; fixes_steps
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    unfold checkReturnedArgs
    exact Fixes.bind (fixes_argAtExit _ _ _) fun _ => fixes_checkReturnedArgs ret v as xs

local macro "nh_steps" : tactic => `(tactic| repeat' (first
    | with_reducible refine Fixes.bind ?_ fun _ => ?_
    | with_reducible refine Fixes.ite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.dite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.forIn_list fun _ _ => ?_
    | with_reducible refine Fixes.foldlM_list fun _ _ => ?_
    | with_reducible exact Fixes.pure' _
    | with_reducible exact Fixes.get'
    | exact fixes_ub _ | exact fixes_unsupported _ | exact Fixes.throw' _
    | exact LHeapFrame.access _ _
    | exact fixes_applyPoison _ _
    | exact fixes_checkDerefBytes _ _ _ _
    | exact fixes_resolveP _ _ _
    | split))

theorem fixes_checkDeref (what : String) (deref orNull : Nat) (v : Val) (as : List ParamAttrs)
    (pend : Bool) : Fixes StG.nonHeap (checkDeref what deref orNull v as pend : M Val) := by
  unfold checkDeref; nh_steps

theorem fixes_fixedR (p : PPtr) : Fixes StG.nonHeap (p.fixedR : M _) := by
  unfold PPtr.fixedR; nh_steps

set_option maxHeartbeats 1000000 in
theorem fixes_checkAttrsAll (what : String) (as : List ParamAttrs) (md : ValMd) (v : Val)
    (pend : Bool) : Fixes StG.nonHeap (checkAttrsAll what as md v pend : M Val) := by
  unfold checkAttrsAll
  repeat' (first
    | exact fixes_checkDeref _ _ _ _ _ _
    | exact fixes_fixedR _
    | with_reducible refine Fixes.bind ?_ fun _ => ?_
    | with_reducible refine Fixes.ite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.dite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.forIn_list fun _ _ => ?_
    | with_reducible refine Fixes.foldlM_list fun _ _ => ?_
    | with_reducible exact Fixes.pure' _
    | exact fixes_ub _ | exact fixes_unsupported _ | exact Fixes.throw' _
    | exact fixes_applyPoison _ _
    | split
    | (dsimp only; done)
    | (dsimp only))

theorem fixes_callResult (c : Call) (cr : ParamAttrs) (args : List Val) (v : Val)
    (late : CalleeLate) : Fixes StG.nonHeap (callResult c cr args v late : M Val) := by
  unfold callResult
  repeat' (first
    | exact fixes_checkReturnedArgs _ _ _ _
    | exact fixes_checkAttrsAll _ _ _ _ _
    | with_reducible refine Fixes.bind ?_ fun _ => ?_
    | with_reducible refine Fixes.ite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible exact Fixes.pure' _
    | exact fixes_ub _ | exact fixes_unsupported _
    | split
    | (dsimp only; done)
    | (dsimp only))

local macro "nh_all" : tactic => `(tactic| repeat' (first
    | with_reducible refine Fixes.bind ?_ fun _ => ?_
    | with_reducible refine Fixes.ite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.dite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.forIn_list fun _ _ => ?_
    | with_reducible exact Fixes.pure' _
    | with_reducible exact Fixes.get'
    | exact fixes_ub _ | exact fixes_unsupported _ | exact Fixes.throw' _
    | exact LHeapFrame.access _ _
    | ((with_reducible refine Fixes.modify' ?_); intro _; rfl)
    | assumption
    | split
    | fixes_unfold
    | (dsimp only; done)
    | (dsimp only)))

theorem fixes_hideFrame (fn : Func) (ρ : Env) (h : Bool) :
    Fixes StG.nonHeap (hideFrame fn ρ h : M Unit) := by
  unfold hideFrame hideByval markNoModRef; nh_all

omit [Who] in
theorem fixes_releaseCopies (n : Nat) : Fixes StG.nonHeap (releaseCopies n : M Unit) := by
  unfold releaseCopies; nh_all

theorem fixes_unwindArgs : ∀ (as : List Arg) (xs : List Val),
    Fixes StG.nonHeap (unwindArgs as xs : M Unit)
  | [], _ => by unfold unwindArgs; nh_all
  | _ :: _, [] => by unfold unwindArgs; nh_all
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := fixes_unwindArgs as xs
    unfold unwindArgs poisonDead poisonArg; nh_all

theorem fixes_unwindCopies : ∀ (as : List Arg) (xs : List Val),
    Fixes StG.nonHeap (unwindCopies as xs : M Unit)
  | [], _ => by unfold unwindCopies; nh_all
  | _ :: _, [] => by unfold unwindCopies; nh_all
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := fixes_unwindCopies as xs
    have ha := fixes_argAtExit
    unfold unwindCopies; nh_all
    all_goals exact fixes_argAtExit _ _ _

theorem fixes_exitParams_unwind (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), Fixes StG.nonHeap (exitParams true true arg ps i : M Unit)
  | [], _ => by rw [exitParams]; exact Fixes.pure' _
  | _ :: ps, i => by
    have ih := fixes_exitParams_unwind arg ps (i + 1)
    rw [exitParams]
    simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
    unfold poisonRecorded poisonArg; nh_all

omit [Who] in
theorem fixes_vaExit (fn : Func) : Fixes StG.nonHeap (vaExit fn : M Unit) := by
  unfold vaExit; nh_all

theorem keepsFree_popFrame : KeepsFree (popFrame : M Unit) := by
  unfold popFrame
  refine FixesFrom.bind (KeepsFree.of_afProj (Fixes.afProj_of_nonHeap (LHeapFrame.access _ _)))
    fun _ => ?_
  refine FixesFrom.bind (KeepsFree.of_afProj (Fixes.afProj_of_nonHeap (LHeapFrame.access _ _)))
    fun _ => ?_
  refine keepsFree_modify fun s h => ?_
  have h' : (s.setActive s.active.tail).accessFree = true := by
    rw [← h]; exact accessFree_of_afProj rfl
  exact accessFree_setActs_tail h'


section Res
open Equiv.Ops (KeepsFree)

omit [Who] in
theorem keepsFree_nh {α : Type} {x : M α} (h : Fixes StG.nonHeap x) : KeepsFree x :=
  KeepsFree.of_afProj (Fixes.afProj_of_nonHeap h)

local macro "kf_all" : tactic => `(tactic| repeat' (first
    | exact keepsFree_popFrame
    | exact keepsFree_nh (fixes_releaseCopies _)
    | exact keepsFree_nh (fixes_hideFrame _ _ _)
    | exact keepsFree_nh (fixes_callResult _ _ _ _ _)
    | exact keepsFree_nh (fixes_unwindArgs _ _)
    | exact keepsFree_nh (fixes_unwindCopies _ _)
    | exact keepsFree_nh (fixes_vaExit _)
    | exact keepsFree_nh (fixes_exitParams_unwind _ _ _)
    | exact keepsFree_nh (fixes_ub _)
    | exact keepsFree_throw_bind _ _
    | exact FixesFrom.of_fixes (Fixes.pure' _)
    | exact FixesFrom.of_fixes (Fixes.throw' _)
    | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
    | split
    | (dsimp only; done)
    | (dsimp only)))

local macro "rk_all" : tactic => `(tactic| repeat' (first
    | (with_reducible refine Rets.pure ?_); exact trivial
    | exact Rets.throw _
    | exact Rets.bind_of (Q := fun _ => False) (fun _ _ _ _ _ h => by cases h) fun _ h => h.elim
    | with_reducible refine Rets.bind fun _ => ?_
    | split
    | (dsimp only; done)
    | (dsimp only)))

theorem keepsFree_fnResume (m : Module) (fr : FnFrame) (r : Ret) (hk : fr.k = .inst) :
    KeepsFree (IR.fnResume (H := Mem) m fr r : M (CallFrame ⊕ Ret)) := by
  simp only [IR.fnResume, Module.func?]
  refine FixesFrom.bind (keepsFree_nh (fixes_releaseCopies _)) fun _ => ?_
  cases m.funcs[fr.fn]? with
  | none => simp only [throwIllFormed]; exact keepsFree_throw_bind _ _
  | some fn =>
    simp only [pure_bind]
    cases r
    · simp only [hk]; kf_all
    · simp only [hk, padFor, pure_bind]; kf_all

theorem rets_fnResume (m : Module) (fr : FnFrame) (r : Ret) (hk : fr.k = .inst) :
    Rets ResumeOk (IR.fnResume (H := Mem) m fr r : M (CallFrame ⊕ Ret)) := by
  simp only [IR.fnResume, Module.func?]
  refine Rets.bind fun _ => ?_
  cases m.funcs[fr.fn]? with
  | none =>
    simp only [throwIllFormed]
    exact Rets.bind_of (Q := fun _ => False) (fun _ _ _ _ _ h => by cases h) fun _ h => h.elim
  | some fn =>
    simp only [pure_bind]
    cases r
    · simp only [hk]; rk_all
    · simp only [hk, padFor, pure_bind]; rk_all

omit [Who] in
/-- **The `fnResume` arm of `FreeArms`.** -/
theorem freeFnResume (m : Module) (fr : FnFrame) (r : Ret) (hk : fr.k = .inst) :
    (letI : Who := Who.main; KeepsFree (IR.fnResume (H := Mem) m fr r : M (CallFrame ⊕ Ret))) ∧
    (letI : Who := Who.main; Rets ResumeOk (IR.fnResume (H := Mem) m fr r : M (CallFrame ⊕ Ret))) :=
  letI : Who := Who.main
  ⟨keepsFree_fnResume m fr r hk, rets_fnResume m fr r hk⟩

end Res

end R

/-- An F6 module's definitions have the default `memory(...)`, `{}` parameter attributes and are
not variadic (`FuncRel`, `hA_of_inF6`, `attrs_inert`). -/
theorem fnsFree_of_ctx {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) : FnsFree m := by
  obtain ⟨ws, hC⟩ := hc.1
  intro f fn hf
  have hIA := Equiv.Whole.EntryF1.attrs_inert hC
    (Equiv.Whole.RelF6EntryProof.lower_attrs_inert_F6 p hp) fn (Array.mem_of_getElem? hf)
  obtain ⟨d', w', hd', -, hR', -⟩ := Equiv.Whole.Scope.of_corrWith hC hf
  obtain ⟨-, hpa1, -⟩ := Equiv.Corr.FactsF6.hA_of_inF6 hp d' (List.mem_of_getElem? hd')
  refine ⟨?_, ?_, hR'.va⟩
  · obtain ⟨x, y, z, n, o, e⟩ := (Equiv.Corr.inertAttrsL_iff _).1 hIA
    rw [e]
  · have h := hR'.paramAttrs_empty hpa1
    intro a ha
    simpa using List.all_eq_true.1 h a ha

/-- An F6 module's declarations have the default `memory(...)` (`declOkD`'s inert attributes
through `DeclRel`). -/
theorem declsFree_of_ctx {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) : DeclsFree m := by
  obtain ⟨ws, hC⟩ := hc.1
  intro d dc hd
  obtain ⟨vd, hvd, hr⟩ := hC.decl_at hd
  have hok := List.all_eq_true.1 (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp) vd
    (List.mem_filter.1 hvd).1
  simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hok
  exact Equiv.Corr.declAttrs_mem_of_inert hok.1.1.2 hr.2.2.2.1

/-- **The `init` arm of `FreeArms` at F6.** -/
theorem freeInit_of_ctx {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) (c : CallTarget) (hs : c.site = {}) :
    (letI : Who := Who.main; KeepsFree (IR.init (H := Mem) {} m c : M CallFrame)) ∧
    (letI : Who := Who.main; Rets EnvMemOk (IR.init (H := Mem) {} m c : M CallFrame)) :=
  freeInit (fnsFree_of_ctx hp hc) (declsFree_of_ctx hp hc) c hs

end Equiv.Whole.ArgvStrEq
