import Equiv.Whole.StartLinkOptnoneStep

/-!
# c4 step 3: an environment step commutes with `allOptnone` (proof)

Proof of `StartLinkOptnone.allOptnone_envStep_stmt` (StartLinkOptnoneStep.lean): a built-in's
environment step, at a module whose declarations are built-ins (`DeclsBuiltin`) and arguments with
no `inttoptr` stamp, commutes with `withOpt b` at every oracle and from every state.

**The walker.** `CW b o x` is `CommAt (withOpt b) o (fun _ => True) x` (StateMapComm). Its closure
rules and the leaves of the C library's helpers are registered `@[local semwalk]`, and `cwalk` is
`semwalk` with a discharger that closes `GetInv` (a `get`'s continuation reads no part of the state
`withOpt b` changes: by `rfl`, as `withOpt b` changes only `addrs.allOptnone`).

**The route.** The only part of the step that reads what `withOpt b` changes is a pointer
resolution by exposure (`StG.exposureStands` reads `addrs.allOptnone`). The built-ins resolve only
through `PPtr.resolveP`: `free`'s (`freeChecked`) and `dereferenceable`'s in the argument checks
(`checkAttrs`). At a pointer with no stamp, `StG.exposedRes` is `none` and `unexposedIn` does not
read the flag, so `resolveP` commutes (`cw_resolveP`). The argument checks keep a top-level
pointer's missing stamp (`TS`, `rets_checkAttrs`), so `prelude`'s results reach `exec` stamp-free.

Status: proved, `allOptnone_envStep : allOptnone_envStep_stmt` (std-3).
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkOptnone.StepProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Equiv.Whole.StateMapComm

variable {α β : Type} {b : Bool} {o : Orc}

/-- `CommAt (withOpt b) o` with no guard: the walker's property. -/
abbrev CW (b : Bool) (o : Orc) {α : Type} (x : M α) : Prop := CommAt (withOpt b) o (fun _ => True) x

theorem cw_pure (a : α) : CW b o (pure a : M α) := CommAt.pure a
theorem cw_throw (e : Outcome) : CW b o (throw e : M α) := CommAt.throw e
theorem cw_throwThe (e : Outcome) : CW b o (throwThe Outcome e : M α) := CommAt.throwThe e
theorem cw_bind {x : M α} {f : α → M β} (hx : CW b o x) (hf : ∀ a, CW b o (f a)) :
    CW b o (x >>= f) := CommAt.bindU hx hf
/-- The continuation of a `get` reads the state only where `withOpt b` changes nothing. A plain
`def`, so that the walker does not split inside it before the discharger's `rfl`. -/
def GetInv (b : Bool) {α : Type} (k : St → M α) : Prop := ∀ s, k (withOpt b s) = k s
theorem cw_get_bind {k : St → M α} (hk : GetInv b k) (hc : ∀ s, CW b o (k s)) :
    CW b o (get >>= k) := CommAt.get_bind' (fun s _ => hk s) (fun s _ => hc s)
theorem cw_modify {f : St → St} (hf : ∀ s, f (withOpt b s) = withOpt b (f s)) :
    CW b o (modify f : M PUnit) := CommAt.modify fun s _ => hf s
theorem cw_map (g : α → β) {x : M α} (hx : CW b o x) : CW b o (g <$> x) := CommAt.map g hx
theorem cw_emit (e : Event) : CW b o (SemM.emit e : M Unit) := CommAt.emit e
theorem cw_liftExcept (x : Except Outcome α) : CW b o (IR.liftExcept x : M α) := CommAt.liftExcept x
theorem cw_ub (w : String) : CW b o (ub w : M α) := CommAt.ub w
theorem cw_unsupported (w : String) : CW b o (unsupported w : M α) := CommAt.unsupported w
theorem cw_throwIllFormed (w : String) : CW b o (throwIllFormed w : M α) := CommAt.throwIllFormed w
theorem cw_chooseInt : CW b o (FVM.chooseInt : M Nat) := CommAt.chooseInt (withOpt_wok b)
theorem cw_chooseEnv : CW b o (FVM.chooseEnv : M Nat) := CommAt.chooseEnv (withOpt_wok b)
theorem cw_getMem : CW b o (IR.getMem : M Mem) := CommAt.getMem (withOpt_wok b)
theorem cw_memRead (f : Mem → Except Outcome α) : CW b o (IR.memRead f : M α) :=
  CommAt.memRead (withOpt_wok b) f
theorem cw_access (w : Who) (r : CReq α) : CW b o (LHeap.access (H := Mem) w r : M α) :=
  CommAt.access (withOpt_wok b) w r
theorem cw_mapM {f : α → M β} (hf : ∀ a, CW b o (f a)) (l : List α) : CW b o (l.mapM f) :=
  CommAt.mapM hf (fun _ _ _ _ _ _ _ => trivial) l
theorem cw_forIn {γ : Type} {f : α → γ → M (ForInStep γ)} (hf : ∀ a c, CW b o (f a c)) (l : List α) (c : γ) :
    CW b o (forIn l c f) := CommAt.forIn hf (fun _ _ _ _ _ _ _ _ => trivial) l c
theorem cw_asInt (w : Nat) (v : Val) : CW b o (Val.asInt w v : M (PVal w)) := by
  unfold Val.asInt; split
  · split
    · exact cw_pure _
    · exact cw_throwIllFormed _
  · exact cw_throwIllFormed _
theorem cw_asPtr (v : Val) : CW b o (Val.asPtr v : M PPtr) := by
  unfold Val.asPtr; split
  · exact cw_pure _
  · exact cw_throwIllFormed _

attribute [local semwalk] cw_pure cw_throw cw_throwThe cw_bind cw_get_bind cw_modify cw_map cw_emit
  cw_liftExcept cw_ub cw_unsupported cw_throwIllFormed cw_chooseInt cw_chooseEnv cw_getMem cw_memRead
  cw_access cw_mapM cw_forIn cw_asInt cw_asPtr

macro "cwalk" : tactic => `(tactic| semwalk (disch := first | rfl | (intro _; rfl) | (intro _; intro _; rfl)))

section
variable [Who]

theorem cw_natArg (w : Nat) (v : Val) : CW b o (Libc.natArg w v : M Nat) := by
  unfold Libc.natArg; cwalk
theorem cw_allocSucceeds : CW b o (Libc.allocSucceeds : M Bool) := by
  unfold Libc.allocSucceeds; cwalk
theorem cw_heapFits (cfg : SemCfg) (n f : Nat) : CW b o (Libc.heapFits cfg n f : M Bool) := by
  unfold Libc.heapFits; cwalk
attribute [local semwalk] cw_natArg cw_allocSucceeds cw_heapFits
theorem cw_allocOk (cfg : SemCfg) (n f : Nat) : CW b o (Libc.allocOk cfg n f : M Bool) := by
  unfold Libc.allocOk; cwalk
attribute [local semwalk] cw_allocOk
theorem cw_heapAlloc (cfg : SemCfg) (fam : Fam) (n : Nat) : CW b o (Libc.heapAlloc cfg fam n : M Val) := by
  unfold Libc.heapAlloc; cwalk
attribute [local semwalk] cw_heapAlloc
theorem cw_emitTo (to : Libc.OutTo) (out : List UInt8) : CW b o (Libc.emitTo to out : M Unit) := by
  unfold Libc.emitTo; split <;> cwalk
theorem cw_outTarget (fd : Nat) : CW b o (Libc.outTarget fd : M Libc.OutTo) := by
  unfold Libc.outTarget
  have h : CW b o (LHeap.osReq (H := Mem) ‹Who› OSReq.get) := by
    show CW b o (osReqPlain .get : M _); unfold osReqPlain; cwalk
  cwalk
attribute [local semwalk] cw_emitTo cw_outTarget
theorem cw_write (a : Array Char) (to : Libc.OutTo) : CW b o (Libc.write a to : M Unit) := by
  unfold Libc.write; cwalk
attribute [local semwalk] cw_write
theorem cw_writeOrFail (a : Array Char) (fd : Nat) : CW b o (Libc.writeOrFail a fd : M _) := by
  unfold Libc.writeOrFail; cwalk
theorem cw_outEnd (e : EnvFrame) : CW b o (Libc.outEnd? e : M _) := by
  unfold Libc.outEnd?; cwalk
theorem cw_checkEffect (p : PPtr) (n : Nat) (w d : Bool) : CW b o (checkEffect p n w d : M (List Nat)) := by
  unfold checkEffect; simp only [checkForeign_mem]; cwalk
attribute [local semwalk] cw_writeOrFail cw_outEnd cw_checkEffect
theorem cw_cStr (p : PPtr) (mx : Option Nat) (d : Bool) : CW b o (Libc.cStr p mx d : M _) := by
  unfold Libc.cStr; cwalk
theorem cw_errnoStore (code : Option Nat) : CW b o (Libc.errnoStore code : M Unit) := by
  unfold Libc.errnoStore; simp only [checkForeign_mem]; cwalk
attribute [local semwalk] cw_cStr cw_errnoStore
theorem cw_errnoSet (e : EnvFrame) (dc : Decl) (f : Bool) (code : Option Nat) :
    CW b o (Libc.errnoSet e dc f code : M Unit) := by
  unfold Libc.errnoSet; cwalk
theorem cw_checkFree (bk : BlockId) (v : Option Ptr) (fam : Option Fam) : CW b o (checkFree bk v fam : M Unit) := by
  unfold checkFree; simp only [HeapReg.freeNote_mem]; cwalk
attribute [local semwalk] cw_errnoSet cw_checkFree
theorem cw_freeGuard (dc : Decl) (pa : ParamAttrs) (p : PPtr) (fam : Option Fam) (sz : Option Nat) (fr nr : Bool) :
    CW b o (Libc.freeGuard dc pa p fam sz fr nr : M _) := by
  unfold Libc.freeGuard; cwalk
theorem cw_checkDerefBytes (w a : String) (p : Ptr) (n : Nat) : CW b o (checkDerefBytes w a p n : M Unit) := by
  rw [checkDerefBytes_mem]; cwalk
theorem cw_exitParams (u : Bool) (arg : Nat → Option Val) : ∀ (as : List ParamAttrs) (i : Nat),
    CW b o (exitParams false u arg as i : M Unit)
  | [], _ => by unfold exitParams; cwalk
  | a :: as, i => by
    unfold exitParams; unfold poisonParam
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    have := cw_exitParams u arg as (i+1); cwalk
attribute [local semwalk] cw_freeGuard cw_checkDerefBytes cw_exitParams
theorem cw_builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val) :
    CW b o (builtinResult e dc args v : M Val) := by
  unfold builtinResult; cwalk
theorem cw_exitLimits (st : Bool) : CW b o (exitLimits st : M Unit) := by
  unfold exitLimits; cwalk
attribute [local semwalk] cw_builtinResult cw_exitLimits
theorem cw_withLimits (e : EnvFrame) {x : M α} (st : α → Bool) (hx : CW b o x) :
    CW b o (withLimits e x st) := by
  unfold withLimits; cwalk
theorem cw_beginExit (e : EnvFrame) (how : EnvExit) : CW b o (beginExit e how : M StepRes) := by
  unfold beginExit; cwalk
attribute [local semwalk] cw_withLimits cw_beginExit

/-! ## Resolving a pointer with no stamp -/

omit [Who] in
theorem exposedRes_none (s : St) (a : BitVec 64) (r : Option Ptr) :
    StG.exposedRes s a r none = none := by
  unfold StG.exposedRes; split
  · simp
  · rfl

omit [Who] in
theorem resolveIn_withOpt (a : BitVec 64) (r : Option Ptr) (sl) (s : St) (n al : Nat) (call : Bool) :
    (PPtr.noprov a r sl none).resolveIn (withOpt b s) n al call =
      (PPtr.noprov a r sl none).resolveIn s n al call := by
  unfold PPtr.resolveIn
  simp only [exposedRes_none]
  rfl

theorem cw_resolveP (p : PPtr) (hp : Val.noStamp (.ptr p) = true) (n : Nat) (call : Bool) :
    CW b o (p.resolveP n call : M PPtr) := by
  cases p with
  | noprov a r sl st =>
    simp only [Val.noStamp, Option.isNone_iff_eq_none] at hp
    subst hp
    unfold PPtr.resolveP PPtr.resolveR
    refine cw_bind ?_ fun _ => cw_pure _
    dsimp only
    refine CommAt.ite (fun _ => ?_) (fun _ => cw_pure _)
    refine cw_get_bind ?_ fun s => ?_
    · intro s
      show (if (PPtr.noprov a r sl none).unexposedIn (withOpt b s) n 1 call then _ else _) = _
      rw [resolveIn_withOpt]; rfl
    · cwalk
  | val q => unfold PPtr.resolveP PPtr.resolveR; cwalk
  | poison => unfold PPtr.resolveP PPtr.resolveR; cwalk
attribute [local semwalk] cw_resolveP

/-! ## Argument checks keep a pointer's missing stamp -/

/-- A top-level pointer in `v` has no stamp (the part of `Val.noStamp` the checks read). -/
def TS (v : Val) : Prop := ∀ p, v = .ptr p → Val.noStamp (.ptr p) = true

omit [Who] in
theorem ts_of_noStamp {v : Val} (h : Val.noStamp v = true) : TS v := by
  rintro p rfl; exact h

/-- `bind` whose continuation commutes where the first part's result satisfies `R`. -/
theorem cw_bind_rets {x : M α} {f : α → M β} {R : α → Prop} (hx : CW b o x) (hR : Rets R x)
    (hf : ∀ a, R a → CW b o (f a)) : CW b o (x >>= f) :=
  hx.bind (Q := fun a _ => R a) (fun s l a t _ h => hR o s l a t h) (fun a s ha => hf a ha s trivial)

theorem cw_applyLeaf (md : ValMd) (v : Val) : CW b o (md.applyLeaf v : M Val) := by
  unfold ValMd.applyLeaf PPtr.fixedR; split <;> cwalk
theorem cw_applyPoison (md : ValMd) (v : Val) : CW b o (md.applyPoison v : M Val) := by
  unfold ValMd.applyPoison; split
  · exact cw_bind (cw_mapM (fun _ => cw_applyLeaf md _) _) fun _ => cw_pure _
  · exact cw_applyLeaf md _
attribute [local semwalk] cw_applyLeaf cw_applyPoison

theorem rets_applyLeaf (md : ValMd) (v : Val) (hv : TS v) : Rets TS (md.applyLeaf v : M Val) := by
  unfold ValMd.applyLeaf
  have hpo : TS (.ptr .poison) := by rintro _ ⟨⟩; simp [Val.noStamp]
  split
  · split
    · split <;> exact Rets.pure (by rintro _ ⟨⟩)
    · exact Rets.pure (by rintro _ ⟨⟩)
  · refine Rets.bind fun k => ?_
    split
    · split
      · exact Rets.pure hpo
      · split
        · exact Rets.pure hpo
        · exact Rets.pure hv
    · exact Rets.pure hpo
  · exact Rets.pure hv

theorem rets_applyPoison (md : ValMd) (v : Val) (hv : TS v) : Rets TS (md.applyPoison v : M Val) := by
  unfold ValMd.applyPoison
  split
  · exact Rets.bind fun _ => Rets.pure (by rintro _ ⟨⟩)
  · exact rets_applyLeaf md _ hv

omit [Who] in
theorem ts_pre (c : Bool) (m : Option (FTy × BitVec 10)) (v : Val) (hv : TS v) :
    TS ((if c = true then v.poisonInts else v).noFPClass m) := by
  rintro p hp
  refine hv p ?_
  cases v with
  | int w x =>
    exfalso; cases x <;> rcases m with _ | ⟨f, mask⟩ <;> cases c <;>
      simp [Val.poisonInts, Val.noFPClass, noFPClassLeaf] at hp <;> split at hp <;>
      (try split at hp) <;> simp at hp
  | _ =>
    rcases m with _ | ⟨f, mask⟩ <;> cases c <;>
      simp [Val.poisonInts, Val.noFPClass, noFPClassLeaf] at hp ⊢ <;> exact hp

theorem cw_checkAttrs (what : String) (a : ParamAttrs) (v : Val) (hv : TS v) :
    CW b o (checkAttrs what a v : M Val) := by
  unfold checkAttrs
  dsimp only
  split
  all_goals first
    | refine cw_bind (cw_unsupported _) fun _ => ?_
    | skip
  all_goals refine cw_bind_rets (cw_applyPoison _ _) (rets_applyPoison _ _ (ts_pre _ _ _ hv)) ?_
  all_goals intro v hv
  all_goals cwalk
  all_goals exact hv _ rfl

theorem rets_checkAttrs (what : String) (a : ParamAttrs) (v : Val) (hv : TS v) :
    Rets TS (checkAttrs what a v : M Val) := by
  unfold checkAttrs
  dsimp only
  split
  · refine Rets.bind fun _ => ?_
    refine Rets.bind_of (rets_applyPoison _ _ (ts_pre _ _ _ hv)) ?_
    intro v hv
    repeat (first
      | exact Rets.pure hv
      | refine Rets.bind fun _ => ?_
      | split)
  all_goals refine Rets.bind_of (rets_applyPoison _ _ (ts_pre _ _ _ hv)) ?_
  all_goals intro v hv
  all_goals repeat (first
    | exact Rets.pure hv
    | refine Rets.bind fun _ => ?_
    | split)


/-! ## The argument checks and the prelude -/

theorem cw_mapM_mem {f : α → M β} : ∀ (l : List α), (∀ a ∈ l, CW b o (f a)) → CW b o (l.mapM f)
  | [], _ => by rw [List.mapM_nil]; exact cw_pure _
  | a :: l, h => by
    rw [List.mapM_cons]
    exact cw_bind (h a List.mem_cons_self) fun _ =>
      cw_bind (cw_mapM_mem l fun x hx => h x (List.mem_cons_of_mem _ hx)) fun _ => cw_pure _

/-- `mapM`'s results satisfy `R` where each call on a member does (UBFreeOracleIndepAReachInit's
`rets_mapM_mem`, for a property of the result alone). -/
theorem rets_mapM_all {R : β → Prop} {g : α → M β} :
    ∀ xs : List α, (∀ a ∈ xs, Rets R (g a)) → Rets (fun ys : List β => ∀ y ∈ ys, R y) (xs.mapM g)
  | [], _ => by
    rw [List.mapM_nil]; exact Rets.pure fun _ h => by simp at h
  | x :: xs, hg => by
    rw [List.mapM_cons]
    refine Rets.bind_of (hg x List.mem_cons_self) fun y hy =>
      Rets.bind_of (rets_mapM_all xs fun a ha => hg a (List.mem_cons_of_mem _ ha)) fun ys hys => ?_
    refine Rets.pure fun z hz => ?_
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hy
    · exact hys z hz

theorem cw_checkArgs (what : String) (f : ParamAttrs → ParamAttrs) (ps : List ParamAttrs)
    (args : List Val) (h : ∀ v ∈ args, TS v) : CW b o (checkArgs what f ps args : M (List Val)) := by
  unfold checkArgs
  exact cw_mapM_mem _ fun a ha => cw_checkAttrs _ _ _ (h _ (List.fst_mem_of_mem_zipIdx ha))

theorem rets_checkArgs (what : String) (f : ParamAttrs → ParamAttrs) (ps : List ParamAttrs)
    (args : List Val) (h : ∀ v ∈ args, TS v) :
    Rets (fun vs : List Val => ∀ v ∈ vs, TS v) (checkArgs what f ps args : M (List Val)) := by
  unfold checkArgs
  exact rets_mapM_all _ fun a ha => rets_checkAttrs _ _ _ (h _ (List.fst_mem_of_mem_zipIdx ha))

theorem cw_prelude (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (h : ∀ v ∈ e.args, TS v) :
    CW b o (Libc.prelude f e dc : M (List Val)) := by
  unfold Libc.prelude
  refine cw_bind_rets (cw_checkArgs _ _ _ _ h) (rets_checkArgs _ _ _ _ h) fun args _ => ?_
  cwalk

theorem rets_prelude (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (h : ∀ v ∈ e.args, TS v) :
    Rets (fun vs : List Val => ∀ v ∈ vs, TS v) (Libc.prelude f e dc : M (List Val)) := by
  unfold Libc.prelude
  refine Rets.bind_of (rets_checkArgs _ _ _ _ h) fun args hargs => ?_
  repeat (first
    | exact Rets.pure hargs
    | refine Rets.bind fun _ => ?_
    | split)

/-! ## The built-ins -/

theorem cw_fixedR (p : PPtr) : CW b o (p.fixedR : M (Option Fixed)) := by
  unfold PPtr.fixedR; split <;> cwalk
attribute [local semwalk] cw_fixedR

theorem cw_freeChecked (dc : Decl) (fam : Fam) (p : PPtr) (hp : Val.noStamp (.ptr p) = true)
    (nr : Bool) : CW b o (Libc.freeChecked dc fam p nr : M Unit) := by
  unfold Libc.freeChecked
  have := cw_resolveP (b := b) (o := o) p hp 0 false
  cwalk

theorem cw_execAlloc (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (args : List Val)
    (hf : f = .malloc ∨ f = .free) (h : ∀ v ∈ args, TS v) :
    CW b o (Libc.execAlloc {} f e dc args : M Libc.Res) := by
  rcases hf with rfl | rfl
  · unfold Libc.execAlloc; split <;> (try contradiction) <;> cwalk
  · unfold Libc.execAlloc
    split <;> (try contradiction)
    · rename_i p _
      unfold Val.asPtr
      split
      · rename_i q
        simp only [pure_bind]
        exact cw_bind (cw_freeChecked _ _ _ (h _ (by simp) q rfl) _) fun _ => cw_pure _
      · exact cw_bind_rets (R := fun _ => False) (cw_throwIllFormed _)
          (by unfold throwIllFormed; exact Rets.throw _) fun _ h => h.elim
    all_goals cwalk

theorem cw_execStdio (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (args : List Val)
    (hf : f = .puts ∨ f = .putchar) : CW b o (Libc.execStdio {} f e dc args : M Libc.Res) := by
  rcases hf with rfl | rfl <;> (unfold Libc.execStdio; split <;> (try contradiction) <;> cwalk)

theorem cw_exec (m : Module) (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (args : List Val)
    (hf : f = .malloc ∨ f = .free ∨ f = .puts ∨ f = .putchar) (h : ∀ v ∈ args, TS v) :
    CW b o (Libc.exec {} m f e dc args : M Libc.Res) := by
  rcases hf with rfl | rfl | rfl | rfl
  · exact cw_execAlloc _ _ _ _ (.inl rfl) h
  · exact cw_execAlloc _ _ _ _ (.inr rfl) h
  · exact cw_execStdio _ _ _ _ (.inl rfl)
  · exact cw_execStdio _ _ _ _ (.inr rfl)

/-! ## The environment step -/

omit [Who] in
/-- **c4 step 3** (`allOptnone_envStep_stmt`). -/
theorem allOptnone_envStep : allOptnone_envStep_stmt := by
  intro m e b hdb he hargs o
  letI : Who := Who.main
  have hts : ∀ v ∈ e.args, TS v := fun v hv => ts_of_noStamp (hargs v hv)
  show CW b o _
  cases hd : m.decls[e.decl]? with
  | none =>
    simp only [envStep, he, Module.decl?, hd]
    exact cw_bind_rets (R := fun _ => False) (cw_throwIllFormed _)
      (by unfold throwIllFormed; exact Rets.throw _) fun _ h => h.elim
  | some dc =>
    obtain ⟨fn, hbi, hf⟩ := hdb _ _ hd
    have hr : m.replaces? fn = none := by rcases hf with rfl | rfl | rfl | rfl <;> rfl
    simp only [envStep, he, Module.decl?, hd, hbi, hr, pure_bind]
    cases hst : e.started
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine cw_bind_rets (cw_prelude _ _ _ hts) (rets_prelude _ _ _ hts) fun args hA => ?_
      have hx := cw_exec (b := b) (o := o) m fn e dc args hf hA
      cwalk
    · simp only [↓reduceIte]
      cwalk
end
end Equiv.Whole.StartLinkOptnone.StepProof
