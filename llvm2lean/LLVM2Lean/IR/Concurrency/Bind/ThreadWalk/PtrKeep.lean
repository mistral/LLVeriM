import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.RegPtrs
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlStack

/-!
# Every step keeps the register-pointer invariant

`MixJPost`'s pointer part, on a control: every pointer the thread holds is `null`, a stack block or
poison (`ctlPtrs m StackBlk`, `ThreadWalk/RegPtrs.lean`), and every frame is pointer-free where its
registers' types are (`ctlNoPtr`). `ctlNoPtr` also carries what the next steps need to stay so: a
function frame above a function frame returns a pointer-free type (`FnRetOk`, from the call it
answers), a pending call's arguments are pointer-free at its callee's pointer-free parameters
(`CallArgsOk`), and the argument `pthread_create` gives the thread it creates is `null`, a stack
block or poison (`CreateArgIn`). `ctlPtrs_keep`: every step from such a control ends at such
controls (`NxPtrs`, as `NxWf`).
-/

set_option linter.unusedSectionVars false

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.ThreadWalk

section Defs
variable {pick : Pick}

/-- **The argument `pthread_create` gives the thread it creates** (its fourth): `null`, a stack
block or poison (`callPtrsOk` makes it `null`). -/
def CreateArgIn (m : Module) (d : DeclId) (args : List Val) : Prop :=
  (m.decls[d]?.bind Decl.threadFn?) = some .create →
    ∀ pp, args[3]? = some (.ptr pp) → pp.In StackBlk

/-- A suspended frame of a stack: a function frame waiting at its call (`FnFrame.NoPtrWait`); an
environment frame `CreateArgIn` (kept through its resumption, `ctl_resume_env_args`). -/
def CallFrame.NoPtrWait (m : Module) : CallFrame → Prop
  | .fn fr => fr.NoPtrWait m
  | .env e => CreateArgIn m e.decl e.args

/-- **A function frame above a function frame returns a pointer-free type** (the call it answers
has a pointer-free result: `ctl_exec_call`'s last part). -/
def FnRetOk (m : Module) (fr : FnFrame) (st : List CallFrame) : Prop :=
  ∀ fr₂ st', st = .fn fr₂ :: st' → ∀ fn, m.funcs[fr.fn]? = some fn → fn.ty.ret.hasPtr = false

/-- **An environment frame above a function frame is not in exit processing**: only the start
frame, at the bottom of the root's stack, is (`EnvFrame.resume` returns its exit's value, which no
`FnRetOk` makes pointer-free, below it). -/
def EnvRetOk (e : EnvFrame) (st : List CallFrame) : Prop :=
  ∀ fr st', st = .fn fr :: st' → e.exit = none

/-- `FnRetOk` of every function frame of a stack, `EnvRetOk` of every environment frame. -/
def StackRetOk (m : Module) : List CallFrame → Prop
  | [] => True
  | .fn fr :: st => FnRetOk m fr st ∧ StackRetOk m st
  | .env e :: st => EnvRetOk e st ∧ StackRetOk m st

/-- **A stack's suspended frames**: each function frame waiting at its call and returning a
pointer-free type when a function frame is below it. -/
def StackNoPtr (m : Module) (st : List CallFrame) : Prop :=
  StackRetOk m st ∧ ∀ f ∈ st, CallFrame.NoPtrWait m f

/-- **A pending call into module code**: its arguments pointer-free at the callee's pointer-free
parameters, and the callee's return type pointer-free when a function frame waits below. -/
def CallArgsOk (m : Module) (ct : CallTarget) (st : List CallFrame) : Prop :=
  ∀ g fn, ct.code = .fn g → m.funcs[g]? = some fn →
    (∀ (k : Nat) (v : Val) (t : Ty), ct.args[k]? = some v → fn.ty.params[k]? = some t →
      t.hasPtr = false → v.noPtr = true) ∧
    ∀ fr₂ st', st = .fn fr₂ :: st' → fn.ty.ret.hasPtr = false


/-- **A control's frames, pointer-free where their registers' types are** (the typing part of
the register invariant): the running function frame `FnFrame.NoPtrOk`, every suspended one
`NoPtrWait`, with what keeps them so (`FnRetOk`, `CallArgsOk`, `CreateArgIn`); a value returned into
a function frame pointer-free. -/
def ctlNoPtr (m : Module) : TCtlG (GMem pick) → Prop
  | .init _ => True
  | .mach (.exec (.fn fr) st) => fr.NoPtrOk m ∧ FnRetOk m fr st ∧ StackNoPtr m st
  | .mach (.exec (.env e) st) => CreateArgIn m e.decl e.args ∧ EnvRetOk e st ∧ StackNoPtr m st
  | .mach (.call ct st) =>
      CallArgsOk m ct st ∧ (∀ d, ct.code = .decl d → CreateArgIn m d ct.args) ∧ StackNoPtr m st
  | .mach (.ret r st) => (∀ v fr st', r = .ret v → st = .fn fr :: st' → v.noPtr = true) ∧
      StackNoPtr m st
  | .answer _ _ st => StackNoPtr m st
  | .sync _ _ st => StackNoPtr m st
  | .wait _ k => ctlNoPtr m k

/-- **The register-pointer invariant on a control**: `ctlPtrs` at `StackBlk` and
`ctlNoPtr`. -/
def PtrInv (m : Module) (c : TCtlG (GMem pick)) : Prop :=
  ctlPtrs m StackBlk c ∧ ctlNoPtr m c

/-- **Where a step may go, `PtrInv`** at every control it resumes at (`NxWf`'s shape). -/
def NxPtrs (m : Module) : NxC pick → Prop
  | .cont c => PtrInv m c
  | .done _ => True
  | .spawn c₀ _ k _ => PtrInv m c₀ ∧
      (∀ su, c₀ = .init su → ∃ ct, su = pure ct ∧ PtrInv (pick := pick) m (.mach (.call ct []))) ∧
      ∀ n, PtrInv m (k n)
  | .block (.join _ k) => ∀ r, PtrInv m (k r)
  | .block _ => True

end Defs

section Keep
variable {pick : Pick} {m : Module} {f₀ : FnId} {i : Tid}

/-- **The set-up starts the root at `PtrInv`** when its arguments are pointer-free (`ctl_init`:
the call of the entry function on the root's stack). -/
theorem init_ptrs (hsp : m.spawns = true) {f : FnId} {args : List Val} {st₀ : StG (GMem pick)}
    (hargs : ∀ v ∈ args, v.noPtr = true) :
    StepCtlN pick m i (.init (entrySetup m f args)) st₀ (NxPtrs m) := by
  intro o x lg nx s₁ hr
  rw [ctl_init hsp o x lg nx s₁ hr]
  by_cases hi : i = .root
  case neg =>
    rw [ite_eq_right hi]
    exact ⟨⟨fun g _ pp hpp => absurd (hargs _ hpp) (by simp [Val.noPtr]), fun d hd => (by cases hd),
      fun fr hfr => by cases hfr⟩,
      ⟨fun g fn _ _ => ⟨fun k v t hv _ _ => hargs v (List.mem_of_getElem? hv),
        fun fr₂ st' h => (by cases h)⟩, fun d hd => (by cases hd),
        ⟨trivial, fun fr hfr => by cases hfr⟩⟩⟩
  rw [ite_eq_left hi]
  refine ⟨⟨fun g _ pp hpp => absurd (hargs _ hpp) (by simp [Val.noPtr]), fun d hd => (by cases hd),
    fun fr hfr => ?_⟩, ⟨fun g fn _ _ => ⟨fun k v t hv _ _ => hargs v (List.mem_of_getElem? hv),
      fun fr₂ st' h => (by simp [rootStack] at h)⟩, fun d hd => (by cases hd),
      ⟨⟨fun fr st' h => (by cases h), trivial⟩, fun fr hfr => ?_⟩⟩⟩
  · simp only [rootStack, List.mem_singleton] at hfr; subst hfr
    exact ⟨fun _ pp h => by simp [EnvFrame.start] at h, fun _ pp h => by simp [EnvFrame.start] at h⟩
  · simp only [rootStack, List.mem_singleton] at hfr; subst hfr
    exact fun _ pp h => by simp [EnvFrame.start] at h

theorem stackNoPtr_cons {f : CallFrame} {st : List CallFrame} (h : StackNoPtr m (f :: st)) :
    StackNoPtr m st :=
  ⟨by cases f <;> exact h.1.2, fun g hg => h.2 g (List.mem_cons_of_mem _ hg)⟩

theorem callAt_unique {fr : FnFrame} {c c' : Call} (h : CallAt m fr c) (h' : CallAt m fr c') :
    c = c' := by
  rcases h with ⟨fn, b, hf, hb, hi⟩ | ⟨n, u, fn, b, hf, hb, hi, ht⟩ <;>
  rcases h' with ⟨fn', b', hf', hb', hi'⟩ | ⟨n', u', fn', b', hf', hb', hi', ht'⟩ <;>
  obtain rfl := Option.some.inj (hf.symm.trans hf') <;>
  obtain rfl := Option.some.inj (hb.symm.trans hb')
  · rw [hi] at hi'; cases hi'; rfl
  · rw [hi] at hi'; cases hi'
  · rw [hi] at hi'; cases hi'
  · rw [ht] at ht'; cases ht'; rfl

theorem regOrNull_of_isNull {o : Opd} (h : o.isNull = true) : o.regOrNull = true := by
  cases o <;> first | rfl | exact h

/-- `PtrsFromAlloca` makes every call `callPtrsOk`. -/
theorem pfa_callPtrsOk (hp : m.PtrsFromAlloca f₀ = true) {fr : FnFrame} {c : Call}
    (hc : CallAt m fr c) : m.callPtrsOk c = true := by
  have key : ∀ {fn : Func} {b : Block}, m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b →
      (∀ c, .call c ∈ b.insts → m.callPtrsOk c = true) ∧
      (∀ c n u, b.term = .invoke c n u → m.callPtrsOk c = true) := by
    intro fn b hf hb
    have hfm : fn ∈ m.funcs.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf)
    have hbm : b ∈ fn.blocks.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)
    unfold Module.PtrsFromAlloca at hp
    simp only [Bool.and_eq_true, List.all_eq_true] at hp
    obtain ⟨-, hblk⟩ := hp.2 fn hfm
    obtain ⟨hins, hterm⟩ := hblk b hbm
    refine ⟨fun c hc => ?_, fun c n u hc => ?_⟩
    · have := hins _ hc
      simp only at this
      exact this.2
    · rw [hc] at hterm
      simp only [Bool.and_eq_true] at hterm
      exact hterm.1.2
  rcases hc with ⟨fn, b, hf, hb, hi⟩ | ⟨n, u, fn, b, hf, hb, -, ht⟩
  · exact (key hf hb).1 c (List.mem_of_getElem? hi)
  · exact (key hf hb).2 c n u ht

/-- A `callPtrsOk` call's pointer argument is a register or `null` where the rule asks for it. -/
theorem callPtrsOk_reg {c : Call} (h : m.callPtrsOk c = true) {k : Nat} {a : Arg}
    (ha : c.args[k]? = some a) (ht : a.ty.hasPtr = true)
    (hk : (∀ d, c.callee ≠ .external d) ∨ (m.isThreadCall .create c = true ∧ (k = 0 ∨ k = 3)) ∨
      (m.isThreadCall .join c = true ∧ k = 1)) :
    a.val.regOrNull = true := by
  unfold Module.callPtrsOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rcases hk with hne | ⟨hc, hk | hk⟩ | ⟨hj, hk⟩
  · have hall : (c.args.all fun a => !a.ty.hasPtr || a.val.regOrNull) = true := by
      revert h1
      cases hcl : c.callee with
      | external d => exact absurd hcl (hne d)
      | defined _ => exact id
      | indirect _ => exact id
      | intrinsic _ => exact id
    have := List.all_eq_true.mp hall a (List.mem_of_getElem? ha)
    simpa [ht] using this
  · subst hk
    rw [hc, ha] at h2
    simp at h2
    exact h2.2
  · subst hk
    rw [hc, ha] at h2
    simp at h2
    exact regOrNull_of_isNull h2.1
  · subst hk
    rw [hj, ha] at h3
    simpa using h3

local macro "rets_steps" : tactic => `(tactic| repeat' (first
  | exact Rets.throw _
  | refine Rets.bind fun _ => ?_
  | refine Rets.pure ?_
  | split
  | dsimp only))

/-- Arguments related by `ArgRel` (`threadPrelude`'s checks): each pointer derived from the one at
its index. -/
theorem lrel_derived : ∀ {vs args : List Val}, LRel ArgRel vs args →
    ∀ (k : Nat) (pp : PPtr), args[k]? = some (.ptr pp) →
      ∃ pp₀ : PPtr, vs[k]? = some (.ptr pp₀) ∧ pp₀.Derived pp
  | [], [], _, k, pp, h => by simp at h
  | v :: vs, a :: as, hr, 0, pp, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      obtain ⟨p, hp, hpp⟩ := hr.1.2 pp h
      refine ⟨p, by simp [hp], ?_⟩
      rcases hpp with hpp | hpp
      · exact .inr (.inl hpp)
      · exact .inl hpp
  | v :: vs, a :: as, hr, k + 1, pp, h => by
      simp only [List.getElem?_cons_succ] at h ⊢
      exact lrel_derived hr.2 k pp h
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

theorem rets_builtinResult [Who] (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val) :
    Rets (fun w => w = v) (builtinResult (H := GMem pick) e dc args v) := by
  unfold builtinResult
  rets_steps
  all_goals rfl

/-- `ctl_answer` with the answer's value pointer-free (`answerStep` returns `builtinResult` of an
`i32`, which returns it unchanged). -/
theorem ctl_answer_retNoPtr {a : ThreadAnswer} {e : EnvFrame} {st : List CallFrame}
    {st₀ : StG (GMem pick)} (hsp : m.spawns = true) :
    StepCtlN pick m i (.answer a e st) st₀ fun nx =>
      ∃ v, v.noPtr = true ∧ nx = .cont (.mach (.ret (.ret v) st)) := by
  refine stepCtlN_of hsp ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine Rets.bind fun _ => ?_
  dsimp only
  unfold answerStep
  repeat' (first
    | exact Rets.throw _
    | refine Rets.bind_of (rets_builtinResult _ _ _ _) fun w hw => ?_
    | refine Rets.bind fun _ => ?_
    | refine Rets.pure ?_
    | split
    | dsimp only)
  all_goals (subst hw; exact ⟨_, rfl, rfl⟩)

local macro "bc_steps" : tactic => `(tactic| repeat' (first
  | with_reducible refine Yields.bind_any fun _ => ?_
  | with_reducible refine Yields.pure' ?_
  | with_reducible refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine Yields.dite' (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Yields.throw'
  | (unfold ub; exact Yields.throw')
  | (unfold unsupported; exact Yields.throw')
  | (unfold throwIllFormed; exact Yields.throw')
  | (dsimp only; done)
  | split
  | dsimp only))

/-- `startPending_wf` with the start routine's parameters `[ptr]` (`startTy`). -/
theorem startPending_ty [Who] (code : Code) :
    Yields (startPending (H := GMem pick) m code)
      (fun r => r = none → ∃ f fn, code = .fn f ∧ m.funcs[f]? = some fn ∧
        fn.ty.params = [.ptr]) := by
  unfold startPending
  split
  · rename_i f
    refine Yields.bind (func?_yields m f) fun fn hfn => ?_
    bc_steps
    all_goals (intro h; first | exact ⟨f, fn, rfl, hfn, by simp_all [startTy]⟩ | cases h)
  · exact Yields.pure' fun h => by cases h

/-- `createChecks_wf` with the start routine's parameters `[ptr]`. -/
theorem createChecks_start [Who] (e : EnvFrame) (dc : Decl) (args : List Val) (attrNull : Bool)
    (start : Val) :
    Yields (createChecks (H := GMem pick) m e dc args attrNull start)
      (fun c => ∃ f fn, c = .fn f ∧ m.funcs[f]? = some fn ∧ fn.ty.params = [.ptr]) := by
  unfold createChecks
  repeat' (first
    | with_reducible refine Yields.bind (startPending_ty _) fun _ hp => ?_
    | with_reducible refine Yields.bind (Q := fun _ => False) Yields.throw' fun _ h => h.elim
    | (unfold unsupported
       with_reducible refine Yields.bind (Q := fun _ => False) Yields.throw' fun _ h => h.elim)
    | with_reducible exact Yields.throw'
    | (unfold ub; exact Yields.throw')
    | (unfold unsupported; exact Yields.throw')
    | split
    | with_reducible refine Yields.bind_any fun _ => ?_
    | with_reducible refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
    | dsimp only)
  all_goals first
    | exact Yields.pure' (hp rfl)
    | (rename_i hn
       exact Yields.pure' (hp (Option.eq_none_iff_forall_ne_some.mpr fun w h => hn w h)))

/-- `ctl_create_fn` with the answer's arguments derived from the call's (`rets_threadPrelude`),
the start routine's parameters `[ptr]` (`startPending`), and the child's argument derived from
the call's fourth. -/
theorem ctl_create_ptrs {e : EnvFrame} {dc : Decl} {st : List CallFrame} {st₀ : StG (GMem pick)}
    (hsp : m.spawns = true)
    (hf : threadCallAt? m (.exec (.env e) st) = some (.create, dc, e, st)) :
    StepCtlN pick m i (.mach (.exec (.env e) st)) st₀ fun nx => ∃ args : List Val,
      (∀ (k : Nat) (pp : PPtr), args[k]? = some (.ptr pp) →
        ∃ pp₀ : PPtr, e.args[k]? = some (.ptr pp₀) ∧ pp₀.Derived pp) ∧
      (nx = .cont (.mach (.exec (.env e) st)) ∨
        nx = .cont (.answer .failed { e with args, started := true } st) ∨
        ∃ g fn arg s₀, m.funcs[g]? = some fn ∧ fn.ty.params = [.ptr] ∧
          (∀ pp : PPtr, arg = .ptr pp →
            ∃ pp₀ : PPtr, e.args[3]? = some (.ptr pp₀) ∧ pp₀.Derived pp) ∧
          nx = .spawn (childCtl st₀ { code := .fn g, args := [arg], argTys := [.ptr] }) s₀
            (fun n => .answer (.created n) { e with args, started := true } st)) := by
  refine stepCtl_of_inv hsp (fun s => s.addrs = st₀.addrs) (fun _ => rfl) ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine HT.bind HT.modify' fun _ => ?_
  refine HT.pre (P' := fun s => s.addrs = st₀.addrs) ?_ fun s ⟨s0, h, hs⟩ => hs ▸ h
  dsimp only
  rw [hf]
  dsimp only
  refine ht_threadCall_create
    (R := fun args s => LRel ArgRel e.args args ∧ s.addrs = st₀.addrs)
    (S := fun args _ s => LRel ArgRel e.args args ∧ s.addrs = st₀.addrs)
    (C := fun args s => LRel ArgRel e.args args ∧ s.addrs = st₀.addrs)
    (HT.and' (HT.of_rets (rets_threadPrelude .create e dc)) (ht_fix (fixes_threadPrelude _ _ _) _))
    (fun _ => HT.const_and _ (ht_fix (fixes_singleFirst _) _))
    (fun _ _ _ _ _ _ _ _ _ => ⟨[], fun _ _ h => by simp at h, Or.inl rfl⟩)
    (fun _ => HT.const_and _ (ht_fix fixes_chooseInt _))
    (fun _ _ _ _ _ _ _ hp _ => ⟨_, lrel_derived hp.1, Or.inr (Or.inl rfl)⟩)
    fun a0 a1 a2 a3 _ o s l code s₁ hp hr => ?_
  obtain ⟨g, fn, rfl, hg, hty⟩ := createChecks_start (m := m) _ dc _ _ a2 o s l code s₁ hr
  have hA : s₁.addrs = st₀.addrs :=
    ht_fix (fixes_createChecks _ _ _ _ _ _) _ o s l (.fn g) s₁ hp.2 hr
  refine ⟨[a0, a1, a2, a3], lrel_derived hp.1, Or.inr (Or.inr ⟨g, fn, a3,
    StG.child { s₁ with spawned := true }, hg, hty,
    fun pp hpp => lrel_derived hp.1 3 pp (by simp [hpp]), ?_⟩)⟩
  rw [childCtl, hA]

/-- `ctl_join` with the answer's arguments derived from the call's (`threadPrelude`'s checks,
`rets_threadPrelude`). -/
theorem ctl_join_ptrs {e : EnvFrame} {dc : Decl} {st : List CallFrame} {st₀ : StG (GMem pick)}
    (hsp : m.spawns = true)
    (hf : threadCallAt? m (.exec (.env e) st) = some (.join, dc, e, st)) :
    StepCtlN pick m i (.mach (.exec (.env e) st)) st₀ fun nx => ∃ u args,
      (∀ (k : Nat) (pp : PPtr), args[k]? = some (.ptr pp) →
        ∃ pp₀ : PPtr, e.args[k]? = some (.ptr pp₀) ∧ pp₀.Derived pp) ∧
      nx = .block (.join u fun r => .answer (.joined r) { e with args, started := true } st) := by
  refine stepCtlN_of hsp ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine Rets.bind fun _ => ?_
  dsimp only
  rw [hf]
  dsimp only
  unfold threadCall
  refine Rets.bind_of (rets_threadPrelude .join e dc) fun args hrel => ?_
  rcases args with _ | ⟨v, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> dsimp only
  all_goals rets_steps
  all_goals exact ⟨_, _, lrel_derived hrel, rfl⟩

/-- `ctl_resume_env` keeping the frame's arguments (same proof). -/
theorem ctl_resume_env_args {r : Ret} {e : EnvFrame} {st : List CallFrame} {st₀ : StG (GMem pick)}
    (hsp : m.spawns = true) :
    StepCtlN pick m i (.mach (.ret r (.env e :: st))) st₀ fun nx =>
      (∃ e', nx = .cont (.mach (.exec (.env e') st)) ∧ e'.decl = e.decl ∧ e'.args = e.args ∧
        (e'.exit = e.exit ∨ e.exit = some .main ∧ ∃ v, r = .ret v ∧ e'.exit = some (.ret v))) ∨
      (e.exit = some .main ∧ (∃ p, r = .unwind p) ∧ nx = .cont (.mach (.ret r st))) := by
  refine stepCtlN_of hsp ?_
  letI : Who := Who.ofTid i
  refine rets_tstepT_mach (P := fun x =>
      (∃ e', x = .inl (.exec (.env e') st) ∧ e'.decl = e.decl ∧ e'.args = e.args ∧
        (e'.exit = e.exit ∨ e.exit = some .main ∧ ∃ v, r = .ret v ∧ e'.exit = some (.ret v))) ∨
      (e.exit = some .main ∧ (∃ p, r = .unwind p) ∧ x = .inl (.ret r st))) rfl ?_ ?_ ?_
  · show Rets _ (retK st <$> EnvFrame.resume (H := GMem pick) e r)
    rw [map_eq_pure_bind]
    refine Rets.bind_of ?_ fun y hy => Rets.pure hy
    unfold EnvFrame.resume
    cases r with
    | ret v =>
      dsimp only
      split
      next h => rets_steps; exact Or.inl ⟨_, rfl, rfl, rfl, Or.inr ⟨h, v, rfl, rfl⟩⟩
      next => rets_steps; exact Or.inl ⟨e, rfl, rfl, rfl, Or.inl rfl⟩
      next => simp only [wholeMem_gmem]; rets_steps
    | unwind _ =>
      dsimp only
      split
      next => rets_steps
      next => rets_steps
  · rintro s' (⟨e', h, h1, h2, h3⟩ | ⟨h0, h1, h⟩) <;> cases h
    · exact Or.inl ⟨e', rfl, h1, h2, h3⟩
    · exact Or.inr ⟨h0, h1, rfl⟩
  · rintro r' (⟨e', h, -⟩ | ⟨-, -, h⟩) <;> cases h

/-- `pthread_create` keeps `PtrInv`. -/
theorem keep_create {e : EnvFrame} {dc : Decl} {st : List CallFrame} {st₀ : StG (GMem pick)}
    (hsp : m.spawns = true)
    (hf : threadCallAt? m (.exec (.env e) st) = some (.create, dc, e, st))
    (hP : PtrInv (pick := pick) m (.mach (.exec (.env e) st))) :
    StepCtlN pick m i (.mach (.exec (.env e) st)) st₀ (NxPtrs m) := by
  obtain ⟨hptr, hca, hx, hsn⟩ := hP
  obtain ⟨-, hdc, hthr⟩ := threadCallAt?_some hf
  have htf : (m.decls[e.decl]?.bind Decl.threadFn?) = some .create := by rw [hdc]; exact hthr
  have hlib : LibPtrsIn m StackBlk e.decl e.args := hptr _ List.mem_cons_self
  have hst : ∀ g ∈ st, CallFrame.ptrsIn m StackBlk g :=
    fun g hg => hptr g (List.mem_cons_of_mem _ hg)
  have hans : ∀ (args : List Val), (∀ (k : Nat) (pp : PPtr), args[k]? = some (.ptr pp) →
      ∃ pp₀ : PPtr, e.args[k]? = some (.ptr pp₀) ∧ pp₀.Derived pp) →
      ∀ a, (∀ r, a ≠ .joined r) →
        PtrInv (pick := pick) m (.answer a { e with args, started := true } st) := by
    intro args hargs a ha
    refine ⟨⟨⟨fun _ pp hpp => ?_, fun ⟨r, hr⟩ => absurd hr (ha r)⟩, hst⟩, hsn⟩
    obtain ⟨pp₀, h0, hd⟩ := hargs 0 pp hpp
    exact (hlib.1 htf pp₀ h0).derived hd
  intro o x lg nx s₁ hr
  obtain ⟨args, hargs, h | h | ⟨g, fn, arg, s₀, hg, hty, harg, h⟩⟩ :=
    ctl_create_ptrs hsp hf o x lg nx s₁ hr
  · subst h; exact ⟨hptr, hca, hx, hsn⟩
  · subst h; exact hans args hargs .failed (fun r h => by cases h)
  · subst h
    have hcall : PtrInv (pick := pick) m
        (.mach (.call { code := .fn g, args := [arg], argTys := [.ptr] } [])) := by
      refine ⟨⟨fun g' _ pp hpp => ?_, fun d hd => (by cases hd), fun f hf => (by cases hf)⟩,
        ⟨fun g' fn' hg' hfn' => ⟨fun k v t _ ht htp => ?_, fun fr₂ st' h => (by cases h)⟩,
          fun d hd => (by cases hd), ⟨trivial, fun f hf => (by cases hf)⟩⟩⟩
      · have harg' : arg = .ptr pp := (List.mem_singleton.mp hpp).symm
        obtain ⟨pp₀, h3, hd⟩ := harg pp harg'
        exact (hca htf pp₀ h3).derived hd
      · cases hg'
        rw [hg] at hfn'; cases hfn'
        rw [hty] at ht
        rcases k with _ | k <;> simp at ht
        subst ht; simp [Ty.hasPtr] at htp
    have hkn : ∀ n, PtrInv (pick := pick) m
        (.answer (.created n) { e with args, started := true } st) :=
      fun n => hans args hargs _ (fun r h => by cases h)
    unfold childCtl
    split
    · refine And.intro ⟨trivial, trivial⟩ (And.intro (fun su h => ?_) hkn)
      cases h
      exact ⟨_, rfl, hcall⟩
    · refine And.intro hcall (And.intro (fun su h => ?_) hkn)
      cases h

/-- `pthread_join` keeps `PtrInv`. -/
theorem keep_join {e : EnvFrame} {dc : Decl} {st : List CallFrame} {st₀ : StG (GMem pick)}
    (hsp : m.spawns = true)
    (hf : threadCallAt? m (.exec (.env e) st) = some (.join, dc, e, st))
    (hP : PtrInv (pick := pick) m (.mach (.exec (.env e) st))) :
    StepCtlN pick m i (.mach (.exec (.env e) st)) st₀ (NxPtrs m) := by
  obtain ⟨hptr, -, -, hsn⟩ := hP
  obtain ⟨-, hdc, hthr⟩ := threadCallAt?_some hf
  have htf : (m.decls[e.decl]?.bind Decl.threadFn?) = some .join := by rw [hdc]; exact hthr
  have hlib : LibPtrsIn m StackBlk e.decl e.args := hptr _ List.mem_cons_self
  have hst : ∀ g ∈ st, CallFrame.ptrsIn m StackBlk g :=
    fun g hg => hptr g (List.mem_cons_of_mem _ hg)
  intro o x lg nx s₁ hr
  obtain ⟨u, args, hargs, rfl⟩ := ctl_join_ptrs hsp hf o x lg nx s₁ hr
  refine fun r => ⟨⟨⟨fun h => absurd h (by rintro (⟨n, hn⟩ | hn) <;> cases hn), fun _ pp hpp => ?_⟩,
    hst⟩, hsn⟩
  obtain ⟨pp₀, h1, hd⟩ := hargs 1 pp hpp
  exact (hlib.2 htf pp₀ h1).derived hd

/-- A running function frame's step keeps `PtrInv` (`ctl_exec_regPtrsK`, `ctl_exec_call`,
`ctl_exec_ret_noPtr`, dispatched by `ctl_exec`). -/
theorem keep_exec_fn (hm : m.wf = .ok ()) (hp : m.PtrsFromAlloca f₀ = true)
    (hsp : m.spawns = true) (hsf : m.SumFrag = true) {fr : FnFrame} {st : List CallFrame}
    {st₀ : StG (GMem pick)} (hP : PtrInv (pick := pick) m (.mach (.exec (.fn fr) st))) :
    StepCtlN pick m i (.mach (.exec (.fn fr) st)) st₀ (NxPtrs m) := by
  obtain ⟨hptr, hok, hfret, hsn⟩ := hP
  have hfrp : ∀ (l : Nat) (pp : PPtr), fr.env[l]? = some (.ptr pp) → pp.In StackBlk
    := hptr _ List.mem_cons_self
  have hst : ∀ g ∈ st, CallFrame.ptrsIn m StackBlk g :=
    fun g hg => hptr g (List.mem_cons_of_mem _ hg)
  intro o x lg nx s₁ hr
  have hK := ctl_exec_regPtrsK (f₀ := f₀) hm hp hsp hok o x lg nx s₁ hr
  have hC := ctl_exec_call (f₀ := f₀) hm hp hsp hsf hok o x lg nx s₁ hr
  have hR := ctl_exec_ret_noPtr hm hsp hok o x lg nx s₁ hr
  rcases ctl_exec hsp o x lg nx s₁ hr with ⟨fr', rfl, hpc⟩ |
    ⟨ct, fr', c₂, rfl, hfn, -, -, hc₂, hdef, hext⟩ | ⟨r, rfl, -⟩
  · obtain ⟨hok', henv⟩ := hK fr' rfl
    refine ⟨fun g hg => ?_, hok', fun fr₂ st' h fn hf => hfret fr₂ st' h fn (hpc.1 ▸ hf), hsn⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · intro l' pp hl
      rcases henv l' pp hl with h | ⟨-, q, rfl, hk⟩
      · exact hfrp l' pp h
      · exact Or.inr hk
    · exact hst g hg
  · obtain ⟨hwait, henv, c, hc, hlen, hargs, hcode⟩ := hC ct fr' rfl
    have hcc := callAt_unique hc₂ hc
    rw [hcc] at hdef hext
    have hok2 := pfa_callPtrsOk hp hc
    have hex : ∀ k v, ct.args[k]? = some v → ∃ a, c.args[k]? = some a := fun k v hv =>
      ⟨_, List.getElem?_eq_getElem (hlen ▸ (List.getElem?_eq_some_iff.mp hv).1)⟩
    have hin : ∀ (k : Nat) (a : Arg) (pp : PPtr),
        c.args[k]? = some a → ct.args[k]? = some (.ptr pp) →
        (a.ty.hasPtr = true → a.val.regOrNull = true) → pp.In StackBlk := by
      intro k a pp ha hv hro
      cases hty : a.ty.hasPtr with
      | false => have := (hargs k a _ ha hv).1 hty; simp [Val.noPtr] at this
      | true =>
        rcases (hargs k a _ ha hv).2 (hro hty) pp rfl with h | ⟨q, rfl, hq⟩ | ⟨l', pp₀, hl, hd⟩
        · subst h; trivial
        · exact Or.inl hq
        · exact (hfrp l' pp₀ hl).derived hd
    have hcal : ∀ d (f : ThreadFn), ct.code = .decl d →
        (m.decls[d]?.bind Decl.threadFn?) = some f →
        (∀ d', c.callee ≠ .external d') ∨ m.isThreadCall f c = true := by
      intro d f hd htf
      by_cases hx : ∃ d', c.callee = .external d'
      · obtain ⟨d', hcl⟩ := hx
        have h' := hext d' hcl
        rw [hd] at h'; cases h'
        exact .inr (by simp [Module.isThreadCall, hcl, htf])
      · exact .inl fun d' h => hx ⟨d', h⟩
    refine ⟨⟨fun g hg pp hpp => ?_, fun d hd => ⟨fun htf pp hpp => ?_, fun htf pp hpp => ?_⟩,
      fun g' hg' => ?_⟩, fun g fn hg hfn' => ⟨fun k v t hv ht htp => ?_,
        fun fr₂ st' _ => (hcode g fn hg hfn').1⟩, fun d hd htf pp hpp => ?_,
      ⟨fun fr₂ st' h fn hf => hfret fr₂ st' h fn (hfn ▸ hf), hsn.1⟩, fun g' hg' => ?_⟩
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hpp
      obtain ⟨a, ha⟩ := hex k _ hk
      refine hin k a pp ha hk fun ht => callPtrsOk_reg hok2 ha ht (.inl fun d hcd => ?_)
      have := hext d hcd
      rw [hg] at this; cases this
    · obtain ⟨a, ha⟩ := hex 0 _ hpp
      exact hin 0 a pp ha hpp fun ht => callPtrsOk_reg hok2 ha ht
        ((hcal d .create hd htf).elim .inl fun h => .inr (.inl ⟨h, .inl rfl⟩))
    · obtain ⟨a, ha⟩ := hex 1 _ hpp
      exact hin 1 a pp ha hpp fun ht => callPtrsOk_reg hok2 ha ht
        ((hcal d .join hd htf).elim .inl fun h => .inr (.inr ⟨h, rfl⟩))
    · rcases List.mem_cons.mp hg' with rfl | hg'
      · intro l' pp hl
        rw [henv] at hl
        exact hfrp l' pp hl
      · exact hst g' hg'
    · rw [(hcode g fn hg hfn').2] at ht
      obtain ⟨a, ha⟩ := hex k v hv
      simp [List.getElem?_map, ha] at ht
      subst ht
      exact (hargs k a v ha hv).1 htp
    · obtain ⟨a, ha⟩ := hex 3 _ hpp
      exact hin 3 a pp ha hpp fun ht => callPtrsOk_reg hok2 ha ht
        ((hcal d .create hd htf).elim .inl fun h => .inr (.inl ⟨h, .inr rfl⟩))
    · rcases List.mem_cons.mp hg' with rfl | hg'
      · exact hwait
      · exact hsn.2 g' hg'
  · obtain ⟨fn, b, hfn, -⟩ := hok
    refine ⟨hst, fun v fr₂ st' hr' hst' => ?_, hsn⟩
    subst hr'
    exact hR v rfl fn hfn (hfret fr₂ st' hst' fn hfn)

/-- **Every step keeps `PtrInv`** (the register facts of `ThreadWalk/RegPtrs.lean`, dispatched as
`ctlWfS_keep` and `ctlExit_keep`). -/
theorem ctlPtrs_keep (hm : m.wf = .ok ()) (hp : m.PtrsFromAlloca f₀ = true)
    (hsp : m.spawns = true) (hfr : m.SumFrag = true) (_hrt : m.rootsNoParam = true)
    (_hen : m.entryBlocks = true) {c : TCtlG (GMem pick)} {st₀ : StG (GMem pick)}
    (hc : (CtlWfS m c ∧ EntryOk m c) ∨ (CtlExit m c ∧ st₀.atexit.handlers = []))
    (hni : ∀ su, c ≠ .init su)
    (hP : PtrInv m c) :
    StepCtlN pick m i c st₀ (NxPtrs m) := by
  rcases hc with ⟨⟨hw, -⟩, -⟩ | ⟨hce, hat⟩
  · cases c with
    | init su => exact absurd rfl (hni su)
    | sync _ _ _ => exact hw.elim
    | wait _ _ => exact hw.elim
    | answer a e st =>
      obtain ⟨hptr, hnp⟩ := hP
      intro o x lg nx s₁ hr
      obtain ⟨v, hv, rfl⟩ := ctl_answer_retNoPtr hsp o x lg nx s₁ hr
      exact ⟨hptr.2, fun v' fr st' h _ => (by cases h; exact hv), hnp⟩
    | mach ms =>
      cases hn : threadCallAt? m ms with
      | some y =>
        obtain ⟨f, dc, e, st⟩ := y
        obtain ⟨rfl, hdc, hthr⟩ := threadCallAt?_some hn
        have hin := decl_inFrag hfr hdc
        cases f
        all_goals first
          | exact keep_create hsp hn hP
          | exact keep_join hsp hn hP
          | (intro o x lg nx s₁ hr
             obtain ⟨r, rfl⟩ := ctl_exit hsp hn o x lg nx s₁ hr
             trivial)
          | (simp [Decl.inFrag, hthr] at hin)
      | none =>
        obtain ⟨hptr, hnp⟩ := hP
        cases ms with
        | call ct st =>
          obtain ⟨hcp, hlp, hsp'⟩ := hptr
          obtain ⟨hca, hcd, hsn⟩ := hnp
          obtain ⟨⟨f, fn, hcf, hfn⟩ | ⟨d, dc, hcd', hdc⟩, -⟩ := hw
          · intro o x lg nx s₁ hr
            have hE := ctl_enter_fn_env hsp hcf o x lg nx s₁ hr
            obtain ⟨fr, rfl, -, -, -⟩ := ctl_enter_fn hsp hcf o x lg nx s₁ hr
            obtain ⟨hfn', hb0, hpc, hlen, henv⟩ := hE fr rfl
            obtain ⟨hargs, hret⟩ := hca f fn hcf hfn
            refine ⟨fun g hg => ?_, noPtrOk_entry hm hfn hfn' hb0 hpc (hlen fn hfn)
              (fun k v t hv ht htp => ?_), fun fr₂ st' h fn' hf => ?_, hsn⟩
            · rcases List.mem_cons.mp hg with rfl | hg
              · intro l' pp hl
                obtain ⟨a, ha, -, hd⟩ := henv l' _ hl
                obtain ⟨pp₀, rfl, hd'⟩ := hd pp rfl
                exact (hcp f hcf pp₀ (List.mem_of_getElem? ha)).derived hd'
              · exact hsp' g hg
            · obtain ⟨a, ha, hnp1, -⟩ := henv k v hv
              exact hnp1 (hargs k a t ha ht htp)
            · rw [hfn', hfn] at hf; cases hf
              exact hret fr₂ st' h
          · intro o x lg nx s₁ hr
            obtain ⟨e, rfl, h1, h2, -, h4⟩ := ctl_enter_decl hsp hcd' o x lg nx s₁ hr
            refine ⟨fun g hg => ?_, ?_, fun fr₂ st' _ => h4, hsn⟩
            · rcases List.mem_cons.mp hg with rfl | hg
              · show LibPtrsIn m StackBlk e.decl e.args
                rw [h1, h2]; exact hlp d hcd'
              · exact hsp' g hg
            · show CreateArgIn m e.decl e.args
              rw [h1, h2]; exact hcd d hcd'
        | ret r st =>
          obtain ⟨v, rfl⟩ := hw
          obtain ⟨hvr, hsn⟩ := hnp
          cases st with
          | nil =>
            intro o x lg nx s₁ hr
            obtain ⟨-, rfl⟩ := ctl_end hsp o x lg nx s₁ hr
            trivial
          | cons f st =>
            have hsn' := stackNoPtr_cons hsn
            cases f with
            | fn fr =>
              have hwait : fr.NoPtrWait m := hsn.2 _ List.mem_cons_self
              have hfret : FnRetOk m fr st := hsn.1.1
              have hfrp : CallFrame.ptrsIn m StackBlk (.fn fr) := hptr _ List.mem_cons_self
              intro o x lg nx s₁ hr
              have hA := ctl_resume_regPtrs (f₀ := f₀) hm hp hsp hwait
                (fun v' h => by cases h; exact hvr v fr st rfl rfl) o x lg nx s₁ hr
              rcases ctl_resume_any hsp o x lg nx s₁ hr with ⟨fr', rfl, hfn, -⟩ | ⟨e, he, -⟩
              · obtain ⟨hok, henv⟩ := hA fr' rfl
                refine ⟨fun g hg => ?_, hok, fun fr₂ st' h fn hf => hfret fr₂ st' h fn (hfn ▸ hf),
                  hsn'⟩
                rcases List.mem_cons.mp hg with rfl | hg
                · exact fun l' pp hl => hfrp l' pp (henv l' pp hl)
                · exact hptr g (List.mem_cons_of_mem _ hg)
              · cases he
            | env e =>
              have hcw : CreateArgIn m e.decl e.args := hsn.2 _ List.mem_cons_self
              have her : EnvRetOk e st := hsn.1.1
              have hlib : LibPtrsIn m StackBlk e.decl e.args := hptr _ List.mem_cons_self
              intro o x lg nx s₁ hr
              rcases ctl_resume_env_args hsp o x lg nx s₁ hr with ⟨e', rfl, hd, ha, hx⟩ |
                ⟨-, ⟨p, hp'⟩, -⟩
              · refine ⟨fun g hg => ?_, ?_, fun fr₂ st' h => ?_, hsn'⟩
                · rcases List.mem_cons.mp hg with rfl | hg
                  · show LibPtrsIn m StackBlk e'.decl e'.args
                    rw [hd, ha]; exact hlib
                  · exact hptr g (List.mem_cons_of_mem _ hg)
                · show CreateArgIn m e'.decl e'.args
                  rw [hd, ha]; exact hcw
                · have := her fr₂ st' h
                  rcases hx with hx | ⟨hm', -⟩
                  · rw [hx]; exact this
                  · rw [this] at hm'; cases hm'
              · cases hp'
        | exec cf st =>
          cases cf with
          | fn fr => exact keep_exec_fn hm hp hsp hfr ⟨hptr, hnp⟩
          | env e =>
            obtain ⟨⟨dc, hdc⟩, hs0, hx⟩ := hw
            have hin := decl_inFrag hfr hdc
            have ht : dc.threadFn? = none := by
              simp only [threadCallAt?, hx, hs0, hdc, Option.isNone_none, Bool.not_false,
                Bool.and_self, ↓reduceIte, Option.map_eq_none_iff] at hn
              exact hn
            have hb : dc.builtin? = some .printf := by
              unfold Decl.inFrag at hin; rw [ht] at hin; simpa using hin
            intro o x lg nx s₁ hr
            exact (ctl_printf hsp hdc hb hs0 hx o x lg nx s₁ hr).elim
  · cases c with
    | mach ms =>
      cases ms with
      | exec cf st =>
        cases cf with
        | env e =>
          obtain ⟨hx | ⟨v, hx⟩, -⟩ := hce
          · intro o x lg nx s₁ hr
            exact (ctl_exitMain_none hsp hx o x lg nx s₁ hr).elim
          · obtain ⟨hptr, -, her, hsn⟩ := hP
            intro o x lg nx s₁ hr
            rw [ctl_exitRet hsp hx hat o x lg nx s₁ hr]
            refine ⟨fun g hg => hptr g (List.mem_cons_of_mem _ hg),
              fun v' fr st' _ hst => ?_, hsn⟩
            rw [her fr st' hst] at hx; cases hx
        | fn _ => exact hce.elim
      | call _ _ => exact hce.elim
      | ret _ _ => exact hce.elim
    | init _ => exact hce.elim
    | answer _ _ _ => exact hce.elim
    | sync _ _ _ => exact hce.elim
    | wait _ _ => exact hce.elim

end Keep

end LLVM2Lean.IR.ThreadWalk
