import LLVM2Lean.IR.Sound.Eh

/-!
# The environment's step: `EnvStepOk`

(docs: calls, "External calls are environment frames"; library functions, "Built-in C library
functions")

`envStep` keeps the frame invariant, given two per-definition leaves still assumed: the
built-in library functions (`LibcExecOk`, `Libc.exec`) and the whole frame step of an unknown
external function (`EnvActOk`, `EnvFrame.step`: its argument checks, `initializes` poisoning,
memory effects and their checks, action, result and `dead_on_return` poisoning). The C++
runtime's functions (`EhExecOk`, `Eh.exec`) are a third leaf, taken here as a hypothesis and proved
in `Sound/EhExec.lean` (`ehExecOk`). What is proved here is the dispatch around them: exit
processing (`exitStep`, `beginExit`), the built-ins' argument checks (`Libc.prelude`), their limits
(`withLimits`) and the checks of their results (`builtinResult`).
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR

variable {m : Module} {n : Nat}

section
variable [Who]

/-- **The built-in library functions** (`Libc.exec`): for a declaration `dc` of the module, on
arguments that fit it, no `illFormed`, the invariant kept, and a returned value of `dc`'s return
type. A module without declarations satisfies it (`LibcExecOk.of_decls_empty`). -/
def LibcExecOk (cfg : SemCfg) (m : Module) : Prop :=
  ∀ (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (args : List Val) (n : Nat),
    m.decls[e.decl]? = some dc → dc.builtin? = some f →
    Val.haveTys (args.take dc.ty.params.length) dc.ty.params = true →
    (dc.ty.varargs = true ∨ args.length = dc.ty.params.length) →
    Val.haveTys args e.argTys = true →
    ST (Inv m n) (Libc.exec cfg m f e dc args)
      (fun r s => (∀ v, r = .ret v → v.hasTy dc.ty.ret = true) ∧ Inv m n s)

/-- **The C++ runtime's functions** (`Eh.exec`): on arguments of the declaration's parameter
types, no `illFormed`, the invariant kept, a returned value of the return type, and an unwinding
payload `{ ptr, i32 }`. -/
def EhExecOk (m : Module) : Prop :=
  ∀ (f : Eh.Fn) (dc : Decl) (args : List Val) (n : Nat), Eh.Fn.ofDecl? dc = some f →
    Val.haveTys args dc.ty.params = true →
    ST (Inv m n) (Eh.exec f args)
      (fun r s => ((∀ v, r = .ok v → v.hasTy dc.ty.ret = true) ∧
        (∀ p, r = .error p → p.hasTy Ty.lpad = true)) ∧ Inv m n s)

/-- **The frame step of an unknown external function** (`EnvFrame.step`, the whole fall-through
branch of `envStep`: argument checks, `initializes` poisoning, memory effects and their checks,
action, result, `dead_on_return` poisoning) keeps the frame invariant, for a declaration of the
module. A module without declarations satisfies it (`EnvActOk.of_decls_empty`). -/
def EnvActOk (cfg : SemCfg) (m : Module) : Prop :=
  ∀ (g : Nat) (c : CallTarget) (dc : Decl) (e : EnvFrame), m.decls[e.decl]? = some dc →
    e.exit = none → EnvOk m c e →
    ST (Inv m g) (EnvFrame.step cfg m dc e) (StepOk m g c)

end

section
variable {w : Who}

theorem LibcExecOk.of_decls_empty {cfg : SemCfg} (h : m.decls.size = 0) : LibcExecOk cfg m :=
  fun _ e _ _ _ hd => absurd hd (by rw [Array.getElem?_eq_none (by omega)]; simp)

theorem EnvActOk.of_decls_empty {cfg : SemCfg} (h : m.decls.size = 0) : EnvActOk cfg m :=
  fun _ _ _ e hd => absurd hd (by rw [Array.getElem?_eq_none (by omega)]; simp)

/-! ## Argument checks, limits, results -/

/-- The parameter attribute at position `i` fits the argument there (declared parameter, or none
for an extra argument of a variadic call). -/
theorem paramAt_derefOnPtr {dc : Decl} (hdc : dc.derefOnPtrs = true) {i : Nat} {t : Ty}
    (ht : dc.ty.params[i]? = some t ∨ dc.ty.params.length ≤ i ∧ dc.paramAttrs.length ≤ i) :
    (IR.paramAt dc.paramAttrs i).derefOnPtr t = true := by
  unfold IR.paramAt
  cases ha : dc.paramAttrs[i]? with
  | none => rfl
  | some a =>
    rcases ht with ht | ⟨-, hl⟩
    · exact Decl.derefOnPtrs_param hdc ha ht
    · have := (List.getElem?_eq_some_iff.mp ha).1; omega

theorem ListRel.of_zipIdx {α β : Type} {S : α → β → Prop} :
    ∀ {xs : List α} {k : Nat} {ys : List β},
      ListRel (fun (p : α × Nat) b => S p.1 b) (xs.zipIdx k) ys → ListRel S xs ys
  | [], _, _, h => by cases h; exact .nil
  | x :: xs, k, ys, h => by
    rw [List.zipIdx_cons] at h
    cases h with
    | cons h1 h2 => exact .cons h1 (ListRel.of_zipIdx h2)

/-- `checkArgs` with a filter that keeps the dereferenceability attributes keeps the arguments'
types. -/
theorem ST.checkArgs {w : String} {f : ParamAttrs → ParamAttrs}
    (hf : ∀ a, (f a).derefBytes = a.derefBytes ∧ (f a).derefOrNull = a.derefOrNull ∧
      (f a).byval = a.byval)
    {ps : List ParamAttrs} {args : List Val} (hok : ∀ i v, args[i]? = some v →
      ∃ t, v.hasTy t = true ∧ (IR.paramAt ps i).derefOnPtr t = true) :
    ST (Inv m n) (IR.checkArgs w f ps args)
      (fun args' s => ListRel SameTy args args' ∧ Inv m n s) := by
  unfold IR.checkArgs
  refine (ST.mapM_list (Inv m n) (fun (p : Val × Nat) v' => SameTy p.1 v') fun p hp => ?_).post
    fun vs s ⟨hrel, h⟩ => ⟨?_, h⟩
  · obtain ⟨v, i⟩ := p
    have hi : args[i]? = some v := by
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
      rw [List.getElem?_zipIdx] at hj
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hj
      obtain ⟨v', hv', rfl, rfl⟩ := hj
      simpa using hv'
    obtain ⟨t, hvt, hd⟩ := hok i v hi
    refine ST.checkAttrs (t := t) ?_ hvt
    simp only [ParamAttrs.derefOnPtr, (hf _).1, (hf _).2.1, (hf _).2.2] at hd ⊢; exact hd
  · exact ListRel.of_zipIdx hrel

/-- The arguments of an environment frame fit the attributes `checkArgs` reads. -/
theorem argsOk_checkable (hm : m.wf = .ok ()) {e : EnvFrame}
    {dc : Decl} (hdc : m.decls[e.decl]? = some dc)
    (h1 : Val.haveTys (e.args.take dc.ty.params.length) dc.ty.params = true)
    (h2 : Val.haveTys e.args e.argTys = true) :
    ∀ i v, e.args[i]? = some v →
      ∃ t, v.hasTy t = true ∧ (IR.paramAt dc.paramAttrs i).derefOnPtr t = true := by
  intro i v hv
  have hder := derefOnPtrs_decl hm hdc
  have hlen := (Decl.wf_facts (Module.wf_decl hm hdc)).1
  by_cases hi : i < dc.ty.params.length
  · obtain ⟨t, ht⟩ : ∃ t, dc.ty.params[i]? = some t := ⟨_, List.getElem?_eq_getElem hi⟩
    have hvt := (Typing.haveTys_iff.mp h1).2 i v t (by rw [List.getElem?_take]; simp [hi, hv]) ht
    exact ⟨t, hvt, paramAt_derefOnPtr hder (Or.inl ht)⟩
  · obtain ⟨hl, hty⟩ := Typing.haveTys_iff.mp h2
    obtain ⟨t, ht⟩ : ∃ t, e.argTys[i]? = some t :=
      ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp hv).1; omega)⟩
    exact ⟨t, hty i v t hv ht, paramAt_derefOnPtr hder (Or.inr ⟨by omega, by omega⟩)⟩

theorem haveTys_of_sameTy {vs vs' : List Val} (h : ListRel SameTy vs vs') {ts : List Ty}
    (hv : Val.haveTys vs ts = true) : Val.haveTys vs' ts = true := SameTy.haveTys h hv

theorem _root_.LLVM2Lean.IR.ListRel.take {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β} (k : Nat), ListRel R as bs → ListRel R (as.take k) (bs.take k)
  | _, _, 0, _ => by simp; exact .nil
  | [], [], _ + 1, .nil => .nil
  | _ :: _, _ :: _, k + 1, .cons h hs => .cons h (hs.take k)

/-- `Libc.prelude`: the checked arguments keep the typing. -/
theorem ST.prelude (hm : m.wf = .ok ()) (f : Libc.Fn) {e : EnvFrame}
    {dc : Decl} (hdc : m.decls[e.decl]? = some dc)
    (h1 : Val.haveTys (e.args.take dc.ty.params.length) dc.ty.params = true)
    (h2 : Val.haveTys e.args e.argTys = true) :
    ST (Inv m n) (Libc.prelude f e dc) (fun args s =>
      Val.haveTys (args.take dc.ty.params.length) dc.ty.params = true ∧
      args.length = e.args.length ∧ Val.haveTys args e.argTys = true ∧ Inv m n s) := by
  unfold Libc.prelude
  refine (ST.checkArgs (f := Libc.builtinChecks) (fun _ => ⟨rfl, rfl, rfl⟩)
    (argsOk_checkable hm hdc h1 h2)).bind fun args => ?_
  refine ST.pure_pre fun hrel => ?_
  have hres : Val.haveTys (args.take dc.ty.params.length) dc.ty.params = true ∧
      args.length = e.args.length ∧ Val.haveTys args e.argTys = true :=
    ⟨haveTys_of_sameTy (hrel.take _) h1, hrel.length_eq.symm, haveTys_of_sameTy hrel h2⟩
  dsimp only
  repeat' (first
    | exact ST.ub_bind _
    | exact ST.unsupported_bind _
    | exact ST.throw (e := .unsupported _) trivial
    | exact ST.pure _ fun _ h => h
    | exact ST.pure _ fun _ h => ⟨hres.1, hres.2.1, hres.2.2, h⟩
    | refine (ST.forIn_unit _ fun x _ => ?_).bind fun _ => ?_
    | refine (ST.get.post fun _ _ h => h.2).bind fun _ => ?_
    | split)

theorem ST.exitLimits (b : Bool) : ST (Inv m n) (IR.exitLimits b) (fun _ s => Inv m n s) := by
  cases b
  · unfold IR.exitLimits
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (ST.actExit (P := Inv m n)).bind fun _ =>
      ST.modify (Q := fun _ s => Inv m n s) fun s hs => hs.setActs _
  · unfold IR.exitLimits
    simp only [↓reduceIte]
    exact ST.pure _ fun _ h => h

theorem ST.withLimits {α : Type} (e : EnvFrame) {x : M α} {R : α → Prop} {stays : α → Bool}
    (hx : ST (Inv m n) x (fun a s => R a ∧ Inv m n s)) :
    ST (Inv m n) (IR.withLimits e x stays) (fun a s => R a ∧ Inv m n s) := by
  unfold IR.withLimits
  refine ST.actMark.bind fun _ => ?_
  refine (ST.modify (Q := fun _ s => Inv m n s) fun s hs => hs.setActs _).bind fun _ => ?_
  refine hx.bind fun a => ?_
  refine ST.pure_pre fun ha => ?_
  exact (ST.exitLimits (stays a)).bind fun _ => ST.pure _ fun _ h => ⟨ha, h⟩

/-- A built-in's result keeps its type (its declaration's return attributes are checked in the
caller, `callResult`). -/
theorem ST.builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) {v : Val}
    (hv : v.hasTy dc.ty.ret = true) :
    ST (Inv m n) (IR.builtinResult e dc args v) (fun v' s => v'.hasTy dc.ty.ret = true ∧ Inv m n s) := by
  unfold IR.builtinResult
  dsimp only
  split
  · exact ST.ub_bind _
  exact (ST.exitParams _ _ _ _ _).bind fun _ => ST.pure _ fun _ h => ⟨hv, h⟩

/-! ## Exit processing -/

theorem ST.beginExit {g : Nat} {c : CallTarget} {e : EnvFrame} (hc : c.code = .decl e.decl)
    (hargs : EnvFrame.ArgsOk m e) (st : BitVec 32) :
    ST (Inv m g) (IR.beginExit e (.status st)) (StepOk m g c) := by
  unfold IR.beginExit
  refine ST.get.bind fun s₁ => ?_
  refine ST.intro fun s₀ ⟨h₁, hs₀⟩ => ?_
  subst h₁
  dsimp only
  split
  · exact ST.ub_bind _
  split
  · exact ST.ub_bind _
  refine (ST.modify (Q := fun _ s => Inv m g s) fun s hs => ?_).bind fun _ =>
    ST.actMark.bind fun _ =>
    (ST.modify (Q := fun _ s => Inv m g s) fun s hs => hs.setActs _).bind fun _ =>
    ST.pure _ fun _ h => ⟨⟨hc, Or.inr ⟨st, rfl⟩, hargs⟩, h⟩
  subst hs
  exact ⟨hs₀.ok.setAtexit fun hd h => hs₀.ok.handlers hd h, hs₀.frames⟩

/-- The handler a frame in exit processing calls back takes a pointer argument. -/
theorem handler_argsOk {code : Code} (hcode : code.ty? m = some handlerTy) {obj : Val}
    (hobj : obj.hasTy .ptr = true) :
    CallTarget.ArgsOk m { code, args := [obj], argTys := [.ptr] } := by
  cases code with
  | fn f =>
    simp only [Code.ty?, Option.map_eq_some_iff] at hcode
    obtain ⟨fn, hf, hty⟩ := hcode
    exact ⟨fn, hf, by simp [hty, handlerTy, Val.haveTys, hobj], Or.inr (by simp [hty, handlerTy])⟩
  | decl d =>
    simp only [Code.ty?, Option.map_eq_some_iff] at hcode
    obtain ⟨dc, hd, hty⟩ := hcode
    exact ⟨dc, hd, by simp [hty, handlerTy, Val.haveTys, hobj], Or.inr (by simp [hty, handlerTy]),
      by simp [Val.haveTys, hobj]⟩
  | block => simp [Code.ty?] at hcode

/-- **Exit processing** (`exitStep`) from an invariant state at depth `g`, for any postcondition
`Q` that holds of the run's end (`.ret v`, when the frame ends as `.ret v`) and of a call of an exit
handler with arguments that fit it, suspending `e`. The start frame before the entry function
returned (`EnvExit.main`) is excluded. -/
theorem ST.exitStep_of {g : Nat} {e : EnvFrame} {how : EnvExit} (hmain : how ≠ .main)
    {Q : StepRes → St → Prop}
    (hret : ∀ v s, how = .ret v → Inv m g s → Q (.inr (.inl (.ret v))) s)
    (hcall : ∀ c' s, c'.ArgsOk m → Inv m g s → Q (.inr (.inr (c', .env e))) s) :
    ST (Inv m g) (IR.exitStep m e how) Q := by
  unfold IR.exitStep
  refine ST.get.bind fun s₁ => ?_
  refine ST.intro fun s₀ ⟨h₁, hs₀⟩ => ?_
  subst h₁
  dsimp only
  split
  · exact absurd rfl hmain
  · rename_i v _
    exact ST.pure _ fun s h => hret v s rfl (h ▸ hs₀)
  · exact ST.throw (e := .exit _) trivial
  · rename_i dtor obj rest hh _
    have hmem : (dtor, obj) ∈ s₁.atexit.handlers := by rw [hh]; exact List.mem_cons_self ..
    obtain ⟨⟨q, hq⟩, hobj⟩ := hs₀.ok.handlers _ hmem
    simp only at hq hobj
    subst hq
    refine (ST.modify (Q := fun _ s => Inv m g s) fun s hs => ?_).bind fun _ => ?_
    · subst hs
      refine ⟨hs₀.ok.setAtexit fun hd h => hs₀.ok.handlers hd ?_, hs₀.frames⟩
      rw [hh]; exact List.mem_cons_of_mem _ h
    rw [Val.asPtr_ptr, pure_bind]
    split
    · refine ST.getAddrs.bind fun L => ST.intro fun s₂ ⟨hL, hs₂⟩ => ?_
      split
      · rename_i code hcode
        rw [pure_bind]
        have hvalid : Code.Valid m code := codeAt_valid hs₂.ok (hL ▸ hcode)
        refine ((ST.codeTy hvalid).pre fun s h => h ▸ hs₂).bind fun t => ST.pure_pre fun ht => ?_
        by_cases hty : (t == handlerTy) = true
        · have hc' : code.ty? m = some handlerTy := by rw [ht]; simp at hty; rw [hty]
          have fin : ST (Inv m g)
              (Pure.pure (Sum.inr (Sum.inr (⟨code, [obj], [Ty.ptr], {}⟩, CallFrame.env e))) : M StepRes)
              Q :=
            ST.pure _ fun s h => hcall _ s (handler_argsOk hc' hobj) h
          simp only [hty, ↓reduceIte]
          -- A handler that may return twice is `unsupported` (`Code.returnsTwice`).
          split
          · exact ST.unsupported_bind _
          rename_i _hrt
          split
          · rename_i f
            have hf : m.funcs[f]? = some m.funcs[f] := Array.getElem?_eq_getElem hvalid
            rw [Module.func?_eq hf, pure_bind]
            repeat' (first | exact fin | exact ST.ub_bind _ | exact ST.unsupported_bind _ |
              exact fin.pre fun _ h => h.2 | (refine ST.get.bind fun _ => ?_) | split)
          · exact fin
        · simp only [hty]
          exact ST.unsupported_bind _
      · exact ST.ub_bind _
    · refine ST.throw_bind ?_
      unfold handlerRefusal; split
      · split <;> trivial
      · trivial

/-- Exit processing begun by `exit` in a call's environment frame keeps the frame invariant. -/
theorem ST.exitStep {g : Nat} {c : CallTarget} {e : EnvFrame} (hc : c.code = .decl e.decl)
    (hns : e.NotStart) (hargs : EnvFrame.ArgsOk m e) {how : EnvExit} (hhow : e.exit = some how) :
    ST (Inv m g) (IR.exitStep m e how) (StepOk m g c) := by
  have hst : ∃ st, how = .status st := by
    rcases hns with h | ⟨st, h⟩
    · rw [h] at hhow; cases hhow
    · rw [h] at hhow; cases hhow; exact ⟨st, rfl⟩
  obtain ⟨st, rfl⟩ := hst
  exact ST.exitStep_of (by simp) (fun _ _ h => by cases h)
    fun c' s hc' h => ⟨⟨hc, hns, hargs⟩, h, hc'⟩

/-! ## The environment's step -/

/-- The live activations' judgement of a free (`checkFree`): UB, `unsupported` or nothing, the
state unchanged. -/
theorem ST.checkFree {P : St → Prop} (b : BlockId) (via : Option Ptr) (fam : Option Fam) :
    ST P (IR.checkFree b via fam) (fun _ s => P s) := by
  unfold IR.checkFree
  refine ST.get.bind fun _ => ?_
  split
  · split
    · exact ST.pure _ fun _ h => h.2
    · split
      · exact ST.unsupported _
      · exact ST.ub _
  · exact ST.pure _ fun _ h => h.2

theorem ehFn_not_varargs {dc : Decl} {f : Eh.Fn} (h : Eh.Fn.ofDecl? dc = some f) :
    dc.ty.varargs = Bool.false := by
  simp only [Eh.Fn.ofDecl?, Option.filter_eq_some_iff, beq_iff_eq] at h
  rw [← h.2]; cases f <;> rfl

/-- **`envStep` keeps the frame invariant** (`EnvStepOk`), from the three leaves. -/
theorem envStepOk {cfg : SemCfg} (hm : m.wf = .ok ())
    (hL : LibcExecOk cfg m) (hEh : EhExecOk m) (hA : EnvActOk cfg m) : EnvStepOk cfg m := by
  intro g c e
  refine ST.intro fun s₀ ⟨⟨hc, hns, hargs⟩, hs₀⟩ => ?_
  obtain ⟨dc, hdc, h1, h2, h3⟩ := hargs
  have hret : ∀ v, v.hasTy dc.ty.ret = true → c.RetOk m (.ret v) := fun v hv t ht => by
    rw [hc] at ht; simp [Code.ty?, hdc] at ht; subst ht; exact hv
  unfold IR.envStep
  split
  · rename_i how hhow
    exact (ST.exitStep hc hns ⟨dc, hdc, h1, h2, h3⟩ hhow).pre fun s h => h ▸ hs₀
  rename_i hnone
  have hexit : e.exit = none := by
    cases h : e.exit with
    | none => rfl
    | some how => exact absurd h (hnone how)
  rw [Module.decl?_eq hdc, pure_bind]
  dsimp only
  split
  · rename_i f hf
    split
    · -- A call that never returns steps silently.
      exact ST.pure _ fun s h => ⟨⟨hc, hns, ⟨dc, hdc, h1, h2, h3⟩⟩, h ▸ hs₀⟩
    refine ((ST.prelude hm f hdc h1 h3).pre fun s h => h ▸ hs₀).bind fun args => ?_
    refine ST.intro fun s₁ ⟨ha1, ha2, ha3, hs₁⟩ => ?_
    split
    · -- The module replaces what the default form calls or may be handed: the deallocation's
      -- decided UB (`nofree`, the activations' rules, `noreturn`), then `unsupported`.
      repeat' (first
        | exact ST.ub_bind _
        | exact ST.unsupported_bind _
        | exact ST.ub _
        | exact ST.unsupported _
        | refine (ST.checkFree (P := fun s => s = s₁) _ _ _).bind fun _ => ?_
        | split)
    have hlen : dc.ty.varargs = true ∨ args.length = dc.ty.params.length := by
      rcases h2 with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [ha2, h])
    refine (ST.get (P := fun s => s = s₁)).bind fun st => ?_
    refine (ST.pre (P' := fun s => st = s ∧ s = s₁)
      (ST.withLimits e (hL f e dc args g hdc hf ha1 hlen ha3)) fun s h => h.2 ▸ hs₁).bind
      fun r => ST.intro fun s₂ ⟨hr, hs₂⟩ => ?_
    -- The call's `unsupported` answers (`Libc.pending`), raised after its decided UB.
    cases r with
    | ret v =>
      refine ((ST.builtinResult e dc args (hr v rfl)).pre fun s h => h ▸ hs₂).bind fun v' => ?_
      try dsimp only
      split
      · exact ST.unsupported_bind _
      · simp only [pure_bind]
        exact ST.pure _ fun s ⟨hv', h⟩ => ⟨h, hret v' hv'⟩
    | exit st' =>
      try dsimp only
      split
      · exact ST.unsupported_bind _
      · simp only [pure_bind]
        exact (ST.beginExit hc ⟨dc, hdc, h1, h2, h3⟩ st').pre fun s h => h ▸ hs₂
    | trap =>
      try dsimp only
      split
      · exact ST.unsupported_bind _
      · simp only [pure_bind]
        exact ST.throw trivial
    | hang =>
      try dsimp only
      split
      · exact ST.unsupported_bind _
      · simp only [pure_bind]
        exact ST.pure _ fun s h => ⟨⟨hc, hns, ⟨dc, hdc, h1, h2, h3⟩⟩, h ▸ hs₂⟩
    | next c =>
      try dsimp only
      split
      · exact ST.unsupported_bind _
      · simp only [pure_bind]
        exact ST.pure _ fun s h => ⟨⟨hc, hns, ⟨dc, hdc, h1, h2, h3⟩⟩, h ▸ hs₂⟩
  split
  · rename_i f hf
    have hl : e.args.length = dc.ty.params.length := by
      rcases h2 with h | h
      · rw [ehFn_not_varargs hf] at h; cases h
      · exact h
    have hall : Val.haveTys e.args dc.ty.params = true := by
      rwa [← hl, List.take_length] at h1
    refine ((ST.checkArgs (f := Libc.builtinChecks) (fun _ => ⟨rfl, rfl, rfl⟩)
      (argsOk_checkable hm hdc h1 h3)).pre fun s h => h ▸ hs₀).bind fun args => ?_
    refine ST.intro fun s₁ ⟨hrel, hs₁⟩ => ?_
    -- The runtime's effects (`Eh.Fn.effects`): UB, then the state read for the later answers.
    try dsimp only
    split
    rotate_left
    · exact ST.ub_bind _
    refine (ST.get (P := fun s => s = s₁)).bind fun st => ?_
    refine ST.bind (R := fun _ s => s = s₁) ?_ fun _ => ?_
    · refine ST.pre (P := fun s => s = s₁) ?_ fun s (h : st = s ∧ s = s₁) => h.2
      split
      · exact ST.ub _
      · exact ST.pure _ fun s h => h
    refine (ST.pre (P' := fun s => s = s₁)
      (ST.withLimits e (hEh f dc args g hf (haveTys_of_sameTy hrel hall))) fun s h => h ▸ hs₁).bind
      fun r => ST.intro fun s₂ ⟨hr, hs₂⟩ => ?_
    -- The call's `unsupported` answers (`Libc.runtimePending`), raised after its decided UB.
    cases r with
    | ok v =>
      refine ((ST.builtinResult e dc args (hr.1 v rfl)).pre fun s h => h ▸ hs₂).bind fun v' => ?_
      try dsimp only
      split
      · exact ST.unsupported_bind _
      · simp only [pure_bind]
        exact ST.pure _ fun s ⟨hv', h⟩ => ⟨h, hret v' hv'⟩
    | error p =>
      try dsimp only
      split
      · exact ST.ub_bind _
      refine ((ST.exitParams _ _ _ _ _).pre fun s h => h ▸ hs₂).bind fun _ => ?_
      split
      · exact ST.unsupported_bind _
      · simp only [pure_bind]
        exact ST.pure _ fun s h => ⟨h, hr.2 p rfl⟩
  · exact (hA g c dc e hdc hexit ⟨hc, hns, dc, hdc, h1, h2, h3⟩).pre fun s h => h ▸ hs₀

end

end LLVM2Lean.IR.Sound
