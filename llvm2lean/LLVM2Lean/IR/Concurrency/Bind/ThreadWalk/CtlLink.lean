import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Ctl
import LLVM2Lean.IR.Concurrency.Bind.GuessFrame

/-!
# What a step keeps of the address table, and the arguments `pthread_create` reads

The frame facts: the steps that touch only the non-heap state (`Fixes StG.nonHeap`) keep the
address table. `pthread_create`'s start routine is the code the address table gives at the call's
third argument, and the child's argument is the fourth as checked against the declaration's
parameter attributes (`ctl_create_args`). The set-up's allocations of the globals' blocks
(`AllocPost`), which `ThreadWalk/CtlInit.lean` reads.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

set_option linter.unusedSectionVars false

namespace LLVM2Lean.IR.ThreadWalk

local macro "rets_steps" : tactic => `(tactic| repeat' (first
  | exact Rets.throw _
  | refine Rets.bind fun _ => ?_
  | refine Rets.pure ?_
  | split
  | dsimp only))

local macro "fx_leaf" : tactic => `(tactic| first
  | exact fixes_ub _ | exact fixes_unsupported _ | exact LHeapFrame.access _ _
  | exact Fixes.throw' _ | exact fixes_chooseInt)

/-! ## Frame facts: what keeps the address table -/

theorem HT.and' {ε σ E α : Type} {P : σ → Prop} {x : SemM ε σ E α} {Q R : α → σ → Prop}
    (h1 : HT P x Q) (h2 : HT P x R) : HT P x fun a s => Q a s ∧ R a s :=
  fun o s l a s₁ hp hr => ⟨h1 o s l a s₁ hp hr, h2 o s l a s₁ hp hr⟩

section Fx
variable {pick : Pick} [Who]

theorem ht_fix {α : Type} {x : MG (GMem pick) α} (h : Fixes StG.nonHeap x) (A : Addrs) :
    HT (fun s : StG (GMem pick) => s.addrs = A) x (fun _ s => s.addrs = A) := by
  intro o s l a s₁ hp hr
  unfold Fixes at h
  have h1 := congrArg (fun t : StG Unit => t.addrs) (h o s l (.ok a) s₁ hr)
  exact h1.trans hp

theorem fixes_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    Fixes StG.nonHeap (checkDerefBytes (H := GMem pick) what attr p n) := by
  unfold checkDerefBytes; fixes_steps; all_goals fx_leaf

theorem fixes_applyLeaf (md : ValMd) (v : Val) :
    Fixes StG.nonHeap (md.applyLeaf (H := GMem pick) v) := by
  unfold ValMd.applyLeaf; fixes_steps
  all_goals (try unfold PPtr.fixedR); all_goals (try fixes_steps); all_goals fx_leaf

theorem fixes_applyPoison (md : ValMd) (v : Val) :
    Fixes StG.nonHeap (md.applyPoison (H := GMem pick) v) := by
  unfold ValMd.applyPoison; fixes_steps
  all_goals exact fixes_applyLeaf _ _

theorem fixes_resolveR (p : PPtr) (n al : Nat) (call : Bool) :
    Fixes StG.nonHeap (p.resolveR (H := GMem pick) n al call) := by
  unfold PPtr.resolveR; fixes_steps; all_goals fx_leaf

theorem fixes_resolveP (p : PPtr) (n : Nat) (call : Bool) :
    Fixes StG.nonHeap (p.resolveP (H := GMem pick) n call) := by
  unfold PPtr.resolveP; fixes_steps; all_goals exact fixes_resolveR _ _ _ _

set_option maxHeartbeats 1000000 in
theorem fixes_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    Fixes StG.nonHeap (checkAttrs (H := GMem pick) what a v) := by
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

theorem fixes_threadPrelude (f : ThreadFn) (e : EnvFrame) (dc : Decl) :
    Fixes StG.nonHeap (threadPrelude (H := GMem pick) f e dc) := by
  unfold threadPrelude checkArgs; fixes_steps
  all_goals first | fx_leaf | exact fixes_checkAttrs _ _ _

theorem fixes_startCode (m : Module) (start : Val) :
    Fixes StG.nonHeap (startCode (H := GMem pick) m start) := by
  unfold startCode Val.asPtr; fixes_steps; all_goals fx_leaf

theorem fixes_startPending (m : Module) (code : Code) :
    Fixes StG.nonHeap (startPending (H := GMem pick) m code) := by
  unfold startPending Module.func?; fixes_steps; all_goals fx_leaf

/-- A throw before the rest of a block: the rest never runs. -/
theorem fixes_throw_bind {α β : Type} (x : Outcome) (f : α → MG (GMem pick) β) :
    Fixes StG.nonHeap (throw x >>= f : MG (GMem pick) β) := by
  have h : (throw x >>= f : MG (GMem pick) β) = throw x :=
    SemM.ext fun o s => by
      rw [SemM.run_bind, SemM.run_throw, SemM.run_throw]
      exact pure_bind _ _
  rw [h]; exact Fixes.throw' _

theorem fixes_ub_bind {α β : Type} (why : String) (f : α → MG (GMem pick) β) :
    Fixes StG.nonHeap (ub why >>= f : MG (GMem pick) β) := fixes_throw_bind _ f

theorem fixes_unsupported_bind {α β : Type} (why : String) (f : α → MG (GMem pick) β) :
    Fixes StG.nonHeap (unsupported why >>= f : MG (GMem pick) β) := fixes_throw_bind _ f

/-- The UB and `unsupported` answers end the walk (`fixes_ub_bind`): the rest of the block after
each of them, a `do` block's join point, is walked once, not once per branch. -/
theorem fixes_createChecks (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) (an : Bool)
    (start : Val) : Fixes StG.nonHeap (createChecks (H := GMem pick) m e dc args an start) := by
  unfold createChecks
  repeat' (first
    | with_reducible exact fixes_ub_bind _ _
    | with_reducible exact fixes_unsupported_bind _ _
    | with_reducible refine Fixes.bind ?_ fun _ => ?_
    | with_reducible refine Fixes.ite' (fun _ => ?_) (fun _ => ?_)
    | fixes_leaf
    | with_reducible exact fixes_startCode _ _
    | with_reducible exact fixes_startPending _ _
    | split)

theorem fixes_createFailChecks (e : EnvFrame) (dc : Decl) (args : List Val) (an : Bool) :
    Fixes StG.nonHeap (createFailChecks (H := GMem pick) e dc args an) := by
  unfold createFailChecks; fixes_steps; all_goals fx_leaf

/-- The steps that keep the address table keep a thread without an `errno` object so. -/
theorem ht_fixE {α : Type} {x : MG (GMem pick) α} (h : Fixes StG.nonHeap x) :
    HT (fun s : StG (GMem pick) => s.addrs.errno = none) x (fun _ s => s.addrs.errno = none) := by
  intro o s l a s₁ hp hr
  rw [ht_fix h s.addrs o s l a s₁ rfl hr]
  exact hp

/-- `pthread_create`'s look at the single-thread flag writes only the heap and the counters. -/
theorem fixes_singleFirst (m : Module) : Fixes StG.nonHeap (singleFirst? (H := GMem pick) m) := by
  unfold singleFirst? Val.asInt; fixes_steps; all_goals fx_leaf

/-- **Clearing the single-thread flag keeps the address table** on every run: its activation's
entry and exit (`withLimits`) and its store write only the heap, the counters and the activations. -/
theorem fixes_singleClear_addrs (e : EnvFrame) (dc : Decl) (p : Ptr) :
    Fixes (fun s : StG (GMem pick) => s.addrs) (singleClear (H := GMem pick) e dc p) := by
  have hc : ∀ {α : Type} {x : MG (GMem pick) α}, Fixes StG.nonHeap x →
      Fixes (fun s : StG (GMem pick) => s.addrs) x := fun h => h.comp fun t => t.addrs
  unfold singleClear withLimits exitLimits storeArg Val.asPtr checkEffect checkForeign
  repeat' (first
    | with_reducible refine Fixes.bind ?_ fun _ => ?_
    | with_reducible refine Fixes.map ?_
    | ((with_reducible refine Fixes.modify' ?_); intro _; rfl)
    | with_reducible refine Fixes.ite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.dite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible exact Fixes.pure' _
    | with_reducible exact Fixes.get'
    | with_reducible exact Fixes.throw' _
    | with_reducible exact Fixes.throwThe' _
    | exact hc (fixes_ub _)
    | exact hc (fixes_unsupported _)
    | exact hc (LHeapFrame.access _ _)
    | split
    | fixes_unfold)

/-- **`pthread_create`'s step as a triple that keeps the address table** (`ht_threadCall_create`,
from a state `P` admits only with `s₀`'s table): the look at the single-thread flag, its clearing,
after which the step runs again from its frame, and the checks keep the table, so a success's
child starts at `childCtl s₀`. The facts `R` of the checked arguments do not depend on the state. -/
theorem ht_threadCall_createA {m : Module} {t : Tid} {e : EnvFrame} {dc : Decl}
    {st : List CallFrame} {s₀ : StG (GMem pick)} {P : StG (GMem pick) → Prop}
    {R : List Val → Prop} {Q : NxC pick → StG (GMem pick) → Prop}
    (hP : ∀ s, P s → s.addrs = s₀.addrs)
    (hpre : HT P (threadPrelude (H := GMem pick) .create e dc) fun args _ => R args)
    (hsc : ∀ args s, R args → s.addrs = s₀.addrs → Q (.cont (.mach (.exec (.env e) st))) s)
    (hfail : ∀ args s, R args → s.addrs = s₀.addrs →
      Q (.cont (.answer .failed { e with args, started := true } st)) s)
    (hok : ∀ a0 a1 a2 a3 an, HT (fun s => R [a0, a1, a2, a3] ∧ s.addrs = s₀.addrs)
      (createChecks (H := GMem pick) m { e with args := [a0, a1, a2, a3], started := true } dc
        [a0, a1, a2, a3] an a2)
      fun code s => s.addrs = s₀.addrs →
        Q (.spawn (childCtl s₀ { code, args := [a3], argTys := [.ptr] })
          (StG.child { s with spawned := true })
          fun n => .answer (.created n) { e with args := [a0, a1, a2, a3], started := true } st)
        { s with spawned := true }) :
    HT P (threadCall (H := GMem pick) m t .create dc e st) Q := by
  have hA : ∀ {α : Type} {x : MG (GMem pick) α}, Fixes StG.nonHeap x →
      HT (fun s : StG (GMem pick) => s.addrs = s₀.addrs) x (fun _ s => s.addrs = s₀.addrs) :=
    fun h => ht_fix h s₀.addrs
  refine ht_threadCall_create (R := fun args s => R args ∧ s.addrs = s₀.addrs)
    (S := fun args _ s => R args ∧ s.addrs = s₀.addrs)
    (C := fun args s => R args ∧ s.addrs = s₀.addrs)
    (fun o s l a s₁ hp hr => ⟨hpre o s l a s₁ hp hr,
      hA (fixes_threadPrelude _ _ _) o s l a s₁ (hP s hp) hr⟩)
    (fun _ o s l a s₁ hp hr => ⟨hp.1, hA (fixes_singleFirst _) o s l a s₁ hp.2 hr⟩)
    (fun args _ _ _ _ _ s₁ hp hr =>
      hsc args s₁ hp.1 ((Fixes.run (fixes_singleClear_addrs _ _ _) hr).trans hp.2))
    (fun _ o s l a s₁ hp hr => ⟨hp.1, hA fixes_chooseInt o s l a s₁ hp.2 hr⟩)
    (fun args _ o s l a s₁ hp hr =>
      hfail args s₁ hp.1 (hA (fixes_createFailChecks _ _ _ _) o s l a s₁ hp.2 hr))
    fun a0 a1 a2 a3 an o s l code s₁ hp hr => ?_
  have he : s₁.addrs = s₀.addrs := hA (fixes_createChecks _ _ _ _ _ _) o s l code s₁ hp.2 hr
  have h := hok a0 a1 a2 a3 an o s l code s₁ hp hr he
  unfold childCtl at h
  rw [← he] at h
  exact h

end Fx

/-! ## The arguments `pthread_create` reads -/

/-- **A checked argument against its value** (`checkAttrs`): a pointer stays itself or becomes
poison; a checked pointer comes from a pointer. -/
def ArgRel (v a : Val) : Prop :=
  (∀ p, v = .ptr p → a = .ptr p ∨ a = .ptr .poison) ∧
    (∀ p', a = .ptr p' → ∃ p, v = .ptr p ∧ (p' = p ∨ p' = .poison))

/-- Two lists related elementwise. -/
def LRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ LRel R as bs
  | _, _ => False

section Args
variable {pick : Pick} [Who]

theorem rets_applyLeaf_ptr (md : ValMd) (p : PPtr) :
    Rets (fun a => a = .ptr p ∨ a = .ptr .poison) (md.applyLeaf (H := GMem pick) (.ptr p)) := by
  unfold ValMd.applyLeaf
  rets_steps
  all_goals first | exact .inl rfl | exact .inr rfl

theorem rets_applyPoison_np (md : ValMd) (v : Val) (hv : ∀ p, v ≠ .ptr p) :
    Rets (fun a => ∀ p, a ≠ .ptr p) (md.applyPoison (H := GMem pick) v) := by
  unfold ValMd.applyPoison
  split
  · exact Rets.bind fun _ => Rets.pure fun p h => by cases h
  · unfold ValMd.applyLeaf
    split
    · rets_steps
      all_goals (intro p h; cases h)
    · exact absurd rfl (hv _)
    · exact Rets.pure hv

theorem noFPClassLeaf_np (f : FTy) (mk : BitVec 10) (v : Val) (hv : ∀ p, v ≠ .ptr p) :
    ∀ p, noFPClassLeaf f mk v ≠ .ptr p := by
  intro p h
  unfold noFPClassLeaf at h
  split at h
  · split at h
    · split at h <;> cases h
    · cases h
  · exact hv p h

theorem noFPClass_np (o : Option (FTy × BitVec 10)) (v : Val) (hv : ∀ p, v ≠ .ptr p) :
    ∀ p, Val.noFPClass o v ≠ .ptr p := by
  intro p h
  unfold Val.noFPClass at h
  split at h
  · exact hv p h
  · cases h
  · exact noFPClassLeaf_np _ _ _ hv p h

theorem poisonInts_np (v : Val) (hv : ∀ p, v ≠ .ptr p) : ∀ p, v.poisonInts ≠ .ptr p := by
  intro p h
  cases v <;> simp_all [Val.poisonInts]

theorem rets_applyPoison_ptr (md : ValMd) (p : PPtr) :
    Rets (ArgRel (.ptr p)) (md.applyPoison (H := GMem pick) (.ptr p)) := by
  unfold ValMd.applyPoison
  refine rets_mono (rets_applyLeaf_ptr md p) fun a' ha' => ⟨fun q hq => by cases hq; exact ha', ?_⟩
  intro q hq
  refine ⟨p, rfl, ?_⟩
  rcases ha' with h | h <;> rw [h] at hq <;> cases hq
  · exact .inl rfl
  · exact .inr rfl

set_option maxHeartbeats 2000000 in
theorem rets_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    Rets (ArgRel v) (checkAttrs (H := GMem pick) what a v) := by
  have hApp : ∀ md : ValMd, Rets (ArgRel v)
      (md.applyPoison (H := GMem pick) (Val.noFPClass a.nofpclass
        (if a.rangeEmpty = true then v.poisonInts else v))) := by
    intro md
    by_cases hv : ∃ p, v = .ptr p
    · obtain ⟨p, rfl⟩ := hv
      have h0 : (Val.noFPClass a.nofpclass
          (if a.rangeEmpty = true then (Val.ptr p).poisonInts else Val.ptr p)) = .ptr p := by
        split <;> simp [Val.poisonInts]
      rw [h0]
      exact rets_applyPoison_ptr md p
    · have hv' : ∀ p, v ≠ .ptr p := fun p h => hv ⟨p, h⟩
      refine rets_mono (rets_applyPoison_np _ _ (noFPClass_np _ _ ?_)) fun a' ha' =>
        ⟨fun q hq => absurd hq (hv' q), fun q hq => absurd hq (ha' q)⟩
      split
      · exact poisonInts_np v hv'
      · exact hv'
  unfold checkAttrs
  repeat' (first
    | exact Rets.throw _
    | refine Rets.bind_of (hApp _) fun a' ha' =>
        rets_mono (P := fun r => r = a') ?_ fun r hr => hr ▸ ha'
    | refine Rets.bind fun _ => ?_
    | refine Rets.pure ?_
    | rfl
    | dsimp only
    | split)

theorem rets_mapM' {ε σ E α β : Type} {f : α → SemM ε σ E β} {R : α → β → Prop}
    (h : ∀ a, Rets (R a) (f a)) : ∀ l : List α, Rets (LRel R l) (l.mapM f)
  | [] => by simp only [List.mapM_nil]; exact Rets.pure trivial
  | a :: l => by
      simp only [List.mapM_cons]
      exact Rets.bind_of (h a) fun b hb => Rets.bind_of (rets_mapM' h l) fun bs hbs =>
        Rets.pure ⟨hb, hbs⟩

theorem lrel_zipIdx {R : Val → Val → Prop} :
    ∀ (l : List Val) (n : Nat) (bs : List Val),
      LRel (fun x a => R x.1 a) (l.zipIdx n) bs → LRel R l bs
  | [], _, [], _ => trivial
  | [], _, _ :: _, h => h.elim
  | v :: l, n, [], h => by rw [List.zipIdx_cons] at h; exact h.elim
  | v :: l, n, b :: bs, h => by
      rw [List.zipIdx_cons] at h
      exact ⟨h.1, lrel_zipIdx l (n + 1) bs h.2⟩

theorem rets_threadPrelude (f : ThreadFn) (e : EnvFrame) (dc : Decl) :
    Rets (LRel ArgRel e.args) (threadPrelude (H := GMem pick) f e dc) := by
  unfold threadPrelude checkArgs
  refine Rets.bind_of (rets_mapM' (R := fun x a => ArgRel x.1 a) (fun x => ?_) _) fun args h => ?_
  · obtain ⟨v, j⟩ := x
    exact rets_checkAttrs _ _ _
  · have h' : LRel ArgRel e.args args := lrel_zipIdx _ _ _ h
    rets_steps
    all_goals exact h'

end Args

section Create
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)} {st : List CallFrame}

/-- **The bridge with an invariant on the step's start state** (`stepCtl_of` with a
precondition every start state `(Pg pick m).L.set x st₀` meets). -/
theorem stepCtl_of_inv {c : TCtlG (GMem pick)} {Q : NxC pick → StG (GMem pick) → Prop}
    (hsp : m.spawns = true) (I : StG (GMem pick) → Prop) (hI : ∀ x, I ((Pg pick m).L.set x st₀))
    (h : HT I (haveI : Who := Who.ofTid i; tstepT (H := GMem pick) {} m i c) Q) :
    StepCtl pick m i c st₀ Q := by
  intro o x l nx s₁ hr
  rw [pg_step hsp] at hr
  letI : Who := Who.ofTid i
  exact HT.bind h (fun a => ht_raiseDeferred (pick := pick) a) o _ l nx s₁ (hI x) hr

/-- **`pthread_create`** at its environment frame, from the frame the call started (`threadCall`:
its arguments `args` checked, `started` set): the answer `failed`, or a spawn of a thread at the
call of the code its start pointer names in the address table the step leaves (`startCode`), with
its argument, the parent answered `created`; the child starts at `childCtl` (its own `errno`
object's set-up first where the parent has one). Or, where the module has
`__libc_single_threaded` and the thread has spawned none, the flag cleared (`singleClear`) and
the step to run again from the unstarted frame. -/
theorem ctl_create {e : EnvFrame} {dc : Decl} (hsp : m.spawns = true)
    (hf : threadCallAt? m (.exec (.env e) st) = some (.create, dc, e, st)) :
    StepCtl pick m i (.mach (.exec (.env e) st)) st₀ fun nx s₁ =>
      nx = .cont (.mach (.exec (.env e) st)) ∨ ∃ args : List Val,
      nx = .cont (.answer .failed { e with args, started := true } st) ∨
      ∃ code arg s₀ q, args[2]? = some (.ptr (.val q)) ∧ s₁.addrs.codeAt q = some code ∧
        args[3]? = some arg ∧
        nx = .spawn (childCtl st₀ { code, args := [arg], argTys := [.ptr] }) s₀
          (fun n => .answer (.created n) { e with args, started := true } st) := by
  refine stepCtl_of_inv hsp (fun s => s.addrs = st₀.addrs) (fun _ => rfl) ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine HT.bind HT.modify' fun _ => ?_
  refine HT.pre (P' := fun s => s.addrs = st₀.addrs) ?_ fun s ⟨s0, h, hs⟩ => hs ▸ h
  dsimp only
  rw [hf]
  dsimp only
  refine ht_threadCall_createA (s₀ := st₀) (R := fun _ => True) (fun _ h => h) HT.any
    (fun _ _ _ _ => .inl rfl) (fun args _ _ _ => .inr ⟨args, .inl rfl⟩)
    fun a0 a1 a2 a3 _ o s l code s₁ _ hr _ => ?_
  obtain ⟨q, hq, hc⟩ := createChecks_ht m _ dc _ _ a2 o s l code s₁ trivial hr
  exact .inr ⟨[a0, a1, a2, a3], .inr ⟨code, a3, _, q, by simp [hq], hc, rfl, rfl⟩⟩

/-- **`pthread_create`'s start routine is the code at its third argument** (`ctl_create_args`): the
step keeps the address table, and a spawned child calls the code the
address table gives at the call's third argument, `e.args[2]`, with the call's fourth argument
`a = e.args[3]` as checked against the declaration's parameter attributes (`threadPrelude`): `a`
itself, or poison where a pointer's block has no fixed address or the declaration's
`nonnull`/`align` rejects it (`ValMd.applyLeaf`). -/
theorem ctl_create_args {e : EnvFrame} {dc : Decl} (hsp : m.spawns = true)
    (hf : threadCallAt? m (.exec (.env e) st) = some (.create, dc, e, st)) :
    StepCtl pick m i (.mach (.exec (.env e) st)) st₀ fun nx s₁ => s₁.addrs = st₀.addrs ∧
      ∀ c₀ s₀ k kd, nx = .spawn c₀ s₀ k kd → ∃ code arg q a, e.args[2]? = some (.ptr (.val q)) ∧
        st₀.addrs.codeAt q = some code ∧ e.args[3]? = some a ∧
        (∀ p, a = .ptr p → arg = a ∨ arg = .ptr .poison) ∧
        c₀ = childCtl st₀ { code, args := [arg], argTys := [.ptr] } := by
  refine stepCtl_of_inv hsp (fun s => s.addrs = st₀.addrs) (fun _ => rfl) ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine HT.bind HT.modify' fun _ => ?_
  refine HT.pre (P' := fun s => s.addrs = st₀.addrs) ?_ fun s ⟨s0, h, hs⟩ => hs ▸ h
  dsimp only
  rw [hf]
  dsimp only
  refine ht_threadCall_createA (s₀ := st₀) (R := LRel ArgRel e.args) (fun _ h => h)
    (HT.of_rets (rets_threadPrelude .create e dc))
    (fun _ _ _ hA => ⟨hA, fun _ _ _ _ h => by cases h⟩)
    (fun _ _ _ hA => ⟨hA, fun _ _ _ _ h => by cases h⟩)
    fun a0 a1 a2 a3 _ o s l code s₁ ⟨hrel, _⟩ hr hA' => ?_
  obtain ⟨v0, v1, v2, v3, hv, h0, h1, h2, h3⟩ : ∃ v0 v1 v2 v3, e.args = [v0, v1, v2, v3] ∧
      ArgRel v0 a0 ∧ ArgRel v1 a1 ∧ ArgRel v2 a2 ∧ ArgRel v3 a3 := by
    rcases he : e.args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, vs⟩⟩⟩⟩⟩ <;>
      rw [he] at hrel <;> simp only [LRel, and_false] at hrel
    exact ⟨_, _, _, _, rfl, hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1⟩
  obtain ⟨q, hq, hc⟩ := createChecks_ht m _ dc _ _ a2 o s l code s₁ trivial hr
  refine ⟨hA', fun c₀ s₀' k kd hsp' => ?_⟩
  cases hsp'
  obtain ⟨p, hp, hpq⟩ := h2.2 _ hq
  have hpq' : p = .val q := by
    rcases hpq with h | h
    · exact h.symm
    · cases h
  subst hpq'
  refine ⟨code, a3, q, v3, by rw [hv, hp]; rfl, hA' ▸ hc, by rw [hv]; rfl, ?_, rfl⟩
  intro p' hp'
  rcases h3.1 p' hp' with h | h
  · exact .inl (h.trans hp'.symm)
  · exact .inr h

/-- **A set-up that gives its call target directly** (`pure ct`, a spawned thread's start call,
`childCtl`): the call above the start frame in the main thread, on an empty stack in another,
after the thread's own `errno` object's allocation and set-up (`initStep`). -/
theorem ctl_init_pure {ct : CallTarget} (hsp : m.spawns = true) :
    StepCtlN pick m i (.init (pure ct)) st₀ fun nx =>
      nx = .cont (.mach (.call ct (if i = .root then rootStack else []))) := by
  refine stepCtlN_of hsp ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine Rets.bind fun _ => ?_
  dsimp only
  rw [map_eq_pure_bind]
  refine Rets.bind_of (Q := fun c => c = .mach (.call ct (if i = .root then rootStack else [])))
    ?_ fun a ha => Rets.pure (by rw [ha])
  by_cases hi : i = .root
  · rw [initStep_eq _ hi]
    refine Rets.bind_of (Q := fun c => c = ct) (Rets.pure rfl)
      fun a ha => Rets.pure (by simp only [ha, hi, ↓reduceIte])
  · rw [initStep_eq_child _ hi]
    refine Rets.bind fun _ => Rets.bind_of (Q := fun c => c = ct) (Rets.pure rfl)
      fun a ha => Rets.bind fun _ => Rets.pure (by simp only [ha, hi, ↓reduceIte])

end Create

/-! ## The address table the set-up leaves -/

section Init
variable {pick : Pick} [Who]

theorem HT.mono' {ε σ E α : Type} {P : σ → Prop} {x : SemM ε σ E α} {Q R : α → σ → Prop}
    (h : HT P x Q) (hq : ∀ a s, Q a s → R a s) : HT P x R :=
  fun o s l a s₁ hp hr => hq a s₁ (h o s l a s₁ hp hr)

theorem HT.const_and {ε σ E α : Type} {P : σ → Prop} {x : SemM ε σ E α} {Q : α → σ → Prop}
    (c : Prop) (h : HT P x Q) : HT (fun s => c ∧ P s) x (fun a s => c ∧ Q a s) :=
  fun o s l a s₁ hp hr => ⟨hp.1, h o s l a s₁ hp.2 hr⟩

theorem ht_forIn_list {ε σ E γ β : Type} (I : β → σ → Prop)
    {f : γ → β → SemM ε σ E (ForInStep β)}
    (hf : ∀ a b, HT (I b) (f a b) fun r s => I r.value s) :
    ∀ (l : List γ) (b : β), HT (I b) (forIn l b f) fun r s => I r s
  | [], b => by rw [List.forIn_nil]; exact HT.pure' fun _ h => h
  | a :: l, b => by
      rw [List.forIn_cons]
      refine HT.bind (hf a b) fun r => ?_
      cases r with
      | done b' => exact HT.pure' fun _ h => h
      | yield b' => exact ht_forIn_list I hf l b'

/-- A read of the state keeps every invariant. -/
theorem ht_gGrp (P : StG (GMem pick) → Prop) : HT P (gGrp pick) fun _ s => P s := by
  unfold gGrp
  exact HT.get_bind fun _ _ => HT.pure' fun _ h => h.1

theorem ht_issueG_nblk {β : Type} (mk : Nat → BReq β) (n : Nat) :
    HT (fun s : StG (GMem pick) => s.mem.mem.nblk = n) (issueG pick mk)
      (fun _ s => s.mem.mem.nblk = n) := by
  intro o s l a s₁ hp hr
  rw [issueG_run] at hr
  cases hr
  exact hp

theorem ht_gRootMarks_nblk (ms : List (Nat × Nat × Nat × Keep)) (n : Nat) :
    HT (fun s : StG (GMem pick) => s.mem.mem.nblk = n) (gRootMarks pick ms)
      (fun _ s => s.mem.mem.nblk = n) := by
  unfold gRootMarks
  refine HT.bind (ht_forIn_list (fun _ (s : StG (GMem pick)) => s.mem.mem.nblk = n)
    (fun _ _ => ?_) ms _)
    fun _ => HT.pure' fun _ h => h
  exact HT.bind (ht_issueG_nblk _ n) fun _ => HT.pure' fun _ h => h

theorem ht_ordered_nblk {β : Type} (r : CReq β) (n : Nat) :
    HT (fun s : StG (GMem pick) => s.mem.mem.nblk = n) (LogHeap.ordered (S := GThread pick) r)
      (fun _ (s : StG (GMem pick)) => s.mem.mem.nblk = n) := by
  unfold LogHeap.ordered
  refine HT.get_bind fun _ _ => ?_
  split
  · exact HT.throw'
  · exact HT.pure' fun _ h => h.1

theorem ht_chooseInt_mem (P : GMem pick → Prop) :
    HT (fun s : StG (GMem pick) => P s.mem) (chooseInt : MG (GMem pick) Nat)
      (fun _ s => P s.mem) := by
  intro o s l a s₁ hp hr
  have h := hr.symm.trans (rfl : (chooseInt : MG (GMem pick) Nat).run o s =
    .ret [] (.ok (o.int s.ticks.int), HasTicks.bump s .int))
  cases h
  exact hp

/-- The end of a code block's allocation: the count one more, the pointer at position `n`. -/
def AllocPost (n : Nat) (p : Ptr) (s : StG (GMem pick)) : Prop :=
  s.mem.mem.nblk = n + 1 ∧ ∃ k : Fixed, k.Fits ∧
    p = ⟨BlockId.ofFixed (blockPos (Concurrency.Tid.enc Who.tid) n) k, 0, []⟩

theorem allocPost_keep {α : Type} {x : MG (GMem pick) α} {n : Nat} {p : Ptr}
    (h : HT (fun s : StG (GMem pick) => s.mem.mem.nblk = n + 1) x
      (fun _ s => s.mem.mem.nblk = n + 1)) :
    HT (AllocPost n p) x (fun _ s => AllocPost n p s) :=
  fun o s l a s₁ hp hr => ⟨h o s l a s₁ hp.1 hr, hp.2⟩

/-- **A code block's allocation** over the guessing heap: the block at the thread's next position
`n`, at offset `0`, without tags; the count of blocks one more. -/
theorem ht_allocFunc (n c : Nat) (u l : Bool) :
    HT (fun s : StG (GMem pick) => s.mem.mem.nblk = n) (LHeap.access ‹Who› (.allocFunc c u l))
      (fun p s => AllocPost n p s) := by
  rw [access_gmem]
  have hacc : gAccess pick (CReq.allocFunc c u l) = gAlloc pick (CReq.allocFunc c u l) := rfl
  unfold gOrdered gRoots
  rw [hacc]
  refine HT.bind (Q := AllocPost n) ?_ fun v => ?_
  · refine HT.bind (ht_gGrp (pick := pick) _) fun g₀ => ?_
    refine HT.bind (Q := AllocPost n) ?_ fun p => ?_
    · unfold gAlloc kAccess
      refine HT.bind (Q := AllocPost n) ?_ fun q => ?_
      · unfold liftG
        refine HT.get_bind fun s hs => ?_
        cases hg : (gOwn (pick := pick) (CReq.allocFunc c u l) s.mem.mem) with
        | error e =>
          simp only [IR.liftExcept]
          exact HT.bind (Q := fun _ _ => False) HT.throw' fun _ => HT.of_false
        | ok pg =>
          obtain ⟨p, g⟩ := pg
          have hal : ∃ k : Fixed, k.Fits ∧
              p = ⟨BlockId.ofFixed (blockPos (Concurrency.Tid.enc Who.tid) s.mem.mem.nblk) k, 0,
                []⟩ ∧ g.nblk = s.mem.mem.nblk + 1 := by
            change GThread.alloc s.mem.mem 0 1 .func .alive c u l = _ at hg
            unfold GThread.alloc at hg
            split at hg
            · cases hg
            · repeat' (split at hg)
              all_goals first
                | (cases hg; done)
                | (cases hg; exact ⟨_, ⟨(by decide : (0 : Nat) < 2 ^ 64), (by decide : (1 : Nat) < 2 ^ 64),
                    (by decide : (0 : Nat) < 2 ^ 64), (by decide : Region.all.enc < 2 ^ 66)⟩, rfl, rfl⟩)
          obtain ⟨k, hk, rfl, hgn⟩ := hal
          simp only [IR.liftExcept, pure_bind]
          refine HT.bind HT.modify' fun _ => HT.pure' fun s' ⟨s0, ⟨h1, h2⟩, h3⟩ => ?_
          subst h2 h3
          refine ⟨?_, k, hk, by rw [h1]⟩
          show g.nblk = n + 1
          rw [hgn, h1]
      · refine HT.bind (Q := fun _ s => AllocPost n q s) ?_ fun _ => HT.pure' fun _ h => h
        unfold gMark
        split
        · exact HT.pure' fun _ h => h
        · exact allocPost_keep (ht_issueG_nblk _ _)
    · refine HT.bind (ht_gGrp (pick := pick) _) fun g₁ => ?_
      refine HT.bind (Q := fun _ s => AllocPost n p s) ?_ fun _ => HT.pure' fun _ h => h
      exact allocPost_keep (ht_gRootMarks_nblk _ _)
  · refine HT.bind (Q := fun _ s => AllocPost n v s) ?_ fun _ => HT.pure' fun _ h => h
    exact allocPost_keep (ht_ordered_nblk _ _)

/-- **Code pointers made by one thread**: pairwise distinct, each at offset `0` of a block at a
position below the thread's count `n`, without tags. -/
def PtrsOk (t n : Nat) (ps : Array Ptr) : Prop :=
  ps.toList.Pairwise (· ≠ ·) ∧ ∀ p ∈ ps.toList, ∃ j k, j < n ∧ Fixed.Fits k ∧
    p = ⟨BlockId.ofFixed (blockPos t j) k, 0, []⟩

theorem ptrsOk_push {t n : Nat} {ps : Array Ptr} {k : Fixed} (h : PtrsOk t n ps) (hk : k.Fits) :
    PtrsOk t (n + 1) (ps.push ⟨BlockId.ofFixed (blockPos t n) k, 0, []⟩) := by
  obtain ⟨hp, hall⟩ := h
  rw [PtrsOk, Array.toList_push]
  refine ⟨List.pairwise_append.mpr ⟨hp, List.pairwise_singleton _ _, ?_⟩, ?_⟩
  · intro a ha b hb heq
    simp only [List.mem_singleton] at hb
    subst hb
    obtain ⟨j, k', hj, hk', rfl⟩ := hall a ha
    have h2 := congrArg Ptr.blk heq
    obtain ⟨h1, -⟩ := BlockId.ofFixed_inj hk' hk h2
    simp only [blockPos] at h1
    omega
  · intro p hp'
    rcases List.mem_append.mp hp' with h | h
    · obtain ⟨j, k', hj, hk', rfl⟩ := hall p h
      exact ⟨j, k', by omega, hk', rfl⟩
    · simp only [List.mem_singleton] at h
      exact ⟨n, k, by omega, hk, h⟩

/-- **The code pointers of a table**: pairwise distinct, without tags. -/
def FuncsOk (fs : Array Ptr) : Prop := fs.toList.Pairwise (· ≠ ·) ∧ ∀ p ∈ fs.toList, p.untagged = p

/-- **`allocCode`** makes pairwise distinct code pointers without tags. -/
theorem ht_allocCode (n : Nat) (un : Nat → Bool) :
    HT (fun _ => True) (allocCode (H := GMem pick) n un) (fun ps _ => FuncsOk ps) := by
  unfold allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine HT.bind (Q := fun ps (s : StG (GMem pick)) =>
      PtrsOk (Concurrency.Tid.enc Who.tid) s.mem.mem.nblk ps) ?_ fun ps => HT.pure' fun _ h => ?_
  · refine HT.pre (ht_forIn_list (fun ps (s : StG (GMem pick)) =>
        PtrsOk (Concurrency.Tid.enc Who.tid) s.mem.mem.nblk ps) (fun i ps => ?_) _ _)
      fun _ _ => ⟨List.Pairwise.nil, fun p hp => by simp at hp⟩
    dsimp only
    refine HT.bind (ht_chooseInt_mem (fun mm =>
      PtrsOk (Concurrency.Tid.enc Who.tid) mm.mem.nblk ps)) fun c => ?_
    refine HT.bind (Q := fun p (s : StG (GMem pick)) =>
        PtrsOk (Concurrency.Tid.enc Who.tid) s.mem.mem.nblk (ps.push p)) ?_ fun p => ?_
    · intro o s l a s₁ hp hr
      obtain ⟨h1, k, hk, rfl⟩ := ht_allocFunc s.mem.mem.nblk c (un i) false o s l a s₁ rfl hr
      rw [h1]
      exact ptrsOk_push hp hk
    · repeat' (first
        | exact HT.pure' fun _ h => h
        | refine HT.bind (HT.pure' fun _ h => h) fun _ => ?_
        | dsimp only)
  · refine ⟨h.1, fun p hp => ?_⟩
    obtain ⟨j, k, -, -, rfl⟩ := h.2 p hp
    rfl

theorem addrsOk_of {A : Addrs} (h : FuncsOk A.funcs) : AddrsOk A := by
  intro f q hq
  obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hq
  have hm : q ∈ A.funcs.toList := by rw [← heq]; simp
  have hu : q.untagged = q := h.2 q hm
  unfold Addrs.codeAt
  rw [hu]
  have hf : A.funcs.findIdx? (fun x => x == q) = some f := by
    rw [Array.findIdx?_eq_some_iff_getElem]
    refine ⟨hlt, by simp [heq], fun j hj => ?_⟩
    have hne := (List.pairwise_iff_getElem.mp h.1) j f (by simp; omega) (by simpa using hlt) hj
    simp only [Array.getElem_toList] at hne
    rw [heq] at hne
    simpa using hne
  rw [hf]

theorem ht_fixF {α : Type} {x : MG (GMem pick) α} (h : Fixes StG.nonHeap x) (F : Array Ptr) :
    HT (fun s : StG (GMem pick) => s.addrs.funcs = F) x (fun _ s => s.addrs.funcs = F) := by
  intro o s l a s₁ hp hr
  unfold Fixes at h
  have h1 := congrArg (fun t : StG Unit => t.addrs.funcs) (h o s l (.ok a) s₁ hr)
  exact h1.trans hp

theorem ht_fixFE {α : Type} {x : MG (GMem pick) α} (h : Fixes StG.nonHeap x) (F : Array Ptr) :
    HT (fun s : StG (GMem pick) => s.addrs.funcs = F ∧ s.addrs.errno = none) x
      (fun _ s => s.addrs.funcs = F ∧ s.addrs.errno = none) := by
  intro o s l a s₁ hp hr
  rw [ht_fix h s.addrs o s l a s₁ rfl hr]
  exact hp

/-- `n` environment answers keep the non-heap fields: each only moves the oracle's position. -/
theorem fixes_chooseEnvs : ∀ n, Fixes StG.nonHeap (chooseEnvs (H := GMem pick) n)
  | 0 => Fixes.pure' _
  | n + 1 => by
    rw [chooseEnvs]
    exact Fixes.bind (fixes_choose _) fun _ =>
      Fixes.bind (fixes_chooseEnvs n) fun _ => Fixes.pure' _

/-- **The set-up's address table resolves each function's address to it**, given that constant
evaluation keeps the non-heap fields (`Const.eval` writes only `tagged`). -/
theorem ht_initModule (hev : ∀ c : Const, Fixes StG.nonHeap (Const.eval (H := GMem pick) c))
    (m : Module) :
    HT (fun _ => True) (initModule (H := GMem pick) m) (fun _ s => AddrsOk s.addrs) := by
  unfold initModule
  split
  · exact HT.throw'
  · refine HT.bind HT.any fun globals => ?_
    refine HT.bind (HT.pre (ht_allocCode _ _) fun _ _ => trivial) fun funcs => ?_
    refine (Classical.em (FuncsOk funcs)).elim (fun hF => ?_)
      (fun hF => HT.pre HT.of_false fun _ h => hF h)
    refine HT.pre (P' := fun _ => True) ?_ fun _ _ => trivial
    refine HT.bind HT.any fun decls => ?_
    refine HT.bind HT.any fun blocks => ?_
    refine HT.bind HT.modify' fun _ => ?_
    refine HT.pre (P' := fun s => s.addrs.funcs = funcs) ?_
      fun s ⟨s0, _, hs⟩ => by subst hs; rfl
    refine HT.mono' (ht_fixF ?_ funcs) fun _ s hs => addrsOk_of (hs ▸ hF)
    fixes_steps
    all_goals first | fx_leaf | exact hev _ | exact fixes_chooseEnvs _

end Init

section InitStep
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)}

/-- **After the set-up, the address table resolves each function's address to it**
(`ctl_init_addrs`), given that constant evaluation keeps the non-heap fields (`hev`, a frame
fact of `Const.eval` that the package does not prove: its only write is `tagged`). -/
theorem ctl_init_addrs
    (hev : ∀ [Who] (c : Const), Fixes StG.nonHeap (Const.eval (H := GMem pick) c))
    {f : FnId} {args : List Val} (hsp : m.spawns = true) (hi : i = .root)
 :
    StepCtl pick m i (.init (entrySetup m f args)) st₀ fun _ s₁ => AddrsOk s₁.addrs := by
  refine stepCtl_of hsp ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine HT.bind HT.any fun _ => ?_
  dsimp only
  rw [map_eq_pure_bind]
  refine HT.bind (Q := fun _ s => AddrsOk s.addrs) ?_ fun _ => HT.pure' fun _ h => h
  rw [initStep_eq _ hi]; unfold entrySetup
  refine HT.bind (Q := fun _ s => AddrsOk s.addrs) ?_ fun _ => HT.pure' fun _ h => h
  exact HT.bind (@ht_initModule pick Who.main (fun c => @hev Who.main c) m) fun _ =>
    HT.pure' fun _ h => h

end InitStep

end LLVM2Lean.IR.ThreadWalk
