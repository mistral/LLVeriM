import LLVM2Lean.IR.Sjlj.Hooks
import LLVM2Lean.IR.Refine.Reloc.Env

/-!
# Non-local jumps: refinement for modules that jump

The facts `IR/Sjlj/Sem.lean` states under hypotheses, discharged at the real heap `Mem`, and the
call-graph predicate that gives `JumpFreeOn` in a module that jumps.

* **The bodies are relocatable** (`bodies_reloc`): every body of LLVM's record hooks
  (`IR/Sjlj/Hooks.lean`) reads the internal oracle only through its own choices (`Reloc`), by the
  walk of `IR/Refine/Reloc/` (`rwalk`). The register area's bytes are `chooseInt` draws; the
  snapshot and `intact` are state reads, the latter under `tryCatch` (`reloc_tryCatch`); the
  landing runs memory requests and `fnResume`.
* **The hooks are relocatable** (`reloc_hooks_pre`, `reloc_hooks_prim`, `reloc_hooks_arrive`) for
  any bodies that are (`BodiesReloc`), at any heap: the records layer adds only `pure`s, loops and
  the plain semantics' `resume`.
* **Every call of a module that jumps is relocatable** (`Module.reloc_callJ`), with no
  hypothesis, so `semJL` can be the source of a later refinement. The refinements of
  `IR/Sjlj/Sem.lean` hold at `Mem` without `SemReloc` (`semJL_refines_call`, `call_refines_semJL`,
  `semJL_refines_call_on`, `call_refines_semJL_on`).
* **The call-graph predicate** (`CallClosed m S`, decided by `callClosedB`): every `call` and
  `invoke` of the functions of `S` names a function of `S` directly, or an intrinsic. Then
  `JumpFreeOn` holds on the calls into `S` and the frames of its functions
  (`jumpFreeOn_of_callClosed`), proved from what `init`, `fnStep` and `fnResume` return
  (`Ensures`, walked by `ens_walk`), and every call into `S` of `semJL` refines the same call of
  `m.forJumps` both ways with no other hypothesis (`semJL_refines_callsIn`,
  `call_refines_semJL_callsIn`).
* **The bridge**: on the calls into `S`, `m.forJumps` and `m` refine each other with equal values
  and states (`forJumps_refines_call_on`, `call_refines_forJumps_on`). Every reader of the module
  agrees on the two (`codeTy_forJumps`, `enterActive_forJumps`, `landing?_forJumps` and the rest),
  except the blocks of a function outside `S` and `Call.targetRefusal?` at a primitive's
  declaration, which no step of `S`'s frames reaches (`fnStep_forJumps`, `fnResume_forJumps`,
  `init_forJumps`). So every call into `S` of `semJL` refines the call of `m` itself, both ways
  (`semJL_refines_call_of_callClosed`, `call_refines_semJL_of_callClosed`): a triple proved of the
  plain module carries to the jump semantics.

A declaration is outside every such `S`: its environment frame may call back any function the
environment holds, and the environment names the primitives' declarations too. A call through a
pointer is outside as well, since the pointer may address a primitive.
-/

namespace LLVM2Lean.IR.Sjlj

open LLVM2Lean FVM FVM.SemM FrameWrap

/-! ## `tryCatch` is relocatable -/

section
open HasTicks Lean.Order
variable {ε σ E α : Type} {x : SemM ε σ E α} {h : ε → SemM ε σ E α} {o : Orc}
  {s s₁ : σ} {l : List E}

/-- A `tryCatch` whose body returns returns the same. -/
theorem run_tryCatch_ok {a : α} (hx : x.run o s = .ret l (.ok a, s₁)) :
    (tryCatch x h).run o s = .ret l (.ok a, s₁) := by
  rw [SemM.run_tryCatch, hx]
  show T.prepend l (.ret [] _) = _
  rw [T.prepend_ret, List.append_nil]

/-- A `tryCatch` whose body fails runs the handler from the failing state. -/
theorem run_tryCatch_error {e : ε} (hx : x.run o s = .ret l (.error e, s₁)) :
    (tryCatch x h).run o s = T.prepend l ((h e).run o s₁) := by
  rw [SemM.run_tryCatch, hx]; rfl

/-- A `tryCatch` whose body diverges diverges. -/
theorem run_tryCatch_div {d : Str E} (hx : x.run o s = .div d) : (tryCatch x h).run o s = .div d := by
  rw [SemM.run_tryCatch, hx]; rfl

variable [HasTicks σ]

/-- **`tryCatch` keeps `Reloc`**: a body and handlers that read the internal oracle only through
their own choices give a `tryCatch` that does. The proof is `reloc_bind`'s, the two branches
exchanged. -/
@[semwalk] theorem reloc_tryCatch (hx : Reloc x) (hh : ∀ e, Reloc (h e)) :
    Reloc (tryCatch x h) := by
  intro i env s
  refine ⟨fun l r s₂ hr => ?_, fun i' t ho => ?_⟩
  · cases e : x.run ⟨i, env⟩ s with
    | div d => rw [run_tryCatch_div e] at hr; cases hr
    | ret l₁ p =>
      obtain ⟨er | a, s₁⟩ := p
      · rw [run_tryCatch_error e] at hr
        obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret hr
        have hm₁ := hx.mono e
        have hm₂ := (hh er).mono h₂
        refine ⟨Nat.le_trans hm₁ hm₂, fun i' t ho => ?_⟩
        rw [run_tryCatch_error (hx.ret e (fun j hj => ho j (by omega)))]
        have := (hh er).ret (i' := i') (t := t + (tick s₁ .int - tick s .int)) h₂ (fun j hj => by
          have := ho (tick s₁ .int - tick s .int + j) (by omega)
          rw [← Nat.add_assoc] at this; rw [this]; congr 1; omega)
        rw [this]
        simp only [T.prepend_ret]
        congr 3; omega
      · rw [run_tryCatch_ok e] at hr
        cases hr
        exact ⟨hx.mono e, fun i' t ho => by rw [run_tryCatch_ok (hx.ret e ho)]⟩
  · cases e : x.run ⟨i, env⟩ s with
    | div d => rw [run_tryCatch_div e, run_tryCatch_div (hx.div e ho)]
    | ret l₁ p =>
      obtain ⟨er | a, s₁⟩ := p
      · have hm₁ := hx.mono e
        rw [run_tryCatch_error e, run_tryCatch_error (hx.ret e (fun j _ => ho j)),
          T.events_prepend, T.events_prepend]
        refine Str.prepend_mono l₁ ((hh er i env s₁).2 i' _ fun j => ?_)
        have := ho (tick s₁ .int - tick s .int + j)
        rw [← Nat.add_assoc] at this; rw [this]; congr 1; omega
      · rw [run_tryCatch_ok e, run_tryCatch_ok (hx.ret e (fun j _ => ho j))]
        exact PartialOrder.rel_refl

end

/-! ## The bodies, at `Mem` -/

section
variable {w : Who}

attribute [local semwalk] reloc_fnResume

@[semwalk] theorem reloc_noBuffer {α : Type} : Reloc (noBuffer (H := Mem) : M α) := by
  unfold noBuffer; rwalk
@[semwalk] theorem reloc_bytesAt (p n) : Reloc (bytesAt (H := Mem) p n) := by
  unfold bytesAt; rwalk
@[semwalk] theorem reloc_isAlive (b) : Reloc (isAlive (H := Mem) b) := by
  unfold isAlive; rwalk
@[semwalk] theorem reloc_blockBytes (b) : Reloc (blockBytes (H := Mem) b) := by
  unfold blockBytes; rwalk

/-- `setjmp`'s register area: `chooseInt` draws stored by checked stores, then a checked read. -/
theorem reloc_markBody (m fr l k) : Reloc (markBody (H := Mem) m fr l k) := by
  unfold markBody; rwalk
theorem reloc_readBody (m fr l k) : Reloc (readBody (H := Mem) m fr l k) := by
  unfold readBody; rwalk
theorem reloc_intactBody (l snap) : Reloc (intactBody (H := Mem) l snap) := by
  unfold intactBody; rwalk
@[semwalk] theorem reloc_objectsAt (m fn f) : Reloc (objectsAt (H := Mem) m fn f) := by
  unfold objectsAt; rwalk
/-- The watch at the record: the save point is the `llvm.stacksave` request after a draw. -/
theorem reloc_watch0Body (m fr l k) : Reloc (watch0Body (H := Mem) m fr l k) := by
  unfold watch0Body; rwalk
theorem reloc_watchStepBody (m fr wt) : Reloc (watchStepBody (H := Mem) m fr wt) := by
  unfold watchStepBody; rwalk
@[semwalk] theorem reloc_endPending (m f) : Reloc (endPending (H := Mem) m f) := by
  unfold endPending; rwalk
@[semwalk] theorem reloc_landMemory (m fn f s buf wt) :
    Reloc (landMemory (H := Mem) m fn f s buf wt) := by
  unfold landMemory; rwalk
/-- The landing: the pending call ended, the record checked, the save point restored, memory and the
scope rule applied, the recorded frame resumed (`fnResume`). -/
theorem reloc_landBody (m cur rc j) : Reloc (landBody (H := Mem) m cur rc j) := by
  unfold landBody; rwalk
theorem reloc_passBody (m fr j) : Reloc (passBody (H := Mem) m fr j) := by
  unfold passBody; rwalk

end

/-! ## The hooks, at any heap -/

section
variable {H : Type} [LHeap H] [Who] {W : Type}

/-- **The bodies are relocatable**: the only fact the hooks' `Reloc` keeps about them. -/
structure BodiesReloc (b : Bodies H W) : Prop where
  mark : ∀ fr l p, Reloc (b.mark fr l p)
  watch0 : ∀ fr l p, Reloc (b.watch0 fr l p)
  watchStep : ∀ fr wt, Reloc (b.watchStep fr wt)
  intact : ∀ l snap, Reloc (b.intact l snap)
  read : ∀ fr l p, Reloc (b.read fr l p)
  land : ∀ fr rc j, Reloc (b.land fr rc j)
  pass : ∀ fr j, Reloc (b.pass fr j)

/-- `pre` is relocatable: each record's validity read again (`intact`), its watch brought up to
date (`watchStep`). -/
theorem reloc_hooks_pre (cfg : SemCfg) (m : Module) {b : Bodies H W} (hb : BodiesReloc b)
    (fr : CallFrame) (a : JmpSt W) : Reloc ((hooks cfg m b).pre fr a) := by
  have := hb.intact; have := hb.watchStep
  simp only [hooks, JumpHooks.ofRecs, RecSt.step, recHooks]
  rwalk

/-- `arrive` is relocatable: a landing (`land`) or a passing (`pass`). -/
theorem reloc_hooks_arrive (cfg : SemCfg) (m : Module) {b : Bodies H W} (hb : BodiesReloc b)
    (fr : CallFrame) (a : JmpSt W) (j : LongJmp) : Reloc ((hooks cfg m b).arrive fr a j) := by
  have := hb.land; have := hb.pass
  simp only [hooks, JumpHooks.ofRecs, recv, recHooks]
  rwalk

/-- The primitives are relocatable: a `setjmp`'s mark, watch and first return (the plain `resume`),
or a jump's read and its first `recv`. A call `siteOK` refuses is a `throw`. -/
theorem reloc_hooks_prim (cfg : SemCfg) (m : Module) {b : Bodies H W}
    (hR : SemReloc (H := H) cfg m.forJumps) (hb : BodiesReloc b) (c : CallTarget) (p)
    (hp : (hooks cfg m b).prim c = some p) (fr : CallFrame) (a : JmpSt W) : Reloc (p fr a) := by
  simp only [hooks, JumpHooks.ofRecs, Option.map_eq_some_iff] at hp
  obtain ⟨op, -, rfl⟩ := hp
  have := hb.mark; have := hb.watch0; have := hb.read; have := hb.land; have := hb.pass
  have := hR.resume
  cases op <;> simp only [recHooks, recv, unsupported] <;> rwalk

/-- **Every call of `semJ` is relocatable**, given `SemReloc` of `m.forJumps` and relocatable
bodies: `semJ_reloc_call` with the hooks' facts derived. -/
theorem semJ_reloc_call' (cfg : SemCfg) (m : Module) {b : Bodies H W}
    (hR : SemReloc (H := H) cfg m.forJumps) (hb : BodiesReloc b) (c : CallTarget) :
    Reloc (callBig (semJ cfg m b) c) :=
  semJ_reloc_call cfg m b hR (reloc_hooks_pre cfg m hb) (reloc_hooks_prim cfg m hR hb)
    (reloc_hooks_arrive cfg m hb) c

end

/-! ## At the real heap: no hypothesis -/

section
variable {w : Who}

/-- **`SemReloc` at `Mem`**, by the walk of `IR.sem` (`IR/Refine/Reloc/`). -/
theorem semRelocMem (cfg : SemCfg) (m : Module) : SemRelocMem cfg m :=
  ⟨reloc_init cfg m, reloc_fstep cfg m, reloc_resume cfg m⟩

/-- **LLVM's bodies are relocatable** at `Mem`. -/
theorem bodies_reloc (m : Module) : BodiesReloc (bodies (H := Mem) m) where
  mark := reloc_markBody m
  watch0 := reloc_watch0Body m
  watchStep := reloc_watchStepBody m
  intact := reloc_intactBody
  read := reloc_readBody m
  land := reloc_landBody m
  pass := reloc_passBody m

/-- **Every call of a module that jumps is relocatable**, with no hypothesis: `semJL` can be the
source of a refinement (`FrameRefinedBy`'s `reloc_*` fields, `refines_callBig`). -/
theorem _root_.LLVM2Lean.IR.Module.reloc_callJ (cfg : SemCfg) (m : Module) (c : CallTarget) :
    Reloc (callBig (semJL (H := Mem) cfg m) c) :=
  semJ_reloc_call' cfg m (semRelocMem cfg m.forJumps) (bodies_reloc m) c

variable {U : Outcome → Prop}

/-- **Transparency as a refinement at `Mem`**: in a module that declares no jump primitive, every
call of `semJL` refines `Module.call`. No hypothesis. -/
theorem semJL_refines_call (cfg : SemCfg) {m : Module} (hm : m.usesJumps = false)
    (c : CallTarget) :
    RefinedBy U JumpRet (· = ·) (Module.call (H := Mem) cfg m c) (callBig (semJL cfg m) c) :=
  semJ_refines_call cfg hm (bodies m) (semRelocMem cfg m) c

/-- **The converse at `Mem`**: in a module that declares no jump primitive, `Module.call` refines
every call of `semJL`. No hypothesis. -/
theorem call_refines_semJL (cfg : SemCfg) {m : Module} (hm : m.usesJumps = false)
    (c : CallTarget) :
    RefinedBy U (fun r' r => JumpRet r r') (· = ·) (callBig (semJL (H := Mem) cfg m) c)
      (Module.call cfg m c) :=
  call_refines_semJ cfg hm (bodies m) (semRelocMem cfg m) (reloc_hooks_pre cfg m (bodies_reloc m))
    (reloc_hooks_arrive cfg m (bodies_reloc m)) c

/-- **The calls that reach no primitive, at `Mem`**: under `JumpFreeOn`, every call in `Q` of
`semJL` refines the same call of `m.forJumps`. No `Reloc` hypothesis. -/
theorem semJL_refines_call_on (cfg : SemCfg) (m : Module) (Q : CallTarget → Prop)
    (P : CallFrame → Prop) (hP : JumpFreeOn (sem cfg m.forJumps) (hooks cfg m (bodies m)) Q P)
    (c : CallTarget) (hc : Q c) :
    RefinedBy U JumpRet (· = ·) (Module.call (H := Mem) cfg m.forJumps c)
      (callBig (semJL cfg m) c) :=
  semJ_refines_call_on cfg m (bodies m) Q P hP (semRelocMem cfg m.forJumps) c hc

/-- **The converse on the calls that reach no primitive, at `Mem`**: every call in `Q` of
`m.forJumps` refines the same call of `semJL`. -/
theorem call_refines_semJL_on (cfg : SemCfg) (m : Module) (Q : CallTarget → Prop)
    (P : CallFrame → Prop) (hP : JumpFreeOn (sem cfg m.forJumps) (hooks cfg m (bodies m)) Q P)
    (c : CallTarget) (hc : Q c) :
    RefinedBy U (fun r' r => JumpRet r r') (· = ·) (callBig (semJL (H := Mem) cfg m) c)
      (Module.call cfg m.forJumps c) :=
  withJump_callBig_refines_rev _ _ Q P hP (semRelocMem cfg m.forJumps).init
    (semRelocMem cfg m.forJumps).fstep (semRelocMem cfg m.forJumps).resume
    (reloc_hooks_pre cfg m (bodies_reloc m))
    (reloc_hooks_prim cfg m (semRelocMem cfg m.forJumps) (bodies_reloc m))
    (reloc_hooks_arrive cfg m (bodies_reloc m)) c hc

end

/-! ## What a computation returns (`Ensures`) -/

section
variable {ε σ E α β : Type} {V : β → Prop}

/-- A bind's run that returns: its first part returned, then its continuation from there. -/
theorem run_bind_ret {x : SemM ε σ E α} {k : α → SemM ε σ E β} {o : Orc} {s s₂ : σ} {l : List E}
    {b : β} (h : (x >>= k).run o s = .ret l (.ok b, s₂)) :
    ∃ l₁ a s₁ l₂, x.run o s = .ret l₁ (.ok a, s₁) ∧ (k a).run o s₁ = .ret l₂ (.ok b, s₂) := by
  cases e : x.run o s with
  | div d => rw [run_bind_div e] at h; cases h
  | ret l₁ p =>
    obtain ⟨er | a, s₁⟩ := p
    · rw [run_bind_error e] at h; cases h
    · rw [run_bind_ok e] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      exact ⟨l₁, a, s₁, l₂, rfl, h₂⟩

/-- **A bind returns what its continuation returns** on the values its first part returns. -/
theorem ensures_bind {V' : α → Prop} {x : SemM ε σ E α} {k : α → SemM ε σ E β}
    (hx : Ensures V' x) (hk : ∀ a, V' a → Ensures V (k a)) : Ensures V (x >>= k) := by
  intro o s l b s₂ h
  obtain ⟨l₁, a, s₁, l₂, h₁, h₂⟩ := run_bind_ret h
  exact hk a (hx o s l₁ a s₁ h₁) o s₁ l₂ b s₂ h₂

/-- A bind whose first part's value carries no fact. -/
theorem ensures_bind' {x : SemM ε σ E α} {k : α → SemM ε σ E β} (hk : ∀ a, Ensures V (k a)) :
    Ensures V (x >>= k) :=
  ensures_bind (V' := fun _ => True) (fun _ _ _ _ _ _ => trivial) fun a _ => hk a

/-- A `throw` returns nothing. -/
theorem ensures_throw (e : ε) : Ensures V (throw e : SemM ε σ E β) := by
  intro o s l b s₁ h
  rw [run_throw] at h
  cases h

theorem ensures_mono {V' : β → Prop} {x : SemM ε σ E β} (hx : Ensures V x)
    (h : ∀ b, V b → V' b) : Ensures V' x :=
  fun o s l b s₁ hr => h b (hx o s l b s₁ hr)

end

/-! ## The call-graph predicate -/

section
variable {H : Type} [LHeap H] [Who]

/-- A callee that keeps a call in the set `S`: a function of `S` called directly, or an intrinsic,
which runs in the caller's step and starts no frame. A declaration is not one: its environment frame
may call back any function the environment holds (`envTargets`), or the primitives themselves. A
call through a pointer is not one either: the pointer may address a primitive. -/
def CalleeIn (S : FnId → Prop) : Callee → Prop
  | .defined g => S g
  | .intrinsic _ => True
  | _ => False

/-- **The call-graph predicate**: the set of functions `S` is closed under the calls of their code.
Every `call` and every `invoke` of a function of `S` names a function of `S` directly, or an
intrinsic. No call of `S` can then reach a jump primitive, whatever the rest of the module does. -/
structure CallClosed (m : Module) (S : FnId → Prop) : Prop where
  /-- The `call` instructions. -/
  calls : ∀ f fn, S f → m.funcs[f]? = some fn → ∀ b ∈ fn.blocks, ∀ c, .call c ∈ b.insts →
    CalleeIn S c.callee
  /-- The `invoke` terminators. -/
  invokes : ∀ f fn, S f → m.funcs[f]? = some fn → ∀ b ∈ fn.blocks, ∀ c n u,
    b.term = .invoke c n u → CalleeIn S c.callee

/-- The calls into `S`: the `Q` of `JumpFreeOn`. -/
def CallsIn (S : FnId → Prop) (c : CallTarget) : Prop := ∃ g, c.code = .fn g ∧ S g

/-- The frames of `S`'s functions: the `P` of `JumpFreeOn`. No environment frame. -/
def FramesIn (S : FnId → Prop) : CallFrame → Prop
  | .fn f => S f.fn
  | .env _ => False

variable {S : FnId → Prop}

omit [Who] in
theorem ensures_func? (m : Module) (f : FnId) :
    Ensures (fun fn => m.funcs[f]? = some fn) (m.func? f : MG H Func) := by
  unfold Module.func?
  split
  · exact ensures_pure ‹_›
  · exact ensures_throw _

omit [Who] in
theorem ensures_block? (fn : Func) (l : Label) :
    Ensures (· ∈ fn.blocks) (fn.block? l : MG H Block) := by
  unfold Func.block?
  split
  · rename_i b hb
    exact ensures_pure (Array.mem_of_getElem? hb)
  · exact ensures_throw _

/-- A jump stays in the frame's function. -/
theorem ensures_takeJump (fn : Func) (fr : FnFrame) (hS : S fr.fn) (ρ : Env) (vs ps : List Val)
    (j : Jump) : Ensures (FramesIn S) (takeJump (H := H) fn fr ρ vs ps j) := by
  unfold takeJump
  exact ensures_bind' fun _ => ensures_bind' fun _ => ensures_pure hS

/-- **The walk of `Ensures`**: a rule `pre` of the proof first (a helper whose result carries a
fact), then a join point taken whole (`walk_have`) or closed by its hypothesis (`walk_hyp`), a
`throw`, a `pure` whose value has the property (`ens_leaf`), a bind whose value carries no fact, a
`split`. -/
syntax "ens_walk" (" (" &"pre" " := " tacticSeq ")")? : tactic

/-- The property of a returned value, from the hypotheses. -/
macro "ens_leaf" : tactic => `(tactic| first
  | assumption | trivial | rfl | exact ⟨_, rfl, by assumption⟩
  | exact ⟨by assumption, by assumption⟩)

omit [Who] in
theorem ensures_ub {α : Type} {V : α → Prop} (why : String) : Ensures V (ub why : MG H α) :=
  ensures_throw _
omit [Who] in
theorem ensures_unsupported {α : Type} {V : α → Prop} (why : String) :
    Ensures V (unsupported why : MG H α) :=
  ensures_throw _
omit [Who] in
theorem ensures_throwIllFormed {α : Type} {V : α → Prop} (why : String) :
    Ensures V (throwIllFormed why : MG H α) :=
  ensures_throw _

macro_rules
  | `(tactic| ens_walk (pre := $p)) => `(tactic| repeat' (first
    | with_reducible ($p) | walk_have | walk_hyp
    | with_reducible exact ensures_throw _ | with_reducible exact ensures_ub _
    | with_reducible exact ensures_unsupported _ | with_reducible exact ensures_throwIllFormed _
    | ((with_reducible refine ensures_pure ?_) <;> ens_leaf)
    | (with_reducible refine ensures_bind' fun _ => ?_) | split | dsimp only))
  | `(tactic| ens_walk) => `(tactic| ens_walk (pre := fail))

/-- Leaving a frame returns a result. -/
theorem ensures_leave {Q : CallTarget → Prop} {P : CallFrame → Prop} (fn : Func) (ρ : Env)
    (r : Ret) : Ensures (StepOK Q P) (leave (H := H) fn ρ r) := by
  unfold leave; ens_walk

/-- What a callee resolves to, in `S`: a function of `S`. -/
def ResolveIn (S : FnId → Prop) : Code ⊕ String → Prop
  | .inl code => ∃ g, code = .fn g ∧ S g
  | .inr _ => True

/-- What a call's start returns, in `S`: a call into `S`, or an intrinsic's value. -/
def TargetIn (S : FnId → Prop) : CallTarget ⊕ Val → Prop
  | .inl t => CallsIn S t
  | .inr _ => True

/-- A callee of `S` resolves into `S`. -/
theorem ensures_resolve (m : Module) (ρ : Env) (c : Call) {callee : Callee}
    (h : CalleeIn S callee) : Ensures (ResolveIn S) (callee.resolve (H := H) m ρ c) := by
  cases callee with
  | defined g =>
    unfold Callee.resolve
    refine ensures_bind (V' := (· = .inl (.fn g))) (ensures_pure rfl) fun r hr => ?_
    subst hr
    ens_walk
  | intrinsic i =>
    unfold Callee.resolve
    exact ensures_bind (V' := fun _ => False) (ensures_throw _) fun _ h => h.elim
  | external d => exact h.elim
  | indirect p => exact h.elim

/-- A call of `S`'s code starts a call into `S`. -/
theorem ensures_beginCall (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call)
    (h : CalleeIn S c.callee) : Ensures (TargetIn S) (beginCall (H := H) cfg m fn ρ c) := by
  unfold beginCall
  ens_walk (pre := first
    | refine ensures_bind (ensures_resolve _ _ _ h) fun _ h => ?_)

/-- **A step of a frame of `S` stays in `S`**: it continues a frame of the same function, returns,
or calls into `S` from a frame of the same function. -/
theorem ensures_fnStep (cfg : SemCfg) {m : Module} (hm : CallClosed m S) (fr : FnFrame)
    (hS : S fr.fn) : Ensures (StepOK (CallsIn S) (FramesIn S)) (fnStep (H := H) cfg m fr) := by
  unfold fnStep
  refine ensures_bind (ensures_func? m fr.fn) fun fn hfn => ?_
  refine ensures_bind (ensures_block? fn fr.blk) fun b hb => ?_
  have hcall : ∀ c, b.insts[fr.pc]? = some (.call c) → CalleeIn S c.callee := fun c hc =>
    hm.calls fr.fn fn hS hfn b hb c (List.mem_of_getElem? hc)
  have hinv : ∀ c n u, b.term = .invoke c n u → CalleeIn S c.callee :=
    hm.invokes fr.fn fn hS hfn b hb
  ens_walk (pre := first
    | refine ensures_bind (ensures_beginCall cfg m fn _ _ (hcall _ (by assumption)))
        fun _ h => ?_
    | refine ensures_bind (ensures_beginCall cfg m fn _ _ (hinv _ _ _ (by assumption)))
        fun _ h => ?_
    | refine ensures_bind (ensures_takeJump fn fr hS _ _ _ _) fun _ h => ?_
    | exact ensures_leave _ _ _)

/-- **Resuming a frame of `S` stays in `S`.** -/
theorem ensures_fnResume (m : Module) (fr : FnFrame) (hS : S fr.fn) (r : Ret) :
    Ensures (ResumeOK (FramesIn S)) (fnResume (H := H) m fr r) := by
  unfold fnResume
  ens_walk (pre := first
    | refine ensures_bind (ensures_takeJump _ fr hS _ _ _ _) fun _ h => ?_)

theorem ensures_initFn (cfg : SemCfg) (m : Module) {f : FnId} (hS : S f) (args : List Val)
    (site : FnAttrs) : Ensures (fun fr : FnFrame => S fr.fn) (initFn (H := H) cfg m f args site) := by
  unfold initFn; ens_walk

theorem ensures_vaInit (cfg : SemCfg) (m : Module) {f : FnId} (hS : S f) (args : List Val)
    (site : FnAttrs) : Ensures (fun fr : FnFrame => S fr.fn) (vaInit (H := H) cfg m f args site) := by
  unfold vaInit
  ens_walk (pre := first
    | refine ensures_bind (ensures_initFn cfg m hS _ _) fun _ h => ?_)

/-- **A call into `S` starts a frame of `S`.** -/
theorem ensures_init (cfg : SemCfg) (m : Module) (c : CallTarget) (hc : CallsIn S c) :
    Ensures (FramesIn S) ((sem (H := H) cfg m).init c) := by
  obtain ⟨g, hg, hS⟩ := hc
  show Ensures _ (IR.init cfg m c)
  unfold IR.init
  rw [hg]
  ens_walk (pre := first
    | refine ensures_bind (ensures_vaInit cfg m hS _ _) fun _ h => ?_
    | refine ensures_bind (ensures_initFn cfg m hS _ _) fun _ h => ?_)

/-- **`JumpFreeOn` from the call-graph predicate**: on the calls into a set `S` closed under the
calls of the code `sem` runs (`CallClosed m' S`) and the frames of `S`'s functions, the wrapper
agrees with the plain semantics, whatever the rest of the module does. -/
theorem jumpFreeOn_callClosed {W : Type} (cfg : SemCfg) {m' : Module} (m : Module)
    (b : Bodies H W) (hm : CallClosed m' S) :
    JumpFreeOn (sem cfg m') (hooks cfg m b) (CallsIn S) (FramesIn S) where
  prim c hc := by
    obtain ⟨g, hg, -⟩ := hc
    exact (hooks_prim_eq_none cfg m b).2 (classify_eq_none_of (by simp [primOfCall, hg]))
  pre fr _ := hooks_pre_fresh cfg m b fr
  init c hc := ensures_init cfg m' c hc
  fstep fr hP := by
    cases fr with
    | fn f => exact ensures_fnStep cfg hm f hP
    | env e => exact hP.elim
  resume fr r hP := by
    cases fr with
    | fn f => exact ensures_fnResume m' f hP r
    | env e => exact hP.elim

end

/-! ## The module the wrapper runs keeps the predicate -/

theorem dropRTCall_callee (m : Module) (c : Call) : (dropRTCall m c).callee = c.callee := by
  unfold dropRTCall; split <;> (try split) <;> rfl

theorem dropRTInst_eq_call {m : Module} {i : Inst} {c : Call} (h : dropRTInst m i = .call c) :
    ∃ c₀, i = .call c₀ ∧ c = dropRTCall m c₀ := by
  unfold dropRTInst at h
  split at h
  · exact ⟨_, rfl, (Inst.call.inj h).symm⟩
  · rename_i hne; exact (hne c h).elim

/-! ## The predicate, decided -/

/-- `CalleeIn` for a list of functions. -/
def calleeInB (S : List FnId) : Callee → Bool
  | .defined g => S.contains g
  | .intrinsic _ => true
  | _ => false

/-- **The call-graph predicate, decided** for a list of functions: every `call` and `invoke` of
their code names one of them directly, or an intrinsic. -/
def callClosedB (m : Module) (S : List FnId) : Bool :=
  S.all fun f => match m.funcs[f]? with
    | some fn => fn.blocks.toList.all fun b =>
        b.insts.all (fun | .call c => calleeInB S c.callee | _ => true) &&
        (match b.term with | .invoke c _ _ => calleeInB S c.callee | _ => true)
    | none => true

theorem calleeIn_of_calleeInB {S : List FnId} {c : Callee} (h : calleeInB S c = true) :
    CalleeIn (· ∈ S) c := by
  cases c <;> simp_all [calleeInB, CalleeIn]

/-- The check is sound. -/
theorem callClosed_of_callClosedB {m : Module} {S : List FnId} (h : callClosedB m S = true) :
    CallClosed m (· ∈ S) := by
  simp only [callClosedB, List.all_eq_true] at h
  constructor
  · intro f fn hS hf b hb c hc
    have h1 := h f hS
    rw [hf] at h1
    simp only [List.all_eq_true, Bool.and_eq_true] at h1
    have h2 := (h1 b (Array.mem_toList_iff.mpr hb)).1 _ hc
    exact calleeIn_of_calleeInB h2
  · intro f fn hS hf b hb c n u ht
    have h1 := h f hS
    rw [hf] at h1
    simp only [List.all_eq_true, Bool.and_eq_true] at h1
    have h2 := (h1 b (Array.mem_toList_iff.mpr hb)).2
    rw [ht] at h2
    exact calleeIn_of_calleeInB h2

/-- **`forJumps` keeps the call-graph predicate**: it changes only the attributes of the primitives'
calls, never a callee. -/
theorem CallClosed.forJumps {m : Module} {S : FnId → Prop} (h : CallClosed m S) :
    CallClosed m.forJumps S := by
  unfold Module.forJumps
  split
  · constructor
    · intro f fn' hS hf b' hb' c hc
      simp only [Array.getElem?_map, Option.map_eq_some_iff] at hf
      obtain ⟨fn, hfn, rfl⟩ := hf
      simp only [Array.mem_map] at hb'
      obtain ⟨b, hb, rfl⟩ := hb'
      simp only [List.mem_map] at hc
      obtain ⟨i, hi, hic⟩ := hc
      obtain ⟨c₀, rfl, rfl⟩ := dropRTInst_eq_call hic
      rw [dropRTCall_callee]
      exact h.calls f fn hS hfn b hb c₀ hi
    · intro f fn' hS hf b' hb' c n u ht
      simp only [Array.getElem?_map, Option.map_eq_some_iff] at hf
      obtain ⟨fn, hfn, rfl⟩ := hf
      simp only [Array.mem_map] at hb'
      obtain ⟨b, hb, rfl⟩ := hb'
      exact h.invokes f fn hS hfn b hb c n u ht
  · exact h

/-! ## Toward the bridge: `forJumps` leaves the code of `S` unchanged -/

/-- An instruction that calls no declaration directly is its own `dropRTInst`. -/
theorem dropRTInst_of_calleeIn {m : Module} {S : FnId → Prop} {i : Inst}
    (h : ∀ c, i = .call c → CalleeIn S c.callee) : dropRTInst m i = i := by
  unfold dropRTInst
  split
  · rename_i c
    have hc := h c rfl
    unfold dropRTCall
    split
    · rename_i d hd
      rw [hd] at hc
      exact hc.elim
    · rfl
  · rfl

/-- **The functions of `S` are the same in `m.forJumps`**: `forJumps` changes only the direct
calls of the primitives, which `S`'s code does not make. The program-text half of the bridge
between `Module.call cfg m.forJumps` and `Module.call cfg m` on the calls into `S`. -/
theorem forJumps_funcs_getElem?_of_callClosed {m : Module} {S : FnId → Prop}
    (hm : CallClosed m S) {g : FnId} (hS : S g) : m.forJumps.funcs[g]? = m.funcs[g]? := by
  unfold Module.forJumps
  split
  · simp only [Array.getElem?_map]
    cases hg : m.funcs[g]? with
    | none => rfl
    | some fn =>
      simp only [Option.map_some, Option.some.injEq]
      have hb : fn.blocks.map (fun b => { b with insts := b.insts.map (dropRTInst m) }) =
          fn.blocks := by
        conv => rhs; rw [← Array.map_id fn.blocks]
        refine Array.map_congr_left fun b hb => ?_
        have hi : b.insts.map (dropRTInst m) = b.insts := by
          conv => rhs; rw [← List.map_id b.insts]
          refine List.map_congr_left fun i hi => dropRTInst_of_calleeIn (S := S) fun c hc => ?_
          subst hc
          exact hm.calls g fn hS hg b hb c hi
        simp only [hi, id]
      simp only [hb]
  · rfl

section
variable {H : Type} [LHeap H] [Who] {W : Type} {S : FnId → Prop}

omit [Who] in
/-- `Module.func?` of a function of `S` is the same in `m.forJumps`. -/
theorem forJumps_func?_of_callClosed {m : Module} (hm : CallClosed m S) {g : FnId} (hS : S g) :
    (m.forJumps.func? g : MG H Func) = m.func? g := by
  unfold Module.func?
  rw [forJumps_funcs_getElem?_of_callClosed hm hS]

/-- **`JumpFreeOn` of a module that jumps**, on the calls into a set of functions `S` closed under
its call graph: the form `semJ_refines_call_on` takes. -/
theorem jumpFreeOn_of_callClosed (cfg : SemCfg) {m : Module} (b : Bodies H W)
    (hm : CallClosed m S) :
    JumpFreeOn (sem cfg m.forJumps) (hooks cfg m b) (CallsIn S) (FramesIn S) :=
  jumpFreeOn_callClosed cfg m b hm.forJumps

end

section
variable {w : Who} {U : Outcome → Prop}

/-- **The calls into a set closed under the call graph, at `Mem`**: in a module that may jump
elsewhere, every call into `S` of `semJL` refines the same call of `m.forJumps`, and the converse.
Hypotheses: the call-graph predicate only. -/
theorem semJL_refines_callsIn (cfg : SemCfg) {m : Module} {S : FnId → Prop}
    (hm : CallClosed m S) (c : CallTarget) (hc : CallsIn S c) :
    RefinedBy U JumpRet (· = ·) (Module.call (H := Mem) cfg m.forJumps c)
      (callBig (semJL cfg m) c) :=
  semJL_refines_call_on cfg m _ _ (jumpFreeOn_of_callClosed cfg (bodies m) hm) c hc

theorem call_refines_semJL_callsIn (cfg : SemCfg) {m : Module} {S : FnId → Prop}
    (hm : CallClosed m S) (c : CallTarget) (hc : CallsIn S c) :
    RefinedBy U (fun r' r => JumpRet r r') (· = ·) (callBig (semJL (H := Mem) cfg m) c)
      (Module.call cfg m.forJumps c) :=
  call_refines_semJL_on cfg m _ _ (jumpFreeOn_of_callClosed cfg (bodies m) hm) c hc

end

/-! ## The bridge: on the calls into `S`, `m.forJumps` runs as `m`

`forJumps` changes the primitives' declarations (`attrs.returnsTwice`) and the `call`s of them, so
every reader of the module the semantics runs agrees on the two modules, except the blocks of a
function that calls a primitive directly (outside `S`) and `Call.targetRefusal?` at a primitive's
declaration (never the code of a call of `S`). -/

section
variable {ε σ E α β : Type}

/-- **A bind's continuation matters only at the values its first part returns.** -/
theorem bind_congr_ens {V : α → Prop} {x : SemM ε σ E α} {k₁ k₂ : α → SemM ε σ E β}
    (hx : Ensures V x) (h : ∀ a, V a → k₁ a = k₂ a) : x >>= k₁ = x >>= k₂ := by
  apply SemM.ext
  intro o s
  cases hr : x.run o s with
  | div d => rw [run_bind_div hr, run_bind_div hr]
  | ret l p =>
    obtain ⟨er | a, s₁⟩ := p
    · rw [run_bind_error hr, run_bind_error hr]
    · rw [run_bind_ok hr, run_bind_ok hr, h a (hx o s l a s₁ hr)]

end

/-- A function as `forJumps` leaves it. -/
def fjFn (m : Module) (fn : Func) : Func :=
  if m.usesJumps then
    { fn with blocks := fn.blocks.map fun b => { b with insts := b.insts.map (dropRTInst m) } }
  else fn

/-- A declaration as `forJumps` leaves it. -/
def fjDecl (m : Module) (dc : Decl) : Decl :=
  if m.usesJumps then
    if (primOf dc.name).isSome && dc.attrs.returnsTwice then
      { dc with attrs := { dc.attrs with returnsTwice := false } }
    else dc
  else dc

section
variable {m : Module} {fn : Func} {dc : Decl}

@[simp] theorem fjFn_ty : (fjFn m fn).ty = fn.ty := by unfold fjFn; split <;> rfl
@[simp] theorem fjFn_attrs : (fjFn m fn).attrs = fn.attrs := by unfold fjFn; split <;> rfl
@[simp] theorem fjFn_name : (fjFn m fn).name = fn.name := by unfold fjFn; split <;> rfl
@[simp] theorem fjFn_paramAttrs : (fjFn m fn).paramAttrs = fn.paramAttrs := by
  unfold fjFn; split <;> rfl
@[simp] theorem fjFn_retAttrs : (fjFn m fn).retAttrs = fn.retAttrs := by
  unfold fjFn; split <;> rfl
@[simp] theorem fjFn_cc : (fjFn m fn).cc = fn.cc := by unfold fjFn; split <;> rfl
@[simp] theorem fjDecl_ty : (fjDecl m dc).ty = dc.ty := by unfold fjDecl; split <;> (try split) <;> rfl
@[simp] theorem fjDecl_name : (fjDecl m dc).name = dc.name := by
  unfold fjDecl; split <;> (try split) <;> rfl
@[simp] theorem fjDecl_paramAttrs : (fjDecl m dc).paramAttrs = dc.paramAttrs := by
  unfold fjDecl; split <;> (try split) <;> rfl
@[simp] theorem fjDecl_retAttrs : (fjDecl m dc).retAttrs = dc.retAttrs := by
  unfold fjDecl; split <;> (try split) <;> rfl
@[simp] theorem fjDecl_cc : (fjDecl m dc).cc = dc.cc := by unfold fjDecl; split <;> (try split) <;> rfl
@[simp] theorem fjDecl_isEnvFrame : (fjDecl m dc).isEnvFrame = dc.isEnvFrame := by
  unfold fjDecl; split <;> (try split) <;> rfl
@[simp] theorem fjDecl_allocNew : (fjDecl m dc).attrs.allocNew = dc.attrs.allocNew := by
  unfold fjDecl; split <;> (try split) <;> rfl
@[simp] theorem fjDecl_allocZeroed : (fjDecl m dc).attrs.allocZeroed = dc.attrs.allocZeroed := by
  unfold fjDecl; split <;> (try split) <;> rfl
@[simp] theorem fjDecl_builtin? : (fjDecl m dc).builtin? = dc.builtin? := by
  unfold fjDecl; split <;> (try split) <;> rfl

theorem forJumps_funcs : m.forJumps.funcs = m.funcs.map (fjFn m) := by
  by_cases h : m.usesJumps
  · simp [Module.forJumps, fjFn, h]
  · have e : fjFn m = id := funext fun fn => by simp [fjFn, h]
    simp [Module.forJumps, h, e]

theorem forJumps_decls : m.forJumps.decls = m.decls.map (fjDecl m) := by
  by_cases h : m.usesJumps
  · simp [Module.forJumps, fjDecl, h]
  · have e : fjDecl m = id := funext fun dc => by simp [fjDecl, h]
    simp [Module.forJumps, h, e]

theorem forJumps_funcs_getElem? (f : FnId) : m.forJumps.funcs[f]? = (m.funcs[f]?).map (fjFn m) := by
  rw [forJumps_funcs, Array.getElem?_map]

theorem forJumps_decls_getElem? (d : DeclId) :
    m.forJumps.decls[d]? = (m.decls[d]?).map (fjDecl m) := by
  rw [forJumps_decls, Array.getElem?_map]

@[simp] theorem forJumps_target : m.forJumps.target = m.target := by
  unfold Module.forJumps; split <;> rfl

@[simp] theorem forJumps_globals : m.forJumps.globals = m.globals := by
  unfold Module.forJumps; split <;> rfl

theorem forJumps_mayRunThreads : m.forJumps.mayRunThreads = m.mayRunThreads := by
  simp [Module.mayRunThreads, forJumps_decls, Array.toList_map, List.any_map, Function.comp_def]

theorem forJumps_defers : m.forJumps.defers = m.defers := by
  simp [Module.defers, forJumps_decls, Array.toList_map, List.any_map, Function.comp_def]

end

section
variable {H : Type} [LHeap H] [Who] {m : Module} {β : Type}

omit [Who] in
theorem func?_forJumps_bind (g : FnId) (k : Func → MG H β) :
    (m.forJumps.func? g >>= k) = m.func? g >>= fun fn => k (fjFn m fn) := by
  unfold Module.func?
  rw [forJumps_funcs_getElem?]
  cases m.funcs[g]? with
  | some fn => simp only [Option.map_some, pure_bind]
  | none =>
    exact bind_congr_ens (V := fun _ => False) (ensures_throwIllFormed _) fun _ h => h.elim

omit [Who] in
theorem decl?_forJumps_bind (d : DeclId) (k : Decl → MG H β) :
    (m.forJumps.decl? d >>= k) = m.decl? d >>= fun dc => k (fjDecl m dc) := by
  unfold Module.decl?
  rw [forJumps_decls_getElem?]
  cases m.decls[d]? with
  | some dc => simp only [Option.map_some, pure_bind]
  | none =>
    exact bind_congr_ens (V := fun _ => False) (ensures_throwIllFormed _) fun _ h => h.elim

end

/-! ### The readers that agree on every input -/

section
variable {H : Type} [LHeap H] [Who] {m : Module}

omit [Who] in
theorem codeTy_forJumps (code : Code) : (codeTy m.forJumps code : MG H FnTy) = codeTy m code := by
  cases code <;> simp only [codeTy, func?_forJumps_bind, decl?_forJumps_bind, fjFn_ty, fjDecl_ty]

omit [Who] in
theorem callConv_forJumps (code : Code) : code.callConv m.forJumps = code.callConv m := by
  cases code with
  | fn f => cases h : m.funcs[f]? <;> simp [Code.callConv, forJumps_funcs_getElem?, h]
  | decl d => cases h : m.decls[d]? <;> simp [Code.callConv, forJumps_decls_getElem?, h]
  | block => rfl

omit [Who] in
theorem knrOk_forJumps (c : Call) (t : FnTy) (cc : Option CallConv) :
    c.knrOk m.forJumps t cc = c.knrOk m t cc := by
  simp [Call.knrOk]

theorem resolve_forJumps (ρ : Env) (c : Call) (callee : Callee) :
    (callee.resolve m.forJumps ρ c : MG H (Code ⊕ String)) = callee.resolve m ρ c := by
  unfold Callee.resolve
  simp only [codeTy_forJumps, callConv_forJumps, knrOk_forJumps]

omit [Who] in
theorem paramAttrs_forJumps (code : Code) :
    (code.paramAttrs m.forJumps : MG H (List ParamAttrs)) = code.paramAttrs m := by
  cases code <;> simp only [Code.paramAttrs, func?_forJumps_bind, decl?_forJumps_bind,
    fjFn_paramAttrs, fjDecl_paramAttrs]

omit [Who] in
theorem retAttrs_forJumps (code : Code) :
    (code.retAttrs m.forJumps : MG H ParamAttrs) = code.retAttrs m := by
  cases code <;> simp only [Code.retAttrs, func?_forJumps_bind, decl?_forJumps_bind,
    fjFn_retAttrs, fjDecl_retAttrs]

omit [Who] in
theorem targetRetAttrs_forJumps (t : CallTarget) :
    (t.retAttrs m.forJumps : MG H ParamAttrs) = t.retAttrs m := by
  simp only [CallTarget.retAttrs, retAttrs_forJumps]

omit [Who] in
theorem envDecl_forJumps (code : Code) : code.envDecl m.forJumps = code.envDecl m := by
  cases code with
  | decl d => cases h : m.decls[d]? <;> simp [Code.envDecl, forJumps_decls_getElem?, h]
  | _ => rfl

omit [Who] in
theorem declParams_forJumps (code : Code) : code.declParams m.forJumps = code.declParams m := by
  cases code with
  | fn f => cases h : m.funcs[f]? <;> simp [Code.declParams, forJumps_funcs_getElem?, h]
  | decl d => cases h : m.decls[d]? <;> simp [Code.declParams, forJumps_decls_getElem?, h]
  | block => rfl

omit [Who] in
theorem calleeLate_forJumps (args : List Val) (site : Bool) (code : Code) :
    CalleeLate.of m.forJumps args site code = CalleeLate.of m args site code := by
  cases code with
  | fn f => cases h : m.funcs[f]? <;> simp [CalleeLate.of, forJumps_funcs_getElem?, h]
  | decl d => cases h : m.decls[d]? <;> simp [CalleeLate.of, forJumps_decls_getElem?, h]
  | block => rfl

omit [Who] in
theorem nosyncLate_forJumps (i : Inst) : (nosyncLate m.forJumps i : MG H Unit) = nosyncLate m i := by
  unfold nosyncLate
  simp only [forJumps_mayRunThreads, forJumps_defers]

omit [Who] in
theorem enterActive_forJumps (f : FnId) : (enterActive m.forJumps f : MG H Unit) = enterActive m f := by
  unfold enterActive
  simp only [func?_forJumps_bind, fjFn_attrs, fjFn_name]

omit [Who] in
theorem mangledType?_forJumps (g : GlobalId) : Eh.mangledType? m.forJumps g = Eh.mangledType? m g := by
  simp only [Eh.mangledType?, forJumps_globals]

omit [Who] in
theorem typeInfoVtable?_forJumps (g : GlobalId) :
    Eh.typeInfoVtable? m.forJumps g = Eh.typeInfoVtable? m g := by
  unfold Module.forJumps; split <;> rfl

omit [Who] in
theorem catches_forJumps (h t : GlobalId) :
    (Eh.catches m.forJumps h t : MG H Bool) = Eh.catches m h t := by
  unfold Eh.catches
  simp only [mangledType?_forJumps, Eh.catchesOnlyExactly, Eh.caughtOnlyExactly, typeInfoVtable?_forJumps,
    forJumps_globals]
  rfl

omit [Who] in
theorem firstCatch_forJumps (t : GlobalId) (cs : List CatchClause) :
    (Eh.firstCatch m.forJumps t cs : MG H (Option CatchClause)) = Eh.firstCatch m t cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp only [Eh.firstCatch, catches_forJumps, ih]

theorem adjustedFor_forJumps (p : Ptr) (c : CatchClause) :
    (Eh.adjustedFor m.forJumps p c : MG H Val) = Eh.adjustedFor m p c := by
  cases c <;> simp only [Eh.adjustedFor, mangledType?_forJumps]

theorem landing?_forJumps (lp : LandingPad) (e : Val) :
    (Eh.landing? m.forJumps lp e : MG H (Option Val)) = Eh.landing? m lp e := by
  unfold Eh.landing?
  simp only [firstCatch_forJumps, adjustedFor_forJumps]

theorem padFor_forJumps (fn : Func) (k : RetK) (e : Val) :
    (padFor m.forJumps fn k e : MG H (Option (Jump × Val))) = padFor m fn k e := by
  unfold padFor
  simp only [landing?_forJumps]

theorem vaPrep_fjFn (fn : Func) (args : List Val) (ins) :
    (vaPrep (fjFn m fn) args ins : MG H VaPrep) = vaPrep fn args ins := by
  unfold fjFn; split <;> rfl

theorem initFn_forJumps (cfg : SemCfg) (f : FnId) (args : List Val) (site : FnAttrs) :
    (initFn cfg m.forJumps f args site : MG H FnFrame) = initFn cfg m f args site := by
  unfold initFn
  simp only [func?_forJumps_bind, enterActive_forJumps, fjFn_ty, fjFn_paramAttrs, fjFn_attrs]

theorem vaInit_forJumps (cfg : SemCfg) (f : FnId) (args : List Val) (site : FnAttrs) :
    (vaInit cfg m.forJumps f args site : MG H FnFrame) = vaInit cfg m f args site := by
  unfold vaInit
  simp only [func?_forJumps_bind, initFn_forJumps, vaPrep_fjFn, fjFn_ty]

end

/-! ### The steps of `S`'s frames -/

section
variable {H : Type} [LHeap H] [Who] {m : Module} {S : FnId → Prop}

/-- A call of `S`'s code starts the same call in both modules: its callee is a function, never a
primitive's declaration, so `Call.targetRefusal?` reads no attribute `forJumps` changes. -/
theorem beginCall_forJumps (cfg : SemCfg) (fn : Func) (ρ : Env) (c : Call)
    (h : CalleeIn S c.callee) :
    (beginCall cfg m.forJumps fn ρ c : MG H (CallTarget ⊕ Val)) = beginCall cfg m fn ρ c := by
  unfold beginCall
  split
  · rfl
  · simp only [resolve_forJumps, codeTy_forJumps, paramAttrs_forJumps, retAttrs_forJumps,
      envDecl_forJumps, declParams_forJumps]
    refine bind_congr_ens (ensures_resolve m ρ c h) fun r hr => ?_
    rcases r with code | why
    · obtain ⟨g, rfl, -⟩ := hr
      rfl
    · rfl

/-- **A step of a frame of `S` is the same in both modules.** -/
theorem fnStep_forJumps (cfg : SemCfg) (hm : CallClosed m S) (fr : FnFrame) (hS : S fr.fn) :
    (fnStep cfg m.forJumps fr : MG H StepRes) = fnStep cfg m fr := by
  unfold fnStep
  rw [forJumps_func?_of_callClosed hm hS]
  simp only [nosyncLate_forJumps, targetRetAttrs_forJumps, calleeLate_forJumps, forJumps_target]
  refine bind_congr_ens (ensures_func? m fr.fn) fun fn hfn => ?_
  refine bind_congr_ens (ensures_block? fn fr.blk) fun b hb => ?_
  split
  · rename_i c hc
    rw [beginCall_forJumps cfg fn _ c (hm.calls fr.fn fn hS hfn b hb c (List.mem_of_getElem? hc))]
  · rfl
  · rfl
  · split
    all_goals first
      | (rename_i c n u ht
         rw [beginCall_forJumps cfg fn _ c (hm.invokes fr.fn fn hS hfn b hb c n u ht)])
      | rfl

/-- **Resuming a frame of `S` is the same in both modules.** -/
theorem fnResume_forJumps (hm : CallClosed m S) (fr : FnFrame) (hS : S fr.fn) (r : Ret) :
    (fnResume m.forJumps fr r : MG H (CallFrame ⊕ Ret)) = fnResume m fr r := by
  unfold fnResume
  rw [forJumps_func?_of_callClosed hm hS]
  simp only [padFor_forJumps]

/-- **A call into `S` starts the same frame in both modules.** -/
theorem init_forJumps (cfg : SemCfg) (c : CallTarget) (hc : CallsIn S c) :
    ((sem cfg m.forJumps).init c : MG H CallFrame) = (sem cfg m).init c := by
  obtain ⟨g, hg, -⟩ := hc
  show IR.init cfg m.forJumps c = IR.init cfg m c
  unfold IR.init
  rw [hg]
  simp only [func?_forJumps_bind, fjFn_attrs, fjFn_ty, vaInit_forJumps, initFn_forJumps]

end

/-! ### Two frame semantics that agree on `Q` and `P` -/

section
variable {ε σ E C Fr R : Type} [HasTicks σ] {U : ε → Prop}

/-- **Two frame semantics that agree on calls `Q` and frames `P` refine each other there**: `F`
keeps `Q` and `P` (what its steps return), `G`'s `init`, `fstep` and `resume` are `F`'s on them,
and `F` is relocatable; then `F` refines `G` frame-wise, with the same calls, frames and results. -/
theorem frameRefinedBy_of_agree {F G : FrameSem (SemM ε σ E) C Fr R} (Q : C → Prop)
    (P : Fr → Prop) (hi : ∀ c, Q c → Ensures P (F.init c))
    (hf : ∀ fr, P fr → Ensures (StepOK Q P) (F.fstep fr))
    (hr : ∀ fr r, P fr → Ensures (ResumeOK P) (F.resume fr r))
    (ei : ∀ c, Q c → G.init c = F.init c) (ef : ∀ fr, P fr → G.fstep fr = F.fstep fr)
    (er : ∀ fr r, P fr → G.resume fr r = F.resume fr r)
    (ri : ∀ c, Reloc (F.init c)) (rf : ∀ fr, Reloc (F.fstep fr))
    (rr : ∀ fr r, Reloc (F.resume fr r)) :
    FrameRefinedBy (JumpCall Q) (fun f f' => f = f' ∧ P f) (· = ·) U (· = ·) F G where
  init c c' hc := by
    obtain ⟨rfl, hc⟩ := hc
    have := refines_bind_pure (U := U) (Rv := fun f f' => f = f' ∧ P f) (k := pure) (g := id)
      (hi c hc) (fun _ _ => rfl) fun _ ha => ⟨rfl, ha⟩
    rw [ei c hc]
    rwa [bind_pure] at this
  fstep f f' hff := by
    obtain ⟨rfl, hP⟩ := hff
    have := refines_bind_pure (U := U)
      (Rv := FrameStepRel (JumpCall Q) (fun f f' => f = f' ∧ P f) (· = ·)) (k := pure) (g := id)
      (hf f hP) (fun _ _ => rfl) (by
      rintro (g | r | ⟨c, g⟩) ha
      · exact ⟨rfl, ha⟩
      · exact rfl
      · exact ⟨⟨rfl, ha.1⟩, rfl, ha.2⟩)
    rw [ef f hP]
    rwa [bind_pure] at this
  resume f f' r r' hff hrr := by
    obtain ⟨rfl, hP⟩ := hff
    subst hrr
    have := refines_bind_pure (U := U) (Rv := SumRel (fun f f' => f = f' ∧ P f) (· = ·))
      (k := pure) (g := id) (hr f r hP) (fun _ _ => rfl) (by
      rintro (g | q) ha
      · exact ⟨rfl, ha⟩
      · exact rfl)
    rw [er f r hP]
    rwa [bind_pure] at this
  reloc_init := ri
  reloc_fstep := rf
  reloc_resume := rr

end

/-! ### The bridge -/

section
variable {w : Who} {U : Outcome → Prop} {m : Module} {S : FnId → Prop}

/-- `sem` of a module whose set `S` is closed agrees with `sem` of another that runs `S`'s frames
the same, and is refined by it on the calls into `S`. -/
theorem frameRefinedBy_forJumps (cfg : SemCfg) {m₁ m₂ : Module} (hm : CallClosed m₁ S)
    (ei : ∀ c, CallsIn S c → (sem (H := Mem) cfg m₂).init c = (sem cfg m₁).init c)
    (ef : ∀ f : FnFrame, S f.fn → (fnStep (H := Mem) cfg m₂ f) = fnStep cfg m₁ f)
    (er : ∀ (f : FnFrame) r, S f.fn → (fnResume (H := Mem) m₂ f r) = fnResume m₁ f r) :
    FrameRefinedBy (JumpCall (CallsIn S)) (fun f f' => f = f' ∧ FramesIn S f) (· = ·) U (· = ·)
      (sem (H := Mem) cfg m₁) (sem cfg m₂) := by
  have hJ := jumpFreeOn_callClosed (H := Mem) cfg m₁ (bodies m₁) hm
  refine frameRefinedBy_of_agree _ _ hJ.init hJ.fstep hJ.resume ei ?_ ?_
    (semRelocMem cfg m₁).init (semRelocMem cfg m₁).fstep (semRelocMem cfg m₁).resume
  · rintro (f | e) hP
    · exact ef f hP
    · exact hP.elim
  · rintro (f | e) r hP
    · exact er f r hP
    · exact hP.elim

/-- **On the calls into a closed set `S`, `m.forJumps` refines `m`**: the module the wrapper runs
agrees with the original on every call that reaches no primitive, the values and the states equal.
-/
theorem forJumps_refines_call_on (cfg : SemCfg) (hm : CallClosed m S) (c : CallTarget)
    (hc : CallsIn S c) :
    RefinedBy U (· = ·) (· = ·) (Module.call (H := Mem) cfg m c) (Module.call cfg m.forJumps c) :=
  refines_callBig (frameRefinedBy_forJumps cfg hm (fun c hc => init_forJumps cfg c hc)
    (fun f hS => fnStep_forJumps cfg hm f hS) (fun f r hS => fnResume_forJumps hm f hS r)) c c
    ⟨rfl, hc⟩

/-- **The converse: `m` refines `m.forJumps`** on the calls into a closed set `S`. -/
theorem call_refines_forJumps_on (cfg : SemCfg) (hm : CallClosed m S) (c : CallTarget)
    (hc : CallsIn S c) :
    RefinedBy U (· = ·) (· = ·) (Module.call (H := Mem) cfg m.forJumps c) (Module.call cfg m c) :=
  refines_callBig (frameRefinedBy_forJumps cfg hm.forJumps
    (fun c hc => (init_forJumps cfg c hc).symm) (fun f hS => (fnStep_forJumps cfg hm f hS).symm)
    (fun f r hS => (fnResume_forJumps hm f hS r).symm)) c c ⟨rfl, hc⟩

/-- **A call into a closed set, from the original module to the jump semantics**: every call into
`S` of `semJL` refines the same call of `m` itself, not of `m.forJumps`. A triple proved of
`Module.call cfg m c` carries to the jump semantics (`triple_of_refines`). -/
theorem semJL_refines_call_of_callClosed (cfg : SemCfg) (hm : CallClosed m S) (c : CallTarget)
    (hc : CallsIn S c) :
    RefinedBy U JumpRet (· = ·) (Module.call (H := Mem) cfg m c) (callBig (semJL cfg m) c) :=
  refines_trans (fun a _ h => ⟨a, rfl, h⟩) (fun _ _ _ h₁ h₂ => h₁ ▸ h₂) (fun _ _ _ h₁ h₂ => h₁ ▸ h₂)
    (forJumps_refines_call_on cfg hm c hc) (semJL_refines_callsIn cfg hm c hc)

/-- **The converse**: every call into `S` of `m` refines the same call of `semJL`. -/
theorem call_refines_semJL_of_callClosed (cfg : SemCfg) (hm : CallClosed m S) (c : CallTarget)
    (hc : CallsIn S c) :
    RefinedBy U (fun r' r => JumpRet r r') (· = ·) (callBig (semJL (H := Mem) cfg m) c)
      (Module.call cfg m c) :=
  refines_trans (fun a _ h => ⟨a, rfl, h⟩) (fun _ _ _ h₁ h₂ => h₂ ▸ h₁) (fun _ _ _ h₁ h₂ => h₁ ▸ h₂)
    (call_refines_semJL_callsIn cfg hm c hc) (call_refines_forJumps_on cfg hm c hc)

end

end LLVM2Lean.IR.Sjlj
