import Equiv.Whole.UBFreeOracleIndepAStepTriv
import Equiv.Whole.UBFreeOracleIndepAStep
import Equiv.Whole.UBFreeOracleIndepBEnv
import Equiv.Whole.UBFreeOracleIndepAAux
import Equiv.Whole.UBFreeOracleIndepAStack

/-!
# Oracle independence (A): the `.alloc` piece `StepSimAOn .alloc`

`StepSimAOn .alloc` (`UBFreeOracleIndepAStepKind`) covers two machine states:

| machine state | computation | here |
|---|---|---|
| `.exec (.fn fr) st` at an `alloca` | `fnStep {} m fr` = `allocaStep` then the frame's next pc | `runSim_alloca` (proved) |
| `.exec (.env e) st`, `e.exit = none`, a declaration named `malloc` | `envStep {} m e` | `EnvMallocSimAStmt`: `envMallocSimA` (proved) |
| `.exec (.env e) st`, `e.exit = none`, a declaration named `free` | `envStep {} m e` | `EnvFreeSimAStmt`: `envFreeSimA_of` (proved from `Mem.Wf` along `ReachL`, `hW` = `UBFreeOracleIndepAAux.wf_of_reach_F4`; premise `FreeArgOff0`) |

`EnvAllocSimAStmt` is `EnvMallocSimAStmt ∧ EnvFreeSimAStmt`. The free half takes `FreeArgOff0` (the
argument of an acting `free` is at offset 0) at the configuration reached at `o`; its statement
over all reached configurations, `FreeArgOff0Stmt`, is the env-frame corollary of
`RootOff0`. `stepSimA_alloc_of` takes both; `stepSimA_alloc_of_free` has the `malloc`
half discharged (`envMallocSimA`), so it takes `EnvFreeSimAStmt` and `FreeArgOff0Stmt` only. `stepSimA_alloc_of_wf` has both halves
discharged and takes `hW` and `FreeArgOff0Stmt`; `stepSimA_alloc_of_rootOff` discharges `hW` by
`UBFreeOracleIndepAAux`'s `wf_of_reach_F4` at `UBFreeOracleIndepAStack`'s `resumeF4_of_reach` and takes `FreeArgOff0Stmt` only.

**`realloc` is outside F4.** `realloc(p, 0)` is a second `Libc.freeChecked` site, but an F4 module
declares only the built-ins `malloc`, `free`, `puts` and `putchar` (`DeclsBuiltin`,
`FragmentF4.lean:3416`), and `stepKind` classes as `.alloc` only declarations named `malloc` or
`free`. So no `realloc` arm is needed here.

`RunSim Rv x y o s s'` is one computation run at oracle `o` from `s` and at `Orc.zero` from `s'`:
`oom` on one side, or the same events, `Rv`-related results (`ResRelU`) and renamed end states
(`StRen`). `stepSim_of_run` turns a `RunSim Eq` of `mstep` into the conclusion of `StepSimAOn`.
`RunSim`, `RunSim.map`, `route_rel` and `stepSim_of_run` are the same as in
`UBFreeOracleIndepAStepCall`.

The `alloca` arm: in an F4 module (`InF4L`) the instruction is in F4 (`blockL4_of`), so its count
is an F4 operand, which `RS.opdEval` evaluates the same on both sides (`cblind_of_constL4`), and
`RS.allocaStep` does the rest.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepAlloc
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAAssemble Equiv.Whole.UBFreeOracleIndepACompose
open Equiv.Whole.UBFreeOracleIndepAStepKind Equiv.Whole.UBFreeOracleIndepAStepTriv
open Equiv.Whole.UBFreeOracleIndepAAlloc
set_option autoImplicit false

def RunSim {α β : Type} (Rv : α → β → Prop) (x : M α) (y : M β) (o : Orc) (s s' : St) : Prop :=
  ∀ (l : List Event) (r : Except Outcome α) (t : St), x.run o s = .ret l (r, t) →
    r = .error .oom ∨ (∃ l' t', y.run Orc.zero s' = .ret l' (.error .oom, t')) ∨
    ∃ r' t', y.run Orc.zero s' = .ret l (r', t') ∧ ResRelU Rv r r' ∧ StRen t t'

theorem RunSim.of_RS {α β : Type} {Rv : α → β → Prop} {x : M α} {y : M β} (h : RS Rv x y)
    {o : Orc} {s s' : St} (hs : StRen s s') : RunSim Rv x y o s s' := by
  intro l r t hx
  rcases h o Orc.zero s s' l r t hs hx with h1 | h1 | ⟨r', t', h1, hR, hT⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨r', t', h1, ResRelU.of_ResRel hR, hT⟩)

theorem RunSim.map {α β γ δ : Type} {Rv : α → β → Prop} {Rw : γ → δ → Prop} {x : M α} {y : M β}
    {o : Orc} {s s' : St} {f : α → γ} {g : β → δ} (h : RunSim Rv x y o s s')
    (hfg : ∀ a b, Rv a b → Rw (f a) (g b)) : RunSim Rw (f <$> x) (g <$> y) o s s' := by
  intro l r t hr
  rw [SemM.run_map] at hr
  generalize hx : x.run o s = rx at hr
  cases rx with
  | div d => cases hr
  | ret l0 p =>
    obtain ⟨r0, t0⟩ := p
    rw [T.map_ret] at hr
    injection hr with hl hp
    injection hp with hr ht
    subst hl ht hr
    rcases h l0 r0 t0 hx with h1 | ⟨l', t', h1⟩ | ⟨r', t', h1, hR, hT⟩
    · left; subst h1; rfl
    · right; left; exact ⟨l', t', by rw [SemM.run_map, h1, T.map_ret]; rfl⟩
    · right; right
      refine ⟨r'.map g, t', by rw [SemM.run_map, h1, T.map_ret], ?_, hT⟩
      cases r0 <;> cases r' <;> first | exact hR | exact (hR.elim) | exact hfg _ _ hR

theorem route_rel {r r' : Except Outcome (MState CallTarget CallFrame Ret ⊕ Ret)}
    {t t' : St} (hR : ResRelU Eq r r') (hT : StRen t t') :
    StepRelA (FVM.route (r, t)) (FVM.route (r', t')) := by
  rcases r with e | (a | b) <;> rcases r' with e' | (a' | b') <;>
    simp only [ResRelU, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hR <;>
    first | exact hR.elim | skip
  · exact ⟨hR, hT⟩
  · subst hR; exact ⟨rfl, hT⟩
  · subst hR; exact ⟨rfl, hT⟩

/-- **A machine step from a simulation of its `mstep` run.** -/
theorem stepSim_of_run {m : Module} {o : Orc} {x x' : MCfg}
    (hR : RunSim Eq (haveI : Who := Who.main;
        (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main;
        (mstep (sem {} m) x'.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))) o x.2 x'.2)
    (l : List Event) (y : MCfg ⊕ MEnd) (hy : machineT {} m o x = .ret l y) :
    (∃ s, y = .inr (.error .oom, s)) ∨
      (∃ l' s', machineT {} m Orc.zero x' = .ret l' (.inr (.error .oom, s'))) ∨
      ∃ y', machineT {} m Orc.zero x' = .ret l y' ∧ StepRelA y y' := by
  unfold machineT SemM.cstep at hy ⊢
  generalize hx : (haveI : Who := Who.main;
    (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))).run o x.2 = rx at hy
  cases rx with
  | div d => cases hy
  | ret l0 p =>
    obtain ⟨r0, t0⟩ := p
    rw [T.map_ret] at hy
    injection hy with hl hp
    subst hl hp
    rcases hR l0 r0 t0 hx with h1 | ⟨l', t', h1⟩ | ⟨r', t', h1, hRR, hT⟩
    · left; subst h1; exact ⟨t0, rfl⟩
    · right; left; exact ⟨l', t', by rw [h1, T.map_ret]; rfl⟩
    · right; right
      exact ⟨_, by rw [h1, T.map_ret], route_rel hRR hT⟩


theorem fnStep_alloca_eq {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {t : Ty} {cw : Nat}
    {count : Opd} {align : Nat} {sd : Bool}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.alloca t cw count align sd)) :
    (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)) =
      (haveI : Who := Who.main; (do
        let v ← LLVM2Lean.IR.allocaStep {} fr.env (allocaStatic fr.blk count) sd t cw count align
        return .inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v }) : M StepRes)) := by
  simp only [fnStep, Module.func?, hf, pure_bind, Func.block?, hb, hi]

/-- **The `alloca` arm**: `fnStep` at an F4 `alloca` (count a local or a blind constant). -/
theorem runSim_alloca {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {t : Ty} {cw : Nat}
    {count : Opd} {align : Nat} {sd : Bool}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.alloca t cw count align sd))
    (hc : Equiv.Corr.opdL4 count = true) {o : Orc} {s s' : St} (hs : StRen s s') :
    RunSim Eq (haveI : Who := Who.main; (fnStep {} m fr : M StepRes))
      (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)) o s s' := by
  rw [fnStep_alloca_eq hf hb hi]
  letI : Who := Who.main
  refine RunSim.of_RS (RS.bind (RS.allocaStep _ _ _ _ _ _ _ _ (RS.opdEval count ?_))
    fun v v' hv => ?_) hs
  · intro k hk; subst hk
    exact cblind_of_constL4 k hc
  · subst hv; exact RS.pure rfl

/-- **`envStep` of an acting built-in frame** named `name` (`malloc` or `free`, kind `.alloc`) at
the two oracles, from configurations `x` (reached at `o`) and `x'` (reached at `Orc.zero`) with the
same machine state, under the extra premise `H x` (`True` for `malloc`, `FreeArgOff0 m x` for
`free`). The premises are otherwise `StepSimAOn`'s. -/
def EnvSimAOn (name : String) (H : Module → MCfg → Prop) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String), UBFreeF4.Setting p m file →
    ∀ (f : FnId) (args : M (List Val)), startL m file = some (f, args) →
    ∀ (o : Orc), LibOk m file o →
    ∀ (x x' : MCfg), ReachL m f args o x → ReachL m f args Orc.zero x' →
      StRen x.2 x'.2 → InvOwn4 x → InvOwn4 x' → H m x →
      ∀ (e : EnvFrame) (st : List CallFrame), x.1 = .exec (.env e) st → x'.1 = .exec (.env e) st →
      e.exit = none → ∀ (dc : Decl), m.decls[e.decl]? = some dc → dc.name = name →
      RunSim Eq (haveI : Who := Who.main; (envStep {} m e : M StepRes))
        (haveI : Who := Who.main; (envStep {} m e : M StepRes)) o x.2 x'.2

/-- **The `free` argument is a root at offset 0**, at an acting `free` env frame: the env-frame
form of `RootOff0`, whose frame-level invariant covers the caller's operand
before the call step builds `e.args`. -/
def FreeArgOff0 (m : Module) (x : MCfg) : Prop :=
  ∀ e st, x.1 = .exec (.env e) st → e.exit = none → ∀ dc, m.decls[e.decl]? = some dc →
    dc.name = "free" → ∀ q, e.args.head? = some (.ptr (.val q)) → q.off = 0

/-- `FreeArgOff0` at every configuration reached at `o` (`invOwn4_stmt`'s binders): the corollary
of `rootOff0_stmt` this piece consumes. Open here. -/
def FreeArgOff0Stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String), UBFreeF4.Setting p m file →
    ∀ (f : FnId) (args : M (List Val)), startL m file = some (f, args) →
    ∀ (o : Orc), LibOk m file o →
    ∀ (x : MCfg), ReachL m f args o x → FreeArgOff0 m x

/-- The `malloc` half. -/
def EnvMallocSimAStmt : Prop := EnvSimAOn "malloc" fun _ _ => True

/-- The `free` half, with the offset-0 premise (`FreeArgOff0`); the `Placed` side condition of
`deallocArg_root`/`_placed` comes from `InvOwn4`'s `MemJ4` (`UBFreeOracleIndepAAux`'s `Wf`). -/
def EnvFreeSimAStmt : Prop := EnvSimAOn "free" FreeArgOff0

/-- **`envStep` of an acting `malloc`/`free` frame**: both halves. -/
def EnvAllocSimAStmt : Prop := EnvMallocSimAStmt ∧ EnvFreeSimAStmt

/-- An instruction of kind `.alloc` is an `alloca`. -/
theorem alloca_of_kind (i : Inst) (h : instKind i = .alloc) :
    ∃ t cw count align sd, i = .alloca t cw count align sd := by
  cases i <;> simp only [instKind, reduceCtorEq] at h
  · exact ⟨_, _, _, _, _, rfl⟩
  · rename_i c; split at h <;> cases h

/-- **`StepSimAOn .alloc` from the environment arm**: the `alloca` arm is proved here
(`runSim_alloca`). -/
theorem stepSimA_alloc_of (hE : EnvAllocSimAStmt) (hR : FreeArgOff0Stmt) :
    StepSimAOn .alloc := by
  intro p m file hs _ f args hst o hl x x' hx hx' h1 hk hr hi hi' l y hy
  have hm : Equiv.Corr.InF4L m :=
    Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 p hs.1) hs.1 hs.2.1 hs.2.2.1
  refine stepSim_of_run ?_ l y hy
  have hM := hE.1 p m file hs f args hst o hl x x' hx hx' hr hi hi' trivial
  have hF := hE.2 p m file hs f args hst o hl x x' hx hx' hr hi hi' (hR p m file hs f args hst o hl x hx)
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := x'
  simp only at h1 hk hM hF ⊢
  subst h1
  match x1, hk, hM, hF with
  | .exec (.fn fr) st, hk, _, _ =>
    simp only [stepKind] at hk
    split at hk
    · cases hk
    · rename_i fn hf
      split at hk
      · cases hk
      · rename_i b hb
        split at hk
        · rename_i i hi
          obtain ⟨t, cw, count, align, sd, rfl⟩ := alloca_of_kind i hk
          have hB := blockL4_of hm (Array.mem_of_getElem? hf) (Array.mem_of_getElem? hb)
          have h1 := List.all_eq_true.mp hB.1 _ (List.mem_of_getElem? hi)
          simp only [Equiv.Corr.instL4, Bool.and_eq_true] at h1
          exact (runSim_alloca hf hb hi h1.1.2 hr).map fun _ _ h => h ▸ rfl
        · revert hk; cases b.term <;> simp [termKind]
  | .exec (.env e) st, hk, hM, hF =>
    simp only [stepKind] at hk
    split at hk
    · cases hk
    · rename_i hx
      have hx : e.exit = none := by simpa using hx
      split at hk
      · rename_i dc hd
        split at hk
        · rename_i hn
          rcases hn with hn | hn
          · exact (hM e st rfl rfl hx dc hd hn).map fun _ _ h => h ▸ rfl
          · exact (hF e st rfl rfl hx dc hd hn).map fun _ _ h => h ▸ rfl
        · cases hk
      · cases hk
  | .call _ _, hk, _, _ => simp [stepKind] at hk
  | .ret _ [], hk, _, _ => simp [stepKind] at hk
  | .ret _ (_ :: _), hk, _, _ => simp [stepKind] at hk


/-! ## The `malloc` half: `RSE`

`RSE Rv x y` is `RS` restricted to oracles whose allocation answers are never `1` (`LibOk`'s first
half, so every allocation succeeds on both sides) and whose environment answers agree (`LibOk`'s
second half, at `o` and at `Orc.zero`). `RSL` (c3) and `SelfR (fun _ => True)` steps embed in it,
`RSE.bind` composes, and `RunSim.of_RSE` instantiates it at `o` and `Orc.zero`. The `malloc` arm of
`envStep` is then walked as `UBFreeOracleIndepBEnv.selfA_envStep_builtin` walks `puts`: the prelude
(`selfT_prelude`), the built-in under its limits (`RSE.withLimits`, with `natArg`, `RSL.heapAlloc`
and `errnoSet`), `builtinResult`, `Libc.pending` and the result arms. -/

def RSE {α β : Type} (Rv : α → β → Prop) (x : M α) (y : M β) : Prop :=
  ∀ (o o' : Orc) (s s' : St) (l : List Event) (r : Except Outcome α) (t : St),
    (∀ n, o.int n ≠ 1) → (∀ n, o'.int n ≠ 1) → o.env = o'.env →
    StRen s s' → x.run o s = .ret l (r, t) →
      r = .error .oom ∨ (∃ l' t', y.run o' s' = .ret l' (.error .oom, t')) ∨
      ∃ r' t', y.run o' s' = .ret l (r', t') ∧ ResRelU Rv r r' ∧ StRen t t'

theorem RSE.of_RSL {α β : Type} {Rv : α → β → Prop} {x : M α} {y : M β} (h : RSL Rv x y) :
    RSE Rv x y := by
  intro o o' s s' l r t ho ho' _ hs hx
  rcases h o o' s s' l r t ho ho' hs hx with h1 | h1 | ⟨r', t', h1, hR, hT⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨r', t', h1, ResRelU.of_ResRel hR, hT⟩)

section
variable [Who]
set_option linter.unusedSectionVars false

theorem RSE.of_RS {α β : Type} {Rv : α → β → Prop} {x : M α} {y : M β} (h : RS Rv x y) :
    RSE Rv x y := RSE.of_RSL (RSL.of_RS h)


theorem RSE.pure {α β : Type} {Rv : α → β → Prop} {a : α} {b : β} (h : Rv a b) :
    RSE Rv (Pure.pure a : M α) (Pure.pure b) := RSE.of_RS (RS.pure h)

theorem RSE.throw {α β : Type} {Rv : α → β → Prop} (e : Outcome) :
    RSE Rv (throw e : M α) (throw e : M β) := RSE.of_RS (RS.throw e)

theorem RSE.of_selfT {α : Type} {x : M α} (h : SelfR (fun _ => True) x) : RSE Eq x x :=
  fun o o' s s' l r t _ _ he hs hx => RSI.toRS h o o' s s' l r t he trivial trivial hs hx


theorem RSE.bind {α β γ δ : Type} {Rv : α → β → Prop} {Rw : γ → δ → Prop} {x : M α} {y : M β}
    {f : α → M γ} {g : β → M δ} (hx : RSE Rv x y) (hf : ∀ a b, Rv a b → RSE Rw (f a) (g b)) :
    RSE Rw (x >>= f) (y >>= g) := by
  intro o o' s s' l r t ho ho' he hs h
  cases hxr : x.run o s with
  | div d => rw [run_bind_div hxr] at h; cases h
  | ret l1 p =>
    obtain ⟨r1, t1⟩ := p
    rcases hx o o' s s' l1 r1 t1 ho ho' he hs hxr with hoom | ⟨l', t', hy⟩ | ⟨r', t', hy, hR, ht⟩
    · subst hoom; rw [run_bind_error hxr] at h; cases h; exact .inl rfl
    · exact .inr (.inl ⟨l', t', run_bind_error hy⟩)
    · cases r1 with
      | error e =>
        cases r' with
        | ok _ => exact hR.elim
        | error e' =>
          rw [run_bind_error hxr] at h; cases h
          exact .inr (.inr ⟨_, _, run_bind_error hy, hR, ht⟩)
      | ok a =>
        cases r' with
        | error _ => exact hR.elim
        | ok b =>
          rw [run_bind_ok hxr] at h
          obtain ⟨l2, h2, rfl⟩ := T.prepend_eq_ret h
          rcases hf a b hR o o' t1 t' l2 r t ho ho' he ht h2 with hoom | ⟨l'', t'', hg⟩ |
            ⟨r'', t'', hg, hR', ht'⟩
          · exact .inl hoom
          · exact .inr (.inl ⟨_, _, by rw [run_bind_ok hy, hg]; rfl⟩)
          · exact .inr (.inr ⟨r'', t'', by rw [run_bind_ok hy, hg]; rfl, hR', ht'⟩)

theorem RunSim.of_RSE {α β : Type} {Rv : α → β → Prop} {x : M α} {y : M β} (h : RSE Rv x y)
    {m : Module} {file : String} {o : Orc} (hl : LibOk m file o) {s s' : St} (hs : StRen s s') :
    RunSim Rv x y o s s' := fun l r t hx =>
  h o Orc.zero s s' l r t hl.1 (libOk_zero m file).1
    (funext fun n => (hl.2 n).trans ((libOk_zero m file).2 n).symm) hs hx

theorem selfT_actMark' (nf : Bool) :
    SelfR (fun _ => True) (LHeap.access ‹Who› (.actMark nf) : M Nat) := by
  have e : (LHeap.access ‹Who› (.actMark nf) : M Nat) = memRead (fun mm => .ok mm.blocks.size) := by
    apply SemM.ext; intro o s; rw [run_access_actMark, run_memRead]
  rw [e]
  exact SelfR.memRead' fun m m' h _ _ => by
    show m.blocks.size = m'.blocks.size
    exact h.size

theorem selfT_exitLimits (b : Bool) : SelfR (fun _ => True) (exitLimits b : M Unit) := by
  unfold exitLimits
  split
  · exact SelfR.pure' _
  · simp only [access_actExit_mem]
    exact SelfR.bind (SelfR.pure' _) fun _ => SelfR.modify' (fun _ => rfl) (fun _ => rfl)

/-- `withLimits` around a computation related to itself by equality and a property `P`. -/
theorem RSE.withLimits {α : Type} {P : α → Prop} (e : EnvFrame) {x : M α} (stays : α → Bool)
    (hx : RSE (fun a b => a = b ∧ P a) x x) :
    RSE (fun a b => a = b ∧ P a) (LLVM2Lean.IR.withLimits e x stays : M α) (LLVM2Lean.IR.withLimits e x stays) := by
  unfold LLVM2Lean.IR.withLimits
  refine RSE.bind (RSE.of_selfT (selfT_actMark' _)) fun _ _ h => ?_
  subst h
  refine RSE.bind (RSE.of_selfT (SelfR.modify' (fun _ => rfl) (fun _ => rfl))) fun _ _ h => ?_
  subst h
  refine RSE.bind hx fun a b ⟨hab, hP⟩ => ?_
  subst hab
  exact RSE.bind (RSE.of_selfT (selfT_exitLimits _)) fun _ _ _ => RSE.pure ⟨rfl, hP⟩

theorem selfT_checkAttrs_empty' (what : String) (v : Val) :
    SelfR (fun _ => True) (checkAttrs what {} v : M Val) := by
  have e : (checkAttrs what {} v : M Val) = ValMd.applyPoison {} v := by
    simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
    simp
  rw [e]
  have hL : ∀ w : Val, SelfR (fun _ => True) (ValMd.applyLeaf {} w : M Val) := fun w => by
    cases w with
    | int n x => rw [applyLeaf_empty_int']; exact SelfR.pure' _
    | ptr p =>
      rw [applyLeaf_empty_ptr]
      refine SelfR.memRead' fun m m' h _ _ => ?_
      show (if (p.addr? m).isSome then Val.ptr p else .ptr .poison) =
        (if (p.addr? m').isSome then Val.ptr p else .ptr .poison)
      rw [addr?_isSome_ren h p]
    | _ => exact SelfR.pure' _
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    exact SelfR.bind (SelfR.mapM_list fun a => hL a) fun _ => SelfR.pure' _
  | _ => unfold ValMd.applyPoison; exact hL _

theorem selfT_prelude (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (hp : ∀ a ∈ dc.paramAttrs, a = {}) :
    SelfR (fun _ => True) (Libc.prelude f e dc : M (List Val)) := by
  unfold Libc.prelude
  refine SelfR.bind ?_ fun args => ?_
  · unfold checkArgs
    refine SelfR.mapM_list fun x => ?_
    obtain ⟨v, i⟩ := x
    show SelfR _ (checkAttrs _ (Libc.builtinChecks (paramAt dc.paramAttrs i)) v)
    rw [paramAt_empty hp, builtinChecks_empty]
    exact selfT_checkAttrs_empty' _ v
  · dsimp only
    repeat' (first
      | exact SelfR.pure' _
      | exact SelfR.throw' _
      | (refine SelfR.get_bind (fun _ => rfl) fun _ => ?_)
      | (refine SelfR.bind (by semwalk (disch := first | rfl | (intro s; rfl))) fun _ => ?_)
      | split)

theorem RSE.get_bind {α : Type} {k : St → M α} (hk : ∀ s, k (St.blind s) = k s)
    (hk' : ∀ s, RSE Eq (k s) (k s)) : RSE Eq (get >>= k) (get >>= k) := by
  have e : ∀ o s, (get >>= k : M α).run o s = (k s).run o s := fun o s => by
    rw [run_bind_ok (IR.run_get o s), T.prepend_nil]
  intro o o' s s' l r t ho ho' he hs hx
  rw [e] at hx
  have hks : k s' = k s := by rw [← hk s', ← hk s]; exact congrArg k hs.symm
  rw [e, hks]
  exact hk' s o o' s s' l r t ho ho' he hs hx

theorem selfT_beginExit (e : EnvFrame) (how : EnvExit) :
    SelfR (fun _ => True) (beginExit e how : M StepRes) := by
  unfold beginExit
  refine SelfR.get_bind (fun _ => rfl) fun s => ?_
  try dsimp only
  repeat' (first
    | exact SelfR.pure' _
    | exact SelfR.throw' _
    | (refine SelfR.bind (SelfR.throw' _) fun _ => ?_)
    | (refine SelfR.bind (selfT_actMark' _) fun _ => ?_)
    | (refine SelfR.bind (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => ?_)
    | split)

theorem selfT_errnoSet (e : EnvFrame) (dc : Decl) (b : Bool) :
    SelfR (fun _ => True) (Libc.errnoSet e dc b : M Unit) :=
  selfR_errnoSetW (fun _ _ _ _ _ _ => trivial) e dc b _

theorem RS.natArg (w : Nat) (v : Val) : RS Eq (Libc.natArg w v : M Nat) (Libc.natArg w v) := by
  unfold Libc.natArg
  refine RS.bind (RS.asInt w v) fun a b h => ?_
  subst h
  split
  · exact RS.pure rfl
  · exact RS.throw _

theorem rse_exec_malloc {m : Module} (e : EnvFrame) (dc : Decl) (args : List Val) :
    RSE (fun a b => a = b ∧ True) (Libc.exec {} m .malloc e dc args : M Libc.Res)
      (Libc.exec {} m .malloc e dc args) := by
  show RSE _ (Libc.execAlloc {} .malloc e dc args : M Libc.Res) (Libc.execAlloc {} .malloc e dc args)
  unfold Libc.execAlloc
  split
  · refine RSE.bind (RSE.of_RS (RS.natArg 64 _)) fun a b h => ?_
    subst h
    refine RSE.bind (RSE.of_RSL (RSL.heapAlloc rfl .malloc a)) fun r r' h => ?_
    subst h
    exact RSE.bind (RSE.of_selfT (selfT_errnoSet e dc _)) fun _ _ _ => RSE.pure ⟨rfl, trivial⟩
  all_goals first | (exfalso; simp_all; done) | exact RSE.throw _

theorem selfT_builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val)
    (hp : ∀ a ∈ dc.paramAttrs, a = {}) :
    SelfR (fun _ => True) (builtinResult e dc args v : M Val) := by
  unfold builtinResult
  rw [exitParams_nil' _ _ _ _ _ hp]
  split
  · exact SelfR.bind (SelfR.ub' _) fun _ => SelfR.bind (SelfR.pure' _) fun _ => SelfR.pure' _
  · simp only [pure_bind]
    exact SelfR.pure' _

theorem selfT_pending (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (acts : List Act) (m : Module) :
    SelfR (fun _ => True) ((match Libc.pending f e dc acts m with
        | some why => unsupported why
        | none => pure () : M Unit)) := by
  split
  · exact SelfR.unsupported' _
  · exact SelfR.pure' _

theorem rse_envStep_malloc (m : Module) (e : EnvFrame) (dc : Decl)
    (hp : ∀ a ∈ dc.paramAttrs, a = {}) :
    RSE Eq (do
      if e.started then return .inl (.env e)
      let args ← Libc.prelude .malloc e dc
      let s ← get
      match ← withLimits e (Libc.exec {} m .malloc e dc args) Libc.Res.endsRun with
      | .ret v =>
        let v ← builtinResult e dc args v
        let _ ← (match Libc.pending .malloc e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inr (.inl (.ret v))
      | .exit c =>
        let _ ← (match Libc.pending .malloc e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return ← beginExit e (.status c)
      | .trap =>
        let _ ← (match Libc.pending .malloc e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return ← (throw .trap : M StepRes)
      | .hang =>
        let _ ← (match Libc.pending .malloc e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inl (.env { e with started := true })
      | .next c =>
        let _ ← (match Libc.pending .malloc e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inl (.env { e with sys := some c }) : M StepRes) (do
      if e.started then return .inl (.env e)
      let args ← Libc.prelude .malloc e dc
      let s ← get
      match ← withLimits e (Libc.exec {} m .malloc e dc args) Libc.Res.endsRun with
      | .ret v =>
        let v ← builtinResult e dc args v
        let _ ← (match Libc.pending .malloc e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inr (.inl (.ret v))
      | .exit c =>
        let _ ← (match Libc.pending .malloc e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return ← beginExit e (.status c)
      | .trap =>
        let _ ← (match Libc.pending .malloc e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return ← (throw .trap : M StepRes)
      | .hang =>
        let _ ← (match Libc.pending .malloc e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inl (.env { e with started := true })
      | .next c =>
        let _ ← (match Libc.pending .malloc e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inl (.env { e with sys := some c }) : M StepRes) := by
  split
  · exact RSE.pure rfl
  refine RSE.bind (RSE.of_selfT (selfT_prelude .malloc e dc hp)) fun args b h => ?_
  subst h
  refine RSE.get_bind (fun _ => rfl) fun s => ?_
  refine RSE.bind (RSE.withLimits e _ (rse_exec_malloc e dc args)) fun a b ⟨h, _⟩ => ?_
  subst h
  have hP := RSE.of_selfT (selfT_pending .malloc e dc s.acts m)
  cases a with
  | ret v =>
    refine RSE.bind (RSE.of_selfT (selfT_builtinResult e dc args v hp)) fun w w' h => ?_
    subst h
    exact RSE.bind hP fun _ _ _ => RSE.pure rfl
  | exit c =>
    refine RSE.bind hP fun _ _ _ => RSE.of_selfT ?_
    first
      | exact selfT_beginExit e _
      | exact SelfR.bind (selfT_beginExit e _) fun _ => SelfR.pure' _
  | trap =>
    refine RSE.bind hP fun _ _ _ => RSE.of_selfT ?_
    first
      | exact SelfR.throw' _
      | exact SelfR.bind (SelfR.throw' _) fun _ => SelfR.pure' _
  | hang => exact RSE.bind hP fun _ _ _ => RSE.pure rfl
  | next c => exact RSE.bind hP fun _ _ _ => RSE.pure rfl

end


theorem builtin_malloc_of_name {dc : Decl} {f : Libc.Fn} (hb : dc.builtin? = some f)
    (hn : dc.name = "malloc") : f = .malloc := by
  have h1 := Equiv.Sim.HeapDeclF4.name_of_builtin hb
  rw [hn] at h1
  exact (Option.some.inj h1).symm

/-- **The `malloc` half is proved.** -/
theorem envMallocSimA : EnvMallocSimAStmt := by
  intro p m file hs f0 args0 _ o hl x x' _ _ hR _ _ _ e st _ _ hx dc hd hn
  letI : Who := Who.main
  have hs' := hs
  obtain ⟨hp0, -, hc, -, -⟩ := hs'
  have hdb := Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp0)
  obtain ⟨f, hb, -⟩ := hdb _ _ hd
  have hf := builtin_malloc_of_name hb hn
  subst hf
  have hmem : dc ∈ m.decls.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? hd)
  have hp := (declAttrsNilL_of_setting hs dc hmem).1
  have hD : m.decl? e.decl = (pure dc : M Decl) := by unfold Module.decl?; rw [hd]
  have hr : m.replaces? .malloc = none := rfl
  have hE : (envStep {} m e : M StepRes) = (do
      if e.started then return .inl (.env e)
      let args ← Libc.prelude .malloc e dc
      let s ← get
      match ← withLimits e (Libc.exec {} m .malloc e dc args) Libc.Res.endsRun with
      | .ret v =>
        let v ← builtinResult e dc args v
        let _ ← (match Libc.pending .malloc e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inr (.inl (.ret v))
      | .exit c =>
        let _ ← (match Libc.pending .malloc e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return ← beginExit e (.status c)
      | .trap =>
        let _ ← (match Libc.pending .malloc e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return ← (throw .trap : M StepRes)
      | .hang =>
        let _ ← (match Libc.pending .malloc e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inl (.env { e with started := true })
      | .next c =>
        let _ ← (match Libc.pending .malloc e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inl (.env { e with sys := some c }) : M StepRes) := by
    have hx' := hx
    unfold envStep
    simp only [hx, hD, hb, hr, pure_bind]
    rcases e with ⟨d1, a1, t1, at1, ex1, st1, el1, sy1⟩
    cases hx'
    rfl
  show RunSim Eq (envStep {} m e : M StepRes) (envStep {} m e) o x.2 x'.2
  rw [hE]
  exact RunSim.of_RSE (rse_envStep_malloc m e dc hp) hl hR


/-- `StepSimAOn .alloc` with the `malloc` half discharged: what is open is the `free` half and the
offset-0 premise. -/
theorem stepSimA_alloc_of_free (hF : EnvFreeSimAStmt) (hR : FreeArgOff0Stmt) :
    StepSimAOn .alloc :=
  stepSimA_alloc_of ⟨envMallocSimA, hF⟩ hR

/-! ## The `free` half

`Libc.freeChecked` reads block addresses (`freeChecked_ren` needs both memories `Placed`), so the
`free` arm runs in `RSW`: `RSE` with `Mem.Wf` of both start states as premises. `Mem.Wf` holds
along `ReachL` (`hW`, the type of `UBFreeOracleIndepAAux.wf_of_reach_F4`), and `InvOwn4` with
`FreeArgOff0` gives `HeadOk` of the frame's arguments (`headOk_of_inv`).
-/

/-- `RSE` with `Mem.Wf` of both start memories as premises. -/
def RSW {α β : Type} (Rv : α → β → Prop) (x : M α) (y : M β) : Prop :=
  ∀ (o o' : Orc) (s s' : St) (l : List Event) (r : Except Outcome α) (t : St),
    (∀ n, o.int n ≠ 1) → (∀ n, o'.int n ≠ 1) → o.env = o'.env →
    s.mem.Wf → s'.mem.Wf → StRen s s' → x.run o s = .ret l (r, t) →
      r = .error .oom ∨ (∃ l' t', y.run o' s' = .ret l' (.error .oom, t')) ∨
      ∃ r' t', y.run o' s' = .ret l (r', t') ∧ ResRelU Rv r r' ∧ StRen t t'

theorem RSW.of_RSE {α β : Type} {Rv : α → β → Prop} {x : M α} {y : M β} (h : RSE Rv x y) :
    RSW Rv x y := fun o o' s s' l r t ho ho' he _ _ hs hx => h o o' s s' l r t ho ho' he hs hx

theorem wf_of_run {α : Type} {x : M α} (h : LLVM2Lean.IR.CallKept.WfK α x) {o : Orc} {s t : St}
    {l : List Event} {a : α} (hs : s.mem.Wf) (hx : x.run o s = .ret l (.ok a, t)) : t.mem.Wf := by
  have h1 := h.run (o := o) (s := s) hs
  rw [hx] at h1
  exact h1

theorem RSW.bind {α β γ δ : Type} {Rv : α → β → Prop} {Rw : γ → δ → Prop} {x : M α} {y : M β}
    {f : α → M γ} {g : β → M δ} (hx : RSW Rv x y) (hwx : LLVM2Lean.IR.CallKept.WfK α x)
    (hwy : LLVM2Lean.IR.CallKept.WfK β y) (hf : ∀ a b, Rv a b → RSW Rw (f a) (g b)) :
    RSW Rw (x >>= f) (y >>= g) := by
  intro o o' s s' l r t ho ho' he hw hw' hs h
  cases hxr : x.run o s with
  | div d => rw [run_bind_div hxr] at h; cases h
  | ret l1 p =>
    obtain ⟨r1, t1⟩ := p
    rcases hx o o' s s' l1 r1 t1 ho ho' he hw hw' hs hxr with hoom | ⟨l', t', hy⟩ | ⟨r', t', hy, hR, ht⟩
    · subst hoom; rw [run_bind_error hxr] at h; cases h; exact .inl rfl
    · exact .inr (.inl ⟨l', t', run_bind_error hy⟩)
    · cases r1 with
      | error e =>
        cases r' with
        | ok _ => exact hR.elim
        | error e' =>
          rw [run_bind_error hxr] at h; cases h
          exact .inr (.inr ⟨_, _, run_bind_error hy, hR, ht⟩)
      | ok a =>
        cases r' with
        | error _ => exact hR.elim
        | ok b =>
          rw [run_bind_ok hxr] at h
          obtain ⟨l2, h2, rfl⟩ := T.prepend_eq_ret h
          rcases hf a b hR o o' t1 t' l2 r t ho ho' he (wf_of_run hwx hw hxr) (wf_of_run hwy hw' hy)
              ht h2 with hoom | ⟨l'', t'', hg⟩ | ⟨r'', t'', hg, hR', ht'⟩
          · exact .inl hoom
          · exact .inr (.inl ⟨_, _, by rw [run_bind_ok hy, hg]; rfl⟩)
          · exact .inr (.inr ⟨r'', t'', by rw [run_bind_ok hy, hg]; rfl, hR', ht'⟩)


open LLVM2Lean.IR.CallKept in
theorem RSW.bindE {α β γ δ : Type} {Rv : α → β → Prop} {Rw : γ → δ → Prop} {x : M α} {y : M β}
    {f : α → M γ} {g : β → M δ} (hx : RSW Rv x y) (hf : ∀ a b, Rv a b → RSE Rw (f a) (g b)) :
    RSW Rw (x >>= f) (y >>= g) := by
  intro o o' s s' l r t ho ho' he hw hw' hs h
  cases hxr : x.run o s with
  | div d => rw [run_bind_div hxr] at h; cases h
  | ret l1 p =>
    obtain ⟨r1, t1⟩ := p
    rcases hx o o' s s' l1 r1 t1 ho ho' he hw hw' hs hxr with hoom | ⟨l', t', hy⟩ | ⟨r', t', hy, hR, ht⟩
    · subst hoom; rw [run_bind_error hxr] at h; cases h; exact .inl rfl
    · exact .inr (.inl ⟨l', t', run_bind_error hy⟩)
    · cases r1 with
      | error e =>
        cases r' with
        | ok _ => exact hR.elim
        | error e' =>
          rw [run_bind_error hxr] at h; cases h
          exact .inr (.inr ⟨_, _, run_bind_error hy, hR, ht⟩)
      | ok a =>
        cases r' with
        | error _ => exact hR.elim
        | ok b =>
          rw [run_bind_ok hxr] at h
          obtain ⟨l2, h2, rfl⟩ := T.prepend_eq_ret h
          rcases hf a b hR o o' t1 t' l2 r t ho ho' he ht h2 with hoom | ⟨l'', t'', hg⟩ |
              ⟨r'', t'', hg, hR', ht'⟩
          · exact .inl hoom
          · exact .inr (.inl ⟨_, _, by rw [run_bind_ok hy, hg]; rfl⟩)
          · exact .inr (.inr ⟨r'', t'', by rw [run_bind_ok hy, hg]; rfl, hR', ht'⟩)

section
variable [Who]
set_option linter.unusedSectionVars false
open LLVM2Lean.IR.CallKept

theorem RSW.of_selfT_rets {α : Type} {Q : α → Prop} {x : M α} (h : SelfR (fun _ => True) x)
    (hq : Rets Q x) : RSW (fun a b => a = b ∧ Q a) x x := by
  intro o o' s s' l r t ho ho' he _ _ hs hx
  rcases RSE.of_selfT h o o' s s' l r t ho ho' he hs hx with h1 | h1 | ⟨r', t', hy, hR, ht⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · refine .inr (.inr ⟨r', t', hy, ?_, ht⟩)
    cases r with
    | error e => cases r' <;> simp_all [ResRelU]
    | ok a =>
      cases r' with
      | error _ => exact hR.elim
      | ok b => exact ⟨hR, hq o s l a t hx⟩

theorem RSW.get_bind {α : Type} {k : St → M α} (hk : ∀ s, k (St.blind s) = k s)
    (hk' : ∀ s, RSW Eq (k s) (k s)) : RSW Eq (get >>= k) (get >>= k) := by
  have e : ∀ o s, (get >>= k : M α).run o s = (k s).run o s := fun o s => by
    rw [run_bind_ok (IR.run_get o s), T.prepend_nil]
  intro o o' s s' l r t ho ho' he hw hw' hs hx
  rw [e] at hx
  have hks : k s' = k s := by rw [← hk s', ← hk s]; exact congrArg k hs.symm
  rw [e, hks]
  exact hk' s o o' s s' l r t ho ho' he hw hw' hs hx

/-- A pointer `free` may receive: not without provenance, and at offset 0 when it has one. -/
def FreeOk (p : PPtr) : Prop := (∀ a r sl ts, p ≠ .noprov a r sl ts) ∧ ∀ q, p = .val q → q.off = 0

/-- The head argument, if a pointer, is one `free` may receive. -/
def HeadOk (args : List Val) : Prop := ∀ p, args.head? = some (.ptr p) → FreeOk p

theorem freeOk_poison : FreeOk .poison := ⟨fun _ _ _ _ h => PPtr.noConfusion h, fun _ h => PPtr.noConfusion h⟩

theorem rets_checkAttrs_lib (what : String) (v : Val) :
    Rets (fun w => ∀ p, w = .ptr p → p = .poison ∨ v = .ptr p) (checkAttrs what {} v : M Val) := by
  have e : (checkAttrs what {} v : M Val) = ValMd.applyPoison {} v := by
    simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
    simp
  rw [e]
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    exact Rets.bind fun _ => Rets.pure fun p h => by cases h
  | ptr q =>
    simp only [ValMd.applyPoison]
    rw [applyLeaf_empty_ptr]
    intro o s l a s' h
    rw [run_memRead] at h
    cases h
    intro p hp
    split at hp
    · cases hp; exact .inr rfl
    · cases hp; exact .inl rfl
  | int n x =>
    simp only [ValMd.applyPoison]
    rw [applyLeaf_empty_int']
    exact Rets.pure fun p h => by cases h
  | _ =>
    simp only [ValMd.applyPoison]
    exact Rets.pure fun p h => by cases h

/-- What `Libc.prelude` returns at the head: the argument's pointer, or poison. -/
def HeadSub (args args' : List Val) : Prop :=
  ∀ p, args'.head? = some (.ptr p) → p = .poison ∨ args.head? = some (.ptr p)

theorem rets_prelude_head (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (hp : ∀ a ∈ dc.paramAttrs, a = {}) :
    Rets (HeadSub e.args) (Libc.prelude f e dc : M (List Val)) := by
  unfold Libc.prelude
  refine Rets.bind_of (Q := HeadSub e.args) ?_ fun args hargs => ?_
  · unfold checkArgs
    cases ha : e.args with
    | nil => simp only [List.zipIdx_nil, List.mapM_nil]; exact Rets.pure fun p h => by cases h
    | cons v vs =>
      simp only [List.zipIdx_cons, List.mapM_cons]
      rw [paramAt_empty hp, builtinChecks_empty]
      refine Rets.bind_of (rets_checkAttrs_lib _ v) fun w hw => Rets.bind fun ws => Rets.pure ?_
      intro p hp
      simp only [List.head?_cons, Option.some.injEq] at hp ⊢
      rcases hw p hp with h | h
      · exact .inl h
      · exact .inr h
  · dsimp only
    repeat' (first
      | exact Rets.pure hargs
      | exact Rets.throw _
      | (refine Rets.bind fun _ => ?_)
      | split)

theorem RSW.pure {α β : Type} {Rv : α → β → Prop} {a : α} {b : β} (h : Rv a b) :
    RSW Rv (Pure.pure a : M α) (Pure.pure b) := RSW.of_RSE (RSE.pure h)

theorem RunSim.of_RSW {α β : Type} {Rv : α → β → Prop} {x : M α} {y : M β} (h : RSW Rv x y)
    {m : Module} {file : String} {o : Orc} (hl : LibOk m file o) {s s' : St} (hw : s.mem.Wf)
    (hw' : s'.mem.Wf) (hs : StRen s s') : RunSim Rv x y o s s' := fun l r t hx =>
  h o Orc.zero s s' l r t hl.1 (libOk_zero m file).1
    (funext fun n => (hl.2 n).trans ((libOk_zero m file).2 n).symm) hw hw' hs hx

theorem wfK_actMark (b : Bool) : WfK _ (LHeap.access ‹Who› (.actMark b) : M Nat) := by
  wf_walk

theorem wfK_setActs (g : St → List Act) :
    WfK _ (modify (fun s : St => s.setActs (g s)) : M Unit) := by
  wf_walk

/-- `withLimits` around a computation related to itself by equality and a property `P`, keeping
`Mem.Wf` on both sides. -/
theorem RSW.withLimits {α : Type} {P : α → Prop} (e : EnvFrame) {x : M α} (stays : α → Bool)
    (hx : RSW (fun a b => a = b ∧ P a) x x) :
    RSW (fun a b => a = b ∧ P a) (LLVM2Lean.IR.withLimits e x stays : M α)
      (LLVM2Lean.IR.withLimits e x stays) := by
  unfold LLVM2Lean.IR.withLimits
  refine RSW.bind (RSW.of_RSE (RSE.of_selfT (selfT_actMark' _))) (wfK_actMark _) (wfK_actMark _)
    fun _ _ h => ?_
  subst h
  refine RSW.bind (RSW.of_RSE (RSE.of_selfT (SelfR.modify' (fun _ => rfl) (fun _ => rfl))))
    (wfK_setActs _) (wfK_setActs _) fun _ _ h => ?_
  subst h
  refine RSW.bindE hx fun a b ⟨hab, hP⟩ => ?_
  subst hab
  exact RSE.bind (RSE.of_selfT (selfT_exitLimits _)) fun _ _ _ => RSE.pure ⟨rfl, hP⟩

/-- **`freeChecked` at a pointer `free` may receive**, under `Mem.Wf` on both sides (for the
`Placed` premise of `freeChecked_ren`). -/
theorem RSW.freeChecked (dc : Decl) (fam : Fam) {p : PPtr} (nr : Bool) (hp : FreeOk p) :
    RSW Eq (Libc.freeChecked dc fam p nr : M Unit) (Libc.freeChecked dc fam p nr) := by
  intro o o' s s' l r t _ _ _ hw hw' hs hx
  rcases freeChecked_ren dc fam p nr hp.1 hp.2 o o' s s' l r t hs hw.placed hw'.placed hx with
    h1 | h1 | ⟨r', t', h1, hR, hT⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨r', t', h1, ResRelU.of_ResRel hR, hT⟩)

theorem rsw_exec_free {m : Module} (e : EnvFrame) (dc : Decl) (args : List Val) (hh : HeadOk args) :
    RSW (fun a b => a = b ∧ True) (Libc.exec {} m .free e dc args : M Libc.Res)
      (Libc.exec {} m .free e dc args) := by
  show RSW _ (Libc.execAlloc {} .free e dc args : M Libc.Res) (Libc.execAlloc {} .free e dc args)
  unfold Libc.execAlloc
  split
  all_goals first | (exfalso; simp_all; done) | exact RSW.of_RSE (RSE.throw _) | skip
  rename_i v _
  cases v with
  | ptr p =>
    have hp : FreeOk p := hh p rfl
    show RSW _ ((pure p : M PPtr) >>= fun p => _) ((pure p : M PPtr) >>= fun p => _)
    simp only [pure_bind]
    exact RSW.bind (RSW.freeChecked dc .malloc _ hp) wfK_freeChecked wfK_freeChecked
      fun _ _ _ => RSW.pure ⟨rfl, trivial⟩
  | _ =>
    exact RSW.of_RSE (RSE.bind (Rv := fun _ _ => False) (RSE.throw _) fun _ _ h => h.elim)

theorem headOk_of_sub {args args' : List Val} (h : HeadOk args) (hs : HeadSub args args') :
    HeadOk args' := fun p hp => by
  rcases hs p hp with h1 | h1
  · subst h1; exact freeOk_poison
  · exact h p h1

theorem rsw_envStep_free (m : Module) (e : EnvFrame) (dc : Decl)
    (hp : ∀ a ∈ dc.paramAttrs, a = {}) (hh : HeadOk e.args) :
    RSW Eq (do
      if e.started then return .inl (.env e)
      let args ← Libc.prelude .free e dc
      let s ← get
      match ← withLimits e (Libc.exec {} m .free e dc args) Libc.Res.endsRun with
      | .ret v =>
        let v ← builtinResult e dc args v
        let _ ← (match Libc.pending .free e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inr (.inl (.ret v))
      | .exit c =>
        let _ ← (match Libc.pending .free e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return ← beginExit e (.status c)
      | .trap =>
        let _ ← (match Libc.pending .free e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return ← (throw .trap : M StepRes)
      | .hang =>
        let _ ← (match Libc.pending .free e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inl (.env { e with started := true })
      | .next c =>
        let _ ← (match Libc.pending .free e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inl (.env { e with sys := some c }) : M StepRes) (do
      if e.started then return .inl (.env e)
      let args ← Libc.prelude .free e dc
      let s ← get
      match ← withLimits e (Libc.exec {} m .free e dc args) Libc.Res.endsRun with
      | .ret v =>
        let v ← builtinResult e dc args v
        let _ ← (match Libc.pending .free e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inr (.inl (.ret v))
      | .exit c =>
        let _ ← (match Libc.pending .free e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return ← beginExit e (.status c)
      | .trap =>
        let _ ← (match Libc.pending .free e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return ← (throw .trap : M StepRes)
      | .hang =>
        let _ ← (match Libc.pending .free e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inl (.env { e with started := true })
      | .next c =>
        let _ ← (match Libc.pending .free e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inl (.env { e with sys := some c }) : M StepRes) := by
  split
  · exact RSW.pure rfl
  refine RSW.bind (RSW.of_selfT_rets (selfT_prelude .free e dc hp) (rets_prelude_head .free e dc hp))
    (wfK_libcPrelude _ _ _) (wfK_libcPrelude _ _ _) fun args b ⟨h, hS⟩ => ?_
  subst h
  have hA := headOk_of_sub hh hS
  refine RSW.get_bind (fun _ => rfl) fun s => ?_
  refine RSW.bindE (RSW.withLimits e _ (rsw_exec_free e dc args hA)) fun a b ⟨h, _⟩ => ?_
  subst h
  have hP := RSE.of_selfT (selfT_pending .free e dc s.acts m)
  cases a with
  | ret v =>
    refine RSE.bind (RSE.of_selfT (selfT_builtinResult e dc args v hp)) fun w w' h => ?_
    subst h
    exact RSE.bind hP fun _ _ _ => RSE.pure rfl
  | exit c =>
    refine RSE.bind hP fun _ _ _ => RSE.of_selfT ?_
    first
      | exact selfT_beginExit e _
      | exact SelfR.bind (selfT_beginExit e _) fun _ => SelfR.pure' _
  | trap =>
    refine RSE.bind hP fun _ _ _ => RSE.of_selfT ?_
    first
      | exact SelfR.throw' _
      | exact SelfR.bind (SelfR.throw' _) fun _ => SelfR.pure' _
  | hang => exact RSE.bind hP fun _ _ _ => RSE.pure rfl
  | next c => exact RSE.bind hP fun _ _ _ => RSE.pure rfl


end

theorem builtin_free_of_name {dc : Decl} {f : Libc.Fn} (hb : dc.builtin? = some f)
    (hn : dc.name = "free") : f = .free := by
  have h1 := Equiv.Sim.HeapDeclF4.name_of_builtin hb
  rw [hn] at h1
  exact (Option.some.inj h1).symm

/-- A live pointer has provenance. -/
theorem not_noprov_of_vLive {mm : Mem} {p : PPtr} (h : VLive mm (.ptr p)) :
    ∀ a r sl ts, p ≠ .noprov a r sl ts := by
  intro a r sl ts hp
  subst hp
  cases h

/-- At an acting `free` frame, `InvOwn4` (the argument is live, so it has provenance) and
`FreeArgOff0` (offset 0) make the argument one `free` may receive. -/
theorem headOk_of_inv {m : Module} {x : MCfg} {e : EnvFrame} {st : List CallFrame}
    (hi : InvOwn4 x) (hH : FreeArgOff0 m x) (h1 : x.1 = .exec (.env e) st) (hx : e.exit = none)
    {dc : Decl} (hd : m.decls[e.decl]? = some dc) (hn : dc.name = "free") : HeadOk e.args := by
  intro p hp
  have hI := hi.2
  rw [h1] at hI
  have hv : VLive x.2.mem (.ptr p) :=
    (hI.2.1.1 _ (List.mem_of_mem_head? hp)).1
  refine ⟨not_noprov_of_vLive hv, fun q hq => ?_⟩
  subst hq
  exact hH e st h1 hx dc hd hn q hp

/-- **The `free` half, from `Mem.Wf` along `ReachL`.** `hW` is the conclusion of
`UBFreeOracleIndepAAux.wf_of_reach_F4`, stated here by its type. -/
theorem envFreeSimA_of
    (hW : ∀ m f args o, UBFreeOracleIndepAReach.InSetting m f args o → ∀ x, ReachL m f args o x → x.2.mem.Wf) :
    EnvFreeSimAStmt := by
  intro p m file hs f0 args0 hst o hl x x' hx hx' hR hi _ hH e st h1 _ hex dc hd hn
  letI : Who := Who.main
  have hw := hW m f0 args0 o ⟨p, file, hs, hst, hl⟩ x hx
  have hw' := hW m f0 args0 Orc.zero ⟨p, file, hs, hst, libOk_zero m file⟩ x' hx'
  have hh := headOk_of_inv hi hH h1 hex hd hn
  have hs' := hs
  obtain ⟨hp0, -, hc, -, -⟩ := hs'
  have hdb := Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp0)
  obtain ⟨f, hb, -⟩ := hdb _ _ hd
  have hf := builtin_free_of_name hb hn
  subst hf
  have hmem : dc ∈ m.decls.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? hd)
  have hp := (declAttrsNilL_of_setting hs dc hmem).1
  have hD : m.decl? e.decl = (pure dc : M Decl) := by unfold Module.decl?; rw [hd]
  have hr : m.replaces? .free = none := rfl
  have hE : (envStep {} m e : M StepRes) = (do
      if e.started then return .inl (.env e)
      let args ← Libc.prelude .free e dc
      let s ← get
      match ← withLimits e (Libc.exec {} m .free e dc args) Libc.Res.endsRun with
      | .ret v =>
        let v ← builtinResult e dc args v
        let _ ← (match Libc.pending .free e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inr (.inl (.ret v))
      | .exit c =>
        let _ ← (match Libc.pending .free e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return ← beginExit e (.status c)
      | .trap =>
        let _ ← (match Libc.pending .free e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return ← (throw .trap : M StepRes)
      | .hang =>
        let _ ← (match Libc.pending .free e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inl (.env { e with started := true })
      | .next c =>
        let _ ← (match Libc.pending .free e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inl (.env { e with sys := some c }) : M StepRes) := by
    have hx2 := hex
    unfold envStep
    simp only [hex, hD, hb, hr, pure_bind]
    rcases e with ⟨d1, a1, t1, at1, ex1, st1, el1, sy1⟩
    cases hx2
    rfl
  show RunSim Eq (envStep {} m e : M StepRes) (envStep {} m e) o x.2 x'.2
  rw [hE]
  exact RunSim.of_RSW (rsw_envStep_free m e dc hp hh) hl hw hw' hR

/-- **`StepSimAOn .alloc` from `Mem.Wf` along `ReachL` and the offset-0 premise.** -/
theorem stepSimA_alloc_of_wf
    (hW : ∀ m f args o, UBFreeOracleIndepAReach.InSetting m f args o → ∀ x, ReachL m f args o x → x.2.mem.Wf)
    (hR : FreeArgOff0Stmt) : StepSimAOn .alloc :=
  stepSimA_alloc_of_free (envFreeSimA_of hW) hR

/-- **`StepSimAOn .alloc` from the offset-0 premise alone**: `hW` is `UBFreeOracleIndepAAux`'s `wf_of_reach_F4` at
`UBFreeOracleIndepAStack`'s `resumeF4_of_reach`. `FreeArgOff0Stmt` comes from `UBFreeOracleIndepARootOff`'s `freeArgOff0_of_rootOff0`. -/
theorem stepSimA_alloc_of_rootOff (hR : FreeArgOff0Stmt) : StepSimAOn .alloc :=
  stepSimA_alloc_of_wf
    (UBFreeOracleIndepAAux.wf_of_reach_F4 UBFreeOracleIndepAStack.resumeF4_of_reach) hR

end Equiv.Whole.UBFreeOracleIndepAStepAlloc
