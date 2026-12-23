import Equiv.Whole.UBFreeOracleIndepAStepKind
import Equiv.Whole.UBFreeOracleIndepAPop
import Equiv.Whole.UBFreeOracleIndepAReachResume
import Equiv.Whole.UBFreeOracleIndepAMemJ
import Equiv.Whole.UBFreeOracleIndepAEnvCase
import Equiv.Whole.UBFreeOracleIndepAEnvFacts
import Equiv.Whole.UBFreeOracleIndepAStack

/-!
# Oracle independence (A): the `.call` piece `StepSimAOn .call`

`StepSimAOn .call` (`UBFreeOracleIndepAStepKind`) is reduced here to five named
statements, one per computation that `mstep` runs at a `.call`-kind machine state. Each says that
the computation, run at oracle `o` from `x.2` and at `Orc.zero` from `x'.2`, ends in `oom` on one
side or with the same events, equal results and renamed states (`RunSim Eq`).

| statement | machine state | computation |
|---|---|---|
| `InitSimAStmt` | `.call c st` | `IR.init {} m c` |
| `FnCallSimAStmt` | `.exec (.fn fr) st` of kind `.call` (`beginCall` of a defined/external callee, `leave`) | `fnStep {} m fr` |
| `EnvCallSimAStmt` | `.exec (.env e) st` of kind `.call` (exit processing, `puts`/`putchar`) | `envStep {} m e` |
| `FnResumeSimAStmt` | `.ret r (.fn fr :: st)` | `fnResume m fr r` |
| `EnvResumeSimAStmt` | `.ret r (.env e :: st)` | `EnvFrame.resume e r` |

`stepSimA_call_of` assembles `StepSimAOn .call` from the five; `.ret r []` is not of kind `.call`.
Their premises are `PairA`, which is exactly `StepSimAOn`'s binders, so no premise is added.

Four are proved with no memory invariant (`J := True`): `initSimA`, `fnCallSimA`, `envResumeSimA`,
and `fnResumeSimA_of` from `.A.route`'s `ResumeF4Stmt`. `stepSimA_call_of_env` composes them, so
`StepSimAOn .call` rests on `EnvCallSimAStmt` and `ResumeF4Stmt`.

`envCallSimA_of (hR : UBFreeOracleIndepAEnvCase.EnvReachFacts) (hM : EnvMemJ4Stmt) :
EnvCallSimAStmt` is proved from the named premise `EnvMemJ4Stmt` (`MemJ4 A` on both
memories, and the frame's arguments avoid `A`): exit processing has no handler at either state; a
`puts`/`putchar` frame is blind under `J mm := MemJ4 A mm ∧ ∀ v ∈ e.args, VLive mm v`
(`selfR_envStep_builtinJ`, the (B) kit's `envStep_selfB`/`stdio_self` at a generic `J`, with
`readCStr_ren4` reading the string at a live pointer avoiding `A`), the arguments live by
`InvOwn4`. `stepSimA_call_of_mem` then gives `StepSimAOn .call` from `ResumeF4Stmt`,
`EnvReachFacts` and `EnvMemJ4Stmt`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepCall
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAAssemble Equiv.Whole.UBFreeOracleIndepACompose
open Equiv.Whole.UBFreeOracleIndepAStepKind Equiv.Whole.UBFreeOracleIndepAPop
open Equiv.Whole.UBFreeOracleIndepAMemJ (MemJ4 PLive PLive.notDead PLive.maskUnread MemJ4.maskUnread
  loadU_ren4)
set_option autoImplicit false

/-- One computation run at oracle `o` from `s` and at `Orc.zero` from `s'`: `oom` at `o`, or `oom`
at `Orc.zero`, or the same events, `Rv`-related results (`ResRelU`) and renamed end states. -/
def RunSim {α β : Type} (Rv : α → β → Prop) (x : M α) (y : M β) (o : Orc) (s s' : St) : Prop :=
  ∀ (l : List Event) (r : Except Outcome α) (t : St), x.run o s = .ret l (r, t) →
    r = .error .oom ∨ (∃ l' t', y.run Orc.zero s' = .ret l' (.error .oom, t')) ∨
    ∃ r' t', y.run Orc.zero s' = .ret l (r', t') ∧ ResRelU Rv r r' ∧ StRen t t'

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

/-- The common premises of a `StepSimAOn` piece, at oracle `o` and configurations `x` (at `o`) and
`x'` (at `Orc.zero`): `StepSimAOn`'s binders up to the step kind. -/
def PairA (p : Equiv.Fragment.Prog) (m : Module) (file : String) (o : Orc) (x x' : MCfg) : Prop :=
  UBFreeF4.Setting p m file ∧ UBFreeOracleIndep.NoWrapGep p ∧
    (∃ (f : FnId) (args : M (List Val)), startL m file = some (f, args) ∧
      ReachL m f args o x ∧ ReachL m f args Orc.zero x') ∧
    LibOk m file o ∧ x.1 = x'.1 ∧ StRen x.2 x'.2 ∧ InvOwn4 x ∧ InvOwn4 x'

/-- **`init`** (a `.call c st` machine state) at the two oracles. -/
def InitSimAStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (o : Orc) (x x' : MCfg),
    PairA p m file o x x' → ∀ (c : CallTarget) (st : List CallFrame), x.1 = .call c st →
      RunSim Eq (haveI : Who := Who.main; (IR.init {} m c : M CallFrame))
        (haveI : Who := Who.main; (IR.init {} m c : M CallFrame)) o x.2 x'.2

/-- **`fnStep` at a call of a defined or external callee, or at `ret`** (a function frame of
kind `.call`) at the two oracles. -/
def FnCallSimAStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (o : Orc) (x x' : MCfg),
    PairA p m file o x x' → ∀ (fr : FnFrame) (st : List CallFrame), x.1 = .exec (.fn fr) st →
      stepKind m x.1 = .call →
      RunSim Eq (haveI : Who := Who.main; (fnStep {} m fr : M StepRes))
        (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)) o x.2 x'.2

/-- **`envStep`** of an environment frame in exit processing or acting for a declaration other
than `malloc`/`free` (kind `.call`) at the two oracles. -/
def EnvCallSimAStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (o : Orc) (x x' : MCfg),
    PairA p m file o x x' → ∀ (e : EnvFrame) (st : List CallFrame), x.1 = .exec (.env e) st →
      stepKind m x.1 = .call →
      RunSim Eq (haveI : Who := Who.main; (envStep {} m e : M StepRes))
        (haveI : Who := Who.main; (envStep {} m e : M StepRes)) o x.2 x'.2

/-- **Memory facts for `EnvCallSimAStmt`** (no new reached-state Prop beyond `MemJ4`).
At a reached `.call`-kind environment
frame, both memories satisfy `UBFreeOracleIndepAMemJ.MemJ4 A` for one block list `A` (the argv
blocks: placed layout, no pointer fragment outside `A`), and no argument of the frame points into
`A` or is a `noprov` pointer (`VAvoid A`). The second part is what `puts`'s `readCStr` needs: the
string it reads lies outside `A`, so its bytes are not fragments and the read is address-blind.
The theorem is `envCallSimA_of (hR : UBFreeOracleIndepAEnvCase.EnvReachFacts)
(hM : EnvMemJ4Stmt) : EnvCallSimAStmt`.
-/
def EnvMemJ4Stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (o : Orc) (x x' : MCfg),
    PairA p m file o x x' → ∀ (e : EnvFrame) (st : List CallFrame), x.1 = .exec (.env e) st →
      stepKind m x.1 = .call →
      ∃ A : List BlockId, UBFreeOracleIndepAMemJ.MemJ4 A x.2.mem ∧
        UBFreeOracleIndepAMemJ.MemJ4 A x'.2.mem ∧ ∀ v ∈ e.args, VAvoid A v

/-- **`fnResume`** (a result returned to a suspended function frame) at the two oracles. -/
def FnResumeSimAStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (o : Orc) (x x' : MCfg),
    PairA p m file o x x' → ∀ (r : Ret) (fr : FnFrame) (st : List CallFrame),
      x.1 = .ret r (.fn fr :: st) →
      RunSim Eq (haveI : Who := Who.main; (fnResume m fr r : M (CallFrame ⊕ Ret)))
        (haveI : Who := Who.main; (fnResume m fr r : M (CallFrame ⊕ Ret))) o x.2 x'.2

/-- **`EnvFrame.resume`** (a result returned to a suspended environment frame) at the two
oracles. -/
def EnvResumeSimAStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (o : Orc) (x x' : MCfg),
    PairA p m file o x x' → ∀ (r : Ret) (e : EnvFrame) (st : List CallFrame),
      x.1 = .ret r (.env e :: st) →
      RunSim Eq (haveI : Who := Who.main; (EnvFrame.resume e r : M (CallFrame ⊕ Ret)))
        (haveI : Who := Who.main; (EnvFrame.resume e r : M (CallFrame ⊕ Ret))) o x.2 x'.2

/-- **`StepSimAOn .call` from its five computations.** -/
theorem stepSimA_call_of (hI : InitSimAStmt) (hF : FnCallSimAStmt) (hE : EnvCallSimAStmt)
    (hR : FnResumeSimAStmt) (hER : EnvResumeSimAStmt) : StepSimAOn .call := by
  intro p m file hs hg f args hst o hl x x' hx hx' h1 hk hr hi hi' l y hy
  have hP : PairA p m file o x x' := ⟨hs, hg, ⟨f, args, hst, hx, hx'⟩, hl, h1, hr, hi, hi'⟩
  refine stepSim_of_run ?_ l y hy
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := x'
  simp only at h1 hk ⊢
  subst h1
  match x1, hk, hP with
  | .call c st, _, hP => exact (hI p m file o _ _ hP c st rfl).map fun _ _ h => h ▸ rfl
  | .exec (.fn fr) st, hk, hP => exact (hF p m file o _ _ hP fr st rfl hk).map fun _ _ h => h ▸ rfl
  | .exec (.env e) st, hk, hP => exact (hE p m file o _ _ hP e st rfl hk).map fun _ _ h => h ▸ rfl
  | .ret r [], hk, _ => simp [stepKind] at hk
  | .ret r (.fn fr :: st), _, hP =>
    exact (hR p m file o _ _ hP r fr st rfl).map fun _ _ h => h ▸ rfl
  | .ret r (.env e :: st), _, hP =>
    exact (hER p m file o _ _ hP r e st rfl).map fun _ _ h => h ▸ rfl


/-! ### `EnvFrame.resume` (the environment frame never reads the memory) -/

theorem env_zero_of_libOk {m : Module} {file : String} {o : Orc} (h : LibOk m file o) :
    o.env = Orc.zero.env := funext fun n => h.2 n

theorem RunSim.of_selfR {α : Type} {J : Mem → Prop} {x : M α} {o : Orc} {s s' : St}
    (h : SelfR J x) (he : o.env = Orc.zero.env) (hJ : J s.mem) (hJ' : J s'.mem) (hs : StRen s s') :
    RunSim Eq x x o s s' :=
  fun l r t hr => RSI.toRS h o Orc.zero s s' l r t he hJ hJ' hs hr

theorem writeBlind_escapeVal (v : Val) :
    WriteBlind (fun _ => True) (fun mm => (Except.ok (mm.escapeVal v) : Except Outcome Mem).map
      fun m1 => ((), m1)) := by
  intro m m' h _ _
  refine .inr (.inr (.inr ⟨(), _, _, rfl, rfl, ?_, trivial, trivial⟩))
  unfold Mem.escapeVal
  generalize v.ptrBlocks = bs
  induction bs generalizing m m' with
  | nil => exact h
  | cons b bs ih => exact ih _ _ (h.escape b)

theorem selfR_envResume [Who] (e : EnvFrame) (r : Ret) :
    SelfR (fun _ => True) (EnvFrame.resume e r : M (CallFrame ⊕ Ret)) := by
  cases r with
  | ret v =>
    simp only [EnvFrame.resume]
    split
    · exact SelfR.bind (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => SelfR.pure' _
    · exact SelfR.pure' _
    · simp only [wholeMem_mem]
      refine SelfR.get_bind (fun _ => rfl) fun s => ?_
      refine SelfR.bind ?_ fun _ => ?_
      · split
        · exact SelfR.unsupported' _
        · exact SelfR.pure' _
      refine SelfR.bind (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => ?_
      refine SelfR.bind (SelfR.modify' (noteHeld_blind _) (fun _ => rfl)) fun _ => ?_
      exact SelfR.bind (SelfR.memWrite' (writeBlind_escapeVal v)) fun _ => SelfR.pure' _
  | unwind _ =>
    simp only [EnvFrame.resume]
    split
    · exact SelfR.bind (SelfR.emit' _) fun _ => SelfR.throw' _
    · exact SelfR.throw' _

theorem envResumeSimA : EnvResumeSimAStmt := by
  intro p m file o x x' hP r e st _
  haveI : Who := Who.main
  exact RunSim.of_selfR (J := fun _ => True) (selfR_envResume e r) (env_zero_of_libOk hP.2.2.2.1)
    trivial trivial hP.2.2.2.2.2.1

/-! ### `init` (a frame set-up reads only block counts and address presence; `J := True`) -/
theorem selfT_func? (m : Module) (f : FnId) : SelfR (fun _ => True) (m.func? f : M Func) := by
  unfold Module.func?
  split
  · exact SelfR.pure' _
  · exact SelfR.throwIllFormed' _

theorem selfT_decl? (m : Module) (d : DeclId) : SelfR (fun _ => True) (m.decl? d : M Decl) := by
  unfold Module.decl?
  split
  · exact SelfR.pure' _
  · exact SelfR.throwIllFormed' _

section
variable [Who]

theorem selfT_actMark (nf : Bool) : SelfR (fun _ => True) (LHeap.access ‹Who› (.actMark nf) : M Nat) := by
  have e : (LHeap.access ‹Who› (.actMark nf) : M Nat) = memRead (fun mm => .ok mm.blocks.size) := by
    apply SemM.ext; intro o s; rw [run_access_actMark, run_memRead]
  rw [e]
  exact SelfR.memRead' fun m m' h _ _ => by
    show m.blocks.size = m'.blocks.size
    exact h.size

omit [Who] in
theorem writeBlind_pushFrameB (cfg : SemCfg) (f : Nat) :
    WriteBlind (fun _ => True) (fun (mm : Mem) => (mm.pushFrameB cfg f).map fun m1 => ((), m1)) := by
  intro m m' hr _ _
  rcases AddrRen.pushFrameB hr cfg f with ⟨e, h1, h2⟩ | ⟨m1, m1', h1, h2, h3⟩
  · exact .inr (.inr (.inl ⟨e, e, by simp only [h1]; rfl, by simp only [h2]; rfl, OutRel.refl e⟩))
  · exact .inr (.inr (.inr ⟨(), m1, m1', by simp only [h1]; rfl, by simp only [h2]; rfl, h3,
      trivial, trivial⟩))

theorem selfT_pushFrame (cfg : SemCfg) (f : Nat) :
    SelfR (fun _ => True) (LHeap.access ‹Who› (.pushFrame cfg f) : M Unit) := by
  have e : (LHeap.access ‹Who› (.pushFrame cfg f) : M Unit) = memWrite (·.pushFrameB cfg f) := rfl
  rw [e]
  exact SelfR.memWrite' (writeBlind_pushFrameB cfg f)

theorem selfT_applyLeaf (v : Val) : SelfR (fun _ => True) (ValMd.applyLeaf {} v : M Val) := by
  cases v with
  | int n x => rw [applyLeaf_empty_int']; exact SelfR.pure' _
  | ptr p =>
    rw [applyLeaf_empty_ptr]
    refine SelfR.memRead' fun m m' h _ _ => ?_
    show (if (p.addr? m).isSome then Val.ptr p else .ptr .poison) =
      (if (p.addr? m').isSome then Val.ptr p else .ptr .poison)
    rw [addr?_isSome_ren h p]
  | _ => exact SelfR.pure' _

theorem selfT_checkAttrs_empty (v : Val) : SelfR (fun _ => True) (checkAttrs "parameter" {} v : M Val) := by
  have e : (checkAttrs "parameter" {} v : M Val) = ValMd.applyPoison {} v := by
    simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
    simp
  rw [e]
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    exact SelfR.bind (SelfR.mapM_list fun a => selfT_applyLeaf a) fun _ => SelfR.pure' _
  | _ => unfold ValMd.applyPoison; exact selfT_applyLeaf _

omit [Who] in
theorem selfT_enterActive (m : Module) (f : FnId) :
    SelfR (fun _ => True) (enterActive m f : M Unit) := by
  unfold enterActive
  semwalk (disch := first | rfl | (intro s; rfl))
  all_goals exact selfT_func? m _

theorem selfT_pushAct (a : FnAttrs) : SelfR (fun _ => True) (pushAct a : M Unit) := by
  unfold pushAct
  semwalk (disch := first | rfl | (intro s; rfl))
  all_goals exact selfT_actMark _

omit [Who] in
theorem selfT_bindRoots (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs) (args : List Val) :
    SelfR (fun _ => True) (bindRoots cfg eff ps args : M (List Val)) := by
  unfold bindRoots
  dsimp only
  split
  · refine SelfR.get_bind (fun s => rfl) fun s => ?_
    -- LLVM2Lean `IR/Sem/Frame.lean`: a second check, at the `errno`-aware kinds
    split
    · split
      · exact SelfR.bind (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => SelfR.pure' _
      · exact SelfR.pure' _
    · exact SelfR.pure' _
  · exact SelfR.pure' _


omit [Who] in
theorem SelfR.mapM_mem {α β : Type} {J : Mem → Prop} {g : α → M β} :
    ∀ (xs : List α), (∀ a ∈ xs, SelfR J (g a)) → SelfR J (xs.mapM g)
  | [], _ => by rw [List.mapM_nil]; exact SelfR.pure' _
  | a :: as, h => by
    rw [List.mapM_cons]
    exact SelfR.bind (h a List.mem_cons_self) fun b =>
      SelfR.bind (SelfR.mapM_mem as fun x hx => h x (List.mem_cons_of_mem _ hx)) fun _ =>
        SelfR.pure' _

theorem selfT_initFn (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func) (site : FnAttrs)
    (hf : m.funcs[f]? = some fn) (hpa : ∀ x ∈ fn.paramAttrs, x = {}) (args : List Val) :
    SelfR (fun _ => True) (initFn cfg m f args site : M FnFrame) := by
  unfold initFn
  simp only [func?_of hf, pure_bind]
  split
  all_goals try refine SelfR.bind (SelfR.throwIllFormed' _) fun _ => ?_
  all_goals refine SelfR.bind (SelfR.mapM_mem _ fun x hx => ?_) fun _ => ?_
  all_goals try (
    obtain ⟨v, a⟩ := x
    have ha : a = {} := by
      obtain ⟨_, h2⟩ := List.of_mem_zip hx
      rcases List.mem_append.mp h2 with h2 | h2
      · exact hpa _ h2
      · exact (List.eq_of_mem_replicate h2)
    subst ha
    exact selfT_checkAttrs_empty v)
  all_goals
    refine SelfR.bind (selfT_enterActive m f) fun _ => ?_
    refine SelfR.bind (selfT_pushAct _) fun _ => ?_
    refine SelfR.bind (selfT_bindRoots cfg _ _ _) fun _ => ?_
    exact SelfR.bind (selfT_pushFrame cfg f) fun _ => SelfR.pure' _

theorem selfT_init (m : Module) (hm : Equiv.Corr.InF4L m) (c : CallTarget) :
    SelfR (fun _ => True) (IR.init {} m c : M CallFrame) := by
  obtain ⟨code, args, argTys, site⟩ := c
  cases code with
  | fn f =>
    unfold IR.init
    dsimp only
    cases hf : m.funcs[f]? with
    | none =>
      simp only [Module.func?, hf]
      exact SelfR.throw' _
    | some fn =>
      have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hf
      simp only [func?_of hf, pure_bind, varargs_of_InF4L hm hfn, Bool.false_eq_true, ite_false]
      have hI := SelfR.bind (selfT_initFn {} m f fn site hf (paramAttrs_of_InF4L hm hfn) args)
        fun fr => SelfR.pure' (J := fun _ => True) (CallFrame.fn fr)
      split
      · exact SelfR.bind (SelfR.unsupported' _) fun _ => hI
      · exact hI
  | decl d =>
    unfold IR.init
    dsimp only
    exact SelfR.bind (selfT_decl? m d) fun _ => SelfR.pure' _
  | block _ _ =>
    unfold IR.init
    exact SelfR.ub' _

omit [Who] in
theorem inF4L_of_pairA {p : Equiv.Fragment.Prog} {m : Module} {file : String} {o : Orc}
    {x x' : MCfg} (hP : PairA p m file o x x') : Equiv.Corr.InF4L m := by
  obtain ⟨⟨hp, hi, hc, -, -⟩, -⟩ := hP
  exact Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 p hp) hp hi hc

end

theorem initSimA : InitSimAStmt := by
  intro p m file o x x' hP c st _
  haveI : Who := Who.main
  exact RunSim.of_selfR (J := fun _ => True) (selfT_init m (inF4L_of_pairA hP) c)
    (env_zero_of_libOk hP.2.2.2.1) trivial trivial hP.2.2.2.2.2.1

theorem addrFree_noModRef (v : Bool) : AddrFree fun k => { k with noModRef := v } := fun _ => rfl

theorem blind_setNoModRef (bs : List BlockId) (v : Bool) :
    ∀ m : Mem, Mem.blind (m.setNoModRef bs v) = (Mem.blind m).setNoModRef bs v := by
  induction bs with
  | nil => intro m; rfl
  | cons b bs ih =>
    intro m
    simp only [Mem.setNoModRef, List.foldl_cons] at ih ⊢
    rw [ih, blind_modifyMeta _ _ (addrFree_noModRef v)]

theorem blind_hideMem (s : St) (h : Bool) : Mem.blind (s.hideMem h) = (St.blind s).hideMem h := by
  unfold St.hideMem
  have hk : (s.mem.setFrameHidden h).stack = ((Mem.blind s.mem).setFrameHidden h).stack := by
    rw [← blind_setFrameHidden]; rfl
  rw [blind_setNoModRef, blind_setFrameHidden, hk]
  rfl

theorem StRen.hideMem {s s' : St} (hs : StRen s s') (h : Bool) : AddrRen (s.hideMem h) (s'.hideMem h) := by
  unfold AddrRen
  rw [blind_hideMem, blind_hideMem, hs]

section
variable [Who]

theorem selfT_hideFrame {fn : Func} (hb : fn.paramAttrs.all (·.byval.isNone) = true) (ρ : Env)
    (h : Bool) : SelfR (fun _ => True) (hideFrame fn ρ h : M Unit) := by
  intro o o' s s' l r t _ _ _ hs hx
  rw [Equiv.Sim.L.run_hideFrame hb] at hx
  cases hx
  refine .inr (.inr ⟨.ok (), _, by rw [Equiv.Sim.L.run_hideFrame hb], rfl, ?_, trivial, trivial⟩)
  exact StRen.setMem hs (StRen.hideMem hs h)

end
section
variable [Who]

theorem selfT_applyPoison (v : Val) : SelfR (fun _ => True) (ValMd.applyPoison {} v : M Val) := by
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    exact SelfR.bind (SelfR.mapM_list fun a => selfT_applyLeaf a) fun _ => SelfR.pure' _
  | _ => unfold ValMd.applyPoison; exact selfT_applyLeaf _

theorem selfT_checkAttrsAll (what : String) (v : Val) :
    SelfR (fun _ => True) (checkAttrsAll what [{}, {}] {} v : M Val) := by
  rw [R.checkAttrsAll_empty]
  exact SelfR.bind (selfT_applyPoison v) fun a =>
    SelfR.bind (selfT_applyPoison a) fun b => selfT_applyPoison b

theorem selfT_exitParams (fin unw : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs), (∀ x ∈ ps, x = {}) → ∀ i,
      SelfR (fun _ => True) (exitParams fin unw arg ps i : M Unit)
  | [], _, _ => SelfR.pure' _
  | a :: as, h, i => by
    have ha : a = {} := h a List.mem_cons_self
    subst ha
    unfold exitParams
    simp only [Bool.or_self, Bool.false_eq_true,
      ite_false, List.isEmpty_nil, Bool.not_true, Bool.and_false]
    exact selfT_exitParams fin unw arg as (fun x hx => h x (List.mem_cons_of_mem _ hx)) (i + 1)

omit [Who] in
theorem SelfR.ite_bind {α : Type} {J : Mem → Prop} {c : Prop} [Decidable c] {x : M PUnit} {k : M α}
    (hx : SelfR J x) (hk : SelfR J k) : SelfR J (if c then x >>= (fun _ => k) else k) := by
  split
  · exact SelfR.bind hx fun _ => hk
  · exact hk

/-- **`fnResume` at an F4 frame is blind** (no memory invariant). -/
theorem selfT_fnResume {m : Module} (hm : Equiv.Corr.InF4L m) {fr : FnFrame} (hf : FrameF4 fr)
    (r : Ret) : SelfR (fun _ => True) (fnResume m fr r : M (CallFrame ⊕ Ret)) := by
  obtain ⟨hk, hsa, hsr, hmd, harg, hcc, hcr, hcl⟩ := hf
  have hk' : fr.k = .inst := by
    cases h : fr.k with
    | inst => rfl
    | invoke n u => exact absurd h (hk n u)
  unfold fnResume
  rw [hcc, releaseCopies_zero, pure_bind]
  unfold Module.func?
  split
  · rename_i fn hfn
    rw [pure_bind]
    have hfn' : fn ∈ m.funcs := Array.mem_of_getElem? hfn
    have hpa := paramAttrs_of_InF4L hm hfn'
    have hbv : fn.paramAttrs.all (·.byval.isNone) = true :=
      List.all_eq_true.mpr fun a ha => by rw [hpa a ha]; rfl
    dsimp only
    refine SelfR.ite_bind (selfT_hideFrame hbv _ _) ?_
    cases r with
    | ret v =>
      dsimp only
      rw [hcr, hcl, R.callResult_plain v hsa hsr hmd harg, hk']
      exact SelfR.bind (selfT_checkAttrsAll _ v) fun w => SelfR.pure' _
    | unwind e =>
      dsimp only
      rw [hsa, R.unwindArgs_plain _ _ harg, R.unwindCopies_plain _ _ harg, hk']
      simp only [Bool.false_eq_true, ite_false, padFor, pure_bind]
      have hv := varargs_of_InF4L hm hfn'
      refine SelfR.bind (by unfold vaExit; rw [hv]; exact SelfR.pure' _) fun _ => ?_
      have h2 : SelfR (fun _ => True) (do
          exitParams true true (fun x => fr.env[x]?) fn.paramAttrs 0
          popFrame
          pure (Sum.inr (Ret.unwind e)) : M (CallFrame ⊕ Ret)) :=
        SelfR.bind (selfT_exitParams _ _ _ _ hpa 0) fun _ =>
          SelfR.bind (selfR_popFrame (J := fun _ => True) fun _ _ _ _ => trivial) fun _ =>
            SelfR.pure' _
      split
      · exact SelfR.bind (SelfR.ub' _) fun _ => h2
      · exact h2
  · exact RSI.bind (RSI.throw (Rv := fun (_ _ : Func) => False) _) fun _ _ h => h.elim
end

/-! ### `fnStep` at a step of kind `.call` (blind at an F4 module; `J := True`)

A call of a defined or external callee evaluates F4 operands (`opdL4`) and plain arguments, whose
checks read no memory but `applyLeaf`'s liveness test (`addr?_isSome_ren`); `ret` checks the
empty return attributes and leaves through `exitParams` at default attributes and `popFrame`. -/

section
variable [Who]

theorem selfT_opdEval (ρ : Env) : ∀ o : Opd, Equiv.Corr.opdL4 o = true →
    SelfR (fun _ => True) (o.eval ρ : M Val)
  | .loc lvl, _ => by
    cases hv : ρ[lvl]? with
    | some v => rw [Opd.eval_loc hv]; exact SelfR.pure' _
    | none => simp only [Opd.eval, hv]; exact SelfR.throw' _
  | .const c, h => by
    rw [Opd.eval_const]
    exact RSI.of_RS (RS.eval c (cblind_of_constL4 c h)) (fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ => trivial)

theorem selfT_checkArg (what : String) (v : Val) :
    RSI (fun s => (fun _ => True) s.mem) (fun a b => a = b ∧ ∃ w, a = ArgPre.val w)
      (checkArg what [{}, {}] v : M ArgPre) (checkArg what [{}, {}] v) := by
  have e : (checkAttrsAll what [{}, {}] {} v true : M Val) = (do
      let v1 ← ValMd.applyPoison {} v
      let v2 ← ValMd.applyPoison {} v1
      ValMd.applyPoison {} v2) := by
    unfold checkAttrsAll
    simp [show ({} : ParamAttrs).unchecked = none from rfl, checkDeref,
      show ({} : ParamAttrs).derefBytes = 0 from rfl]
  unfold checkArg
  rw [e]
  refine RSI.bind (SelfR.bind (selfT_applyPoison v) fun v1 =>
    SelfR.bind (selfT_applyPoison v1) fun v2 => selfT_applyPoison v2) fun w _ h => ?_
  subst h
  unfold checkAbi
  simp only [List.any_cons, List.any_nil]
  rw [argPre_eq_val (by decide)]
  exact RSI.pure ⟨rfl, w, rfl⟩

theorem selfT_checkCallArgs (ρ : Env) {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (args : List Arg), (∀ a ∈ args, Equiv.Corr.opdL4 a.val = true ∧ a.attrs = {}) →
      RSI (fun s => (fun _ => True) s.mem) (fun a b => a = b ∧ ∃ vs : List Val, a = vs.map ArgPre.val)
        (checkCallArgs ρ ps i args : M (List ArgPre)) (checkCallArgs ρ ps i args)
  | _, [], _ => by unfold checkCallArgs; exact RSI.pure ⟨rfl, [], rfl⟩
  | i, ⟨t, o, a⟩ :: as, h => by
    obtain ⟨ho, ha⟩ := h _ List.mem_cons_self
    simp only at ho ha; subst ha
    unfold checkCallArgs
    rw [hps i]
    refine RSI.bind (selfT_opdEval ρ o ho) fun v _ hv => ?_
    subst hv
    refine RSI.bind (selfT_checkArg _ v) fun x _ hx => ?_
    obtain ⟨rfl, w, rfl⟩ := hx
    refine RSI.bind (selfT_checkCallArgs ρ hps (i + 1) as fun b hb =>
      h b (List.mem_cons_of_mem _ hb)) fun xs _ hxs => ?_
    obtain ⟨rfl, ws, rfl⟩ := hxs
    exact RSI.pure ⟨rfl, w :: ws, rfl⟩

theorem selfT_evalCallArgs (cfg : SemCfg) (ρ : Env) {ps : List ParamAttrs}
    (hps : ∀ i, ps.getD i {} = {}) (i : Nat) (args : List Arg)
    (h : ∀ a ∈ args, Equiv.Corr.opdL4 a.val = true ∧ a.attrs = {}) (pend : Option String) :
    SelfR (fun _ => True) (evalCallArgs cfg 0 ρ ps i args pend : M (List Val)) := by
  unfold evalCallArgs
  refine RSI.bind (selfT_checkCallArgs ρ hps i args h) fun pre _ hpre => ?_
  obtain ⟨rfl, vs, rfl⟩ := hpre
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind]
  cases pend with
  | some why =>
    have e : (raiseRefused (some why) (vs.map ArgPre.val) : M Unit) = unsupported why := by
      induction vs with
      | nil => rfl
      | cons v vs ih => simp only [List.map_cons, raiseRefused]; exact ih
    rw [e]; exact RSI.bind (RSI.throw (Rv := fun (_ _ : Unit) => False) _) fun _ _ h => h.elim
  | none =>
    rw [Equiv.Sim.L.raiseRefused_vals, pure_bind, chargeCopies_zero, pure_bind,
      Equiv.Sim.L.makeCopies_vals]
    exact RSI.pure rfl

theorem selfT_checkStoreBacks_args (ρ : Env) {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {})
    (args : List Arg) (h : ∀ a ∈ args, Equiv.Corr.opdL4 a.val = true ∧ a.attrs = {}) {α : Type}
    (why : String) :
    SelfR (fun _ => True) (do
      let pre ← checkCallArgs ρ ps 0 args
      checkStoreBacks pre
      (unsupported why : M α)) := by
  refine RSI.bind (selfT_checkCallArgs ρ hps 0 args h) fun pre _ hpre => ?_
  obtain ⟨rfl, vs, rfl⟩ := hpre
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind]
  exact RSI.throw _

omit [Who] in
theorem funcL4_of_InF4L {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs) :
    Equiv.Corr.funcL4 false fn = true := by
  have h := hm.1
  simp only [Equiv.Corr.bodyL4?, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h
  exact h.2 fn hfn

omit [Who] in
theorem retAttrs_of_InF4L {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs) :
    fn.retAttrs = {} := by
  have h := funcL4_of_InF4L hm hfn
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

/-- **`beginCall` of a defined or external callee is blind** at an F4 module. -/
theorem selfT_beginCall (cfg : SemCfg) {m : Module} (hm : Equiv.Corr.InF4L m)
    (hdecl : UBFreeOracleIndepB.DeclAttrsNilL m) (fn : Func) (ρ : Env) (c : Call)
    {ha : Bool} (hc : Equiv.Corr.callL4 ha c = true) (hni : ∀ i, c.callee ≠ .intrinsic i) :
    SelfR (fun _ => True) (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  simp only [Equiv.Corr.callL4, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcal, hargs⟩, hat⟩, hra⟩, hmd⟩, hcc⟩, htk⟩, hva⟩, hps⟩, hret⟩, hin⟩ := hc
  subst hat hra hmd hcc
  have hat : args.all (fun a => a.attrs == {}) = true := by
    simp only [List.all_eq_true, beq_iff_eq]; exact fun a ha => (hargs a ha).2
  have hargs' : ∀ a ∈ args, Equiv.Corr.opdL4 a.val = true ∧ a.attrs = {} :=
    fun a ha => ⟨(hargs a ha).1.2, (hargs a ha).2⟩
  cases callee with
  | intrinsic i => exact absurd rfl (hni i)
  | indirect _ => simp at hcal
  | defined f =>
    simp only [beginCall, Callee.resolve, pure_bind]
    cases hg : m.funcs[f]? with
    | none =>
      simp only [codeTy, Module.func?, hg, bind_assoc]
      exact RSI.bind (RSI.throw (Rv := fun (_ _ : Func) => False) _) fun _ _ h => h.elim
    | some g =>
      have hgm : g ∈ m.funcs := Array.mem_of_getElem? hg
      have hpa := paramAttrs_of_InF4L hm hgm
      have hgr := retAttrs_of_InF4L hm hgm
      have hgv := varargs_of_InF4L hm hgm
      simp only [codeTy, Code.paramAttrs, Code.retAttrs, Module.func?, hg, pure_bind]
      split
      · simp only [pure_bind, hg, hgr, hgv, Bool.false_eq_true, ↓reduceIte]
        have hps' : ∀ i, (g.paramAttrs.map ParamAttrs.valueChecks).getD i {} = {} := by
          intro i
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
          cases hi : g.paramAttrs[i]? with
          | none => rfl
          | some a => rw [hpa a (List.mem_of_getElem? hi)]; rfl
        have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
        have hmis : abiMismatch (args.map (·.attrs)) {} (g.paramAttrs.map ParamAttrs.valueChecks) {}
            g.ty.params.length = none := by
          simp only [abiMismatch]
          rw [Equiv.Sim.HeapCallSim4.abiMismatchArgs_plain' hps' 0 _ (by
            simp only [List.all_eq_true] at hsite ⊢
            exact fun x hx => hsite x (List.mem_of_mem_take hx))]
          rfl
        have hrd := abiMismatchReads_none hmis
        have href := Equiv.Sim.HeapCallSim4.argsRefusal_plain' hps' 0 args hat
        have hch : Call.copyCharge ⟨.defined f, fty, args, {}, {}, tk, {}, none⟩ cfg = 0 := by
          simp only [Call.copyCharge, byvalBytes]
          refine Equiv.Sim.L.byvalBytes_plain _ _ 0 ?_
          simpa [List.all_map] using hat
        simp only [hrd, hmis, href, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Option.orElse_none, Equiv.Sim.Call.siteAddrRefusal_nil 0 args hat, hch]
        split
        · exact selfT_checkStoreBacks_args ρ hps' args hargs' _
        · refine SelfR.bind (selfT_evalCallArgs cfg ρ hps' 0 args hargs' _) fun vs => ?_
          simp only [vaNoteCall, hgv, Bool.false_eq_true, ↓reduceIte, pure_bind]
          exact SelfR.pure' _
      · simp only [pure_bind]
        exact selfT_checkStoreBacks_args ρ (fun _ => rfl) args hargs' _
  | external d =>
    simp only [beginCall, Callee.resolve, pure_bind]
    cases hg : m.decls[d]? with
    | none =>
      simp only [codeTy, Module.decl?, hg, bind_assoc]
      exact RSI.bind (RSI.throw (Rv := fun (_ _ : Decl) => False) _) fun _ _ h => h.elim
    | some dc =>
      obtain ⟨hpa, hgr⟩ := hdecl dc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))
      simp only [codeTy, Code.paramAttrs, Code.retAttrs, Module.decl?, hg, pure_bind]
      split
      · simp only [pure_bind, hg, hgr]
        have hps0 : ∀ x ∈ dc.paramAttrs.map ParamAttrs.valueChecks, x = {} := by
          intro x hx
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
          rw [hpa a ha]; rfl
        have hgetD : ∀ {ps : List ParamAttrs}, (∀ x ∈ ps, x = {}) → ∀ i, ps.getD i {} = {} := by
          intro ps h i
          simp only [List.getD_eq_getElem?_getD]
          cases hi : ps[i]? with
          | none => rfl
          | some a => exact h a (List.mem_of_getElem? hi)
        have hps' := hgetD hps0
        have hpsV : ∀ i, (if dc.ty.varargs = true then
            varargSources dc.ty.params.length (dc.paramAttrs.map ParamAttrs.valueChecks) args
            else dc.paramAttrs.map ParamAttrs.valueChecks).getD i {} = {} := by
          split
          · refine hgetD fun x hx => ?_
            simp only [varargSources, List.mem_append, List.mem_replicate, List.mem_map] at hx
            rcases hx with (hx | ⟨_, rfl⟩) | ⟨a, ha, rfl⟩
            · exact hps0 x (List.mem_map.mpr hx)
            · rfl
            · rw [(hargs' a (List.mem_of_mem_drop ha)).2]
          · exact hps'
        have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
        have hmis : abiMismatch (args.map (·.attrs)) {} (dc.paramAttrs.map ParamAttrs.valueChecks) {}
            dc.ty.params.length = none := by
          simp only [abiMismatch]
          rw [Equiv.Sim.HeapCallSim4.abiMismatchArgs_plain' hps' 0 _ (by
            simp only [List.all_eq_true] at hsite ⊢
            exact fun x hx => hsite x (List.mem_of_mem_take hx))]
          rfl
        have hrd := abiMismatchReads_none hmis
        have href := Equiv.Sim.HeapCallSim4.argsRefusal_plain' hpsV 0 args hat
        have hch : Call.copyCharge ⟨.external d, fty, args, {}, {}, tk, {}, none⟩ cfg = 0 := by
          simp only [Call.copyCharge, byvalBytes]
          refine Equiv.Sim.L.byvalBytes_plain _ _ 0 ?_
          simpa [List.all_map] using hat
        simp only [hrd, hmis, href, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Option.orElse_none, hch]
        split
        · exact selfT_checkStoreBacks_args ρ hpsV args hargs' _
        · refine SelfR.bind (selfT_evalCallArgs cfg ρ hpsV 0 args hargs' _) fun vs => ?_
          have hva' : vaNoteCall dc.ty (Code.decl d) args = (pure () : M Unit) := by
            unfold vaNoteCall; split <;> rfl
          rw [hva', pure_bind]
          exact SelfR.pure' _
      · simp only [pure_bind]
        exact selfT_checkStoreBacks_args ρ (fun _ => rfl) args hargs' _

theorem selfT_checkAttrs_nil (what : String) (v : Val) :
    SelfR (fun _ => True) (checkAttrs what {} v : M Val) := by
  have e : (checkAttrs what {} v : M Val) = ValMd.applyPoison {} v := by
    simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
    simp
  rw [e]
  exact selfT_applyPoison v

omit [Who] in
theorem retViol_empty (t : FnTy) (ρ : Env) (v : Val) :
    ∀ (ps : List ParamAttrs), (∀ x ∈ ps, x = {}) → ∀ i, retViol t ρ v ps i = false
  | [], _, _ => rfl
  | a :: as, h, i => by
    have ha : a = {} := h a List.mem_cons_self
    subst ha
    simp only [retViol, Bool.false_and, Bool.false_or]
    exact retViol_empty t ρ v as (fun x hx => h x (List.mem_cons_of_mem _ hx)) (i + 1)

omit [Who] in
theorem outerWhy_none {fn : Func} (hpa : ∀ x ∈ fn.paramAttrs, x = {})
    (hra : fn.retAttrs = {}) (ρ : Env) (v : Val) : fn.outerWhy? ρ v = none := by
  simp only [Func.outerWhy?, retViol_empty fn.ty ρ v fn.paramAttrs hpa 0, hra,
    show ({} : ParamAttrs).noalias = false from rfl, Bool.false_and, Bool.false_eq_true, ite_false]

omit [Who] in
theorem capRestr_empty : ∀ (ps : List ParamAttrs), (∀ x ∈ ps, x = {}) → capRestr ps = false
  | [], _ => rfl
  | a :: as, h => by
    have ha : a = {} := h a List.mem_cons_self
    subst ha
    simp only [capRestr_cons]
    exact capRestr_empty as (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- **`leave` of an F4 definition is blind** (no memory invariant). -/
theorem selfT_leave {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs)
    (ρ : Env) (r : Ret) : SelfR (fun _ => True) (leave fn ρ r : M StepRes) := by
  have hpa := paramAttrs_of_InF4L hm hfn
  unfold leave
  refine SelfR.bind (by unfold vaExit; rw [varargs_of_InF4L hm hfn]; exact SelfR.pure' _)
    fun _ => ?_
  cases r with
  | unwind e =>
    dsimp only
    have hk : SelfR (fun _ => True) (do
        exitParams true true (fun x => ρ[x]?) fn.paramAttrs 0
        popFrame
        pure (Sum.inr (Sum.inl (Ret.unwind e))) : M StepRes) :=
      SelfR.bind (selfT_exitParams _ _ _ _ hpa 0) fun _ =>
        SelfR.bind (selfR_popFrame (J := fun _ => True) fun _ _ _ _ => trivial) fun _ =>
          SelfR.pure' _
    split
    · exact SelfR.bind (SelfR.ub' _) fun _ => hk
    · exact hk
  | ret v =>
    dsimp only
    simp only [outerWhy_none hpa (retAttrs_of_InF4L hm hfn) ρ v, Option.isSome_none,
      capRestr_empty _ hpa, retAttrs_of_InF4L hm hfn, Bool.false_and, Bool.false_eq_true, ite_false]
    simp only [pure_bind]
    have hk : SelfR (fun _ => True) (do
        exitParams true false (fun x => ρ[x]?) fn.paramAttrs 0
        popFrame
        pure (Sum.inr (Sum.inl (Ret.ret v))) : M StepRes) :=
      SelfR.bind (selfT_exitParams _ _ _ _ hpa 0) fun _ =>
        SelfR.bind (selfR_popFrame (J := fun _ => True) fun _ _ _ _ => trivial) fun _ =>
          SelfR.pure' _
    split
    · exact SelfR.bind (SelfR.ub' _) fun _ => hk
    · exact hk

omit [Who] in
theorem blockL4_of_InF4L {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs)
    {b : Block} (hb : b ∈ fn.blocks) :
    b.insts.all (Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn)) = true ∧
      Equiv.Corr.termL4 b.term = true := by
  have h := funcL4_of_InF4L hm hfn
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨k, hk⟩ := Equiv.Corr.mem_zipIdx_of_mem (Array.mem_toList_iff.mpr hb)
  have h2 := h.1.2 _ hk
  simp only [Equiv.Corr.blockL4, Bool.and_eq_true] at h2
  exact ⟨h2.1.2, h2.2⟩

/-- **`fnStep` at a step of kind `.call`** (a call of a defined or external callee, or `ret`) of
an F4 module is blind (no memory invariant). -/
theorem selfT_fnStep_call (cfg : SemCfg) {m : Module} (hm : Equiv.Corr.InF4L m)
    (hdecl : UBFreeOracleIndepB.DeclAttrsNilL m) (fr : FnFrame) (st : List CallFrame)
    (hk : UBFreeOracleIndepAStepKind.stepKind m (.exec (.fn fr) st) = .call) :
    SelfR (fun _ => True) (fnStep cfg m fr : M StepRes) := by
  simp only [UBFreeOracleIndepAStepKind.stepKind] at hk
  cases hf : m.funcs[fr.fn]? with
  | none => simp only [hf] at hk; cases hk
  | some fn =>
  simp only [hf] at hk
  cases hb : fn.blocks[fr.blk]? with
  | none => simp only [hb] at hk; cases hk
  | some b =>
  simp only [hb] at hk
  have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hf
  have hbm : b ∈ fn.blocks := Array.mem_of_getElem? hb
  obtain ⟨hins, hterm⟩ := blockL4_of_InF4L hm hfn hbm
  unfold fnStep
  simp only [Module.func?, hf, Func.block?, hb, pure_bind]
  cases hi : b.insts[fr.pc]? with
  | some i =>
    simp only [hi] at hk
    have hiL : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) i = true :=
      List.all_eq_true.mp hins _ (List.mem_of_getElem? hi)
    cases i with
    | call c =>
      have hc : Equiv.Corr.callL4 (Equiv.Corr.hasAllocaL fn) c = true := by
        simpa [Equiv.Corr.instL4] using hiL
      have hni : ∀ i, c.callee ≠ .intrinsic i := by
        intro i h
        simp only [UBFreeOracleIndepAStepKind.instKind, h] at hk
        cases i <;> simp at hk
      simp only
      refine SelfR.bind (selfT_beginCall cfg hm hdecl fn fr.env c hc hni) fun r => ?_
      cases r with
      | inr v => exact SelfR.pure' _
      | inl tgt =>
        dsimp only
        have hbv : fn.paramAttrs.all (·.byval.isNone) = true :=
          List.all_eq_true.mpr fun a ha => by rw [paramAttrs_of_InF4L hm hfn a ha]; rfl
        refine SelfR.ite_bind (selfT_hideFrame hbv _ _) ?_
        refine SelfR.bind ?_ fun _ => SelfR.pure' _
        unfold CallTarget.retAttrs Code.retAttrs
        split
        · exact SelfR.bind (selfT_func? m _) fun _ => SelfR.pure' _
        · exact SelfR.bind (selfT_decl? m _) fun _ => SelfR.pure' _
        · exact SelfR.pure' _
    | _ => simp [UBFreeOracleIndepAStepKind.instKind] at hk
  | none =>
    simp only [hi] at hk
    simp only
    cases ht : b.term with
    | ret o =>
      cases o with
      | none => exact selfT_leave hm hfn _ _
      | some o =>
        rw [ht] at hterm
        have ho : Equiv.Corr.opdL4 o = true := by simpa [Equiv.Corr.termL4] using hterm
        simp only [retAttrs_of_InF4L hm hfn]
        exact SelfR.bind (selfT_opdEval _ o ho) fun v =>
          SelfR.bind (selfT_checkAttrs_nil _ _) fun w => selfT_leave hm hfn _ _
    | _ => rw [ht] at hk; simp [UBFreeOracleIndepAStepKind.termKind] at hk
end

/-- **`FnCallSimAStmt`, closed**: the step is blind (`selfT_fnStep_call`), so the two oracles
agree from renamed states. -/
theorem fnCallSimA : FnCallSimAStmt := by
  intro p m file o x x' hP fr st hx hk
  obtain ⟨c, s⟩ := x
  simp only at hx
  subst hx
  exact RunSim.of_selfR (J := fun _ => True)
    (@selfT_fnStep_call Who.main {} m (inF4L_of_pairA hP) (declAttrsNilL_of_setting hP.1) fr st hk)
    (env_zero_of_libOk hP.2.2.2.1) trivial trivial hP.2.2.2.2.2.1

/-! ### `fnResume` (blind at an F4-shaped suspended frame; `J := True`) -/

/-- **`fnResume`, from `ResumeF4Stmt`** (`UBFreeOracleIndepAReachResume`, `.A.route`): the
caller of a reached return is F4-shaped, so the resume is blind. Only `ResumeF4Stmt`'s first
conjunct (`FrameF4 fr`) is used; `PairA`'s `Setting`/`startL`/`LibOk` give its `InSetting`. -/
theorem fnResumeSimA_of (hS : UBFreeOracleIndepAReachResume.ResumeF4Stmt) :
    FnResumeSimAStmt := by
  intro p m file o x x' hP r fr st hx
  obtain ⟨f, args, hst, hr, -⟩ := hP.2.2.1
  obtain ⟨c, s⟩ := x
  simp only at hx
  subst hx
  have hf := (hS m f args o ⟨p, file, hP.1, hst, hP.2.2.2.1⟩ r fr st s hr).1
  exact RunSim.of_selfR (J := fun _ => True) (@selfT_fnResume Who.main _ (inF4L_of_pairA hP) _ hf r)
    (env_zero_of_libOk hP.2.2.2.1) trivial trivial hP.2.2.2.2.2.1

/-- **`StepSimAOn .call` from `envStep` alone** (with `.A.route`'s `ResumeF4Stmt`): `init`,
`fnStep` at kind `.call`, `fnResume` and `EnvFrame.resume` are closed here (`initSimA`,
`fnCallSimA`, `fnResumeSimA_of`, `envResumeSimA`). -/
theorem stepSimA_call_of_env (hS : UBFreeOracleIndepAReachResume.ResumeF4Stmt)
    (hE : EnvCallSimAStmt) : StepSimAOn .call :=
  stepSimA_call_of initSimA fnCallSimA hE (fnResumeSimA_of hS) envResumeSimA

/-! ### `envStep` at kind `.call` (blind under `MemJ4 A` and live arguments) -/

/-- `x` is blind under the memory invariant `J`, with the postcondition `P` on its result. -/
def SelfJ {α : Type} (J : Mem → Prop) (P : α → Prop) (x : M α) : Prop :=
  RSI (fun s => J s.mem) (fun a b => a = b ∧ P a) x x

/-- A value that avoids `A` and is live in every memory satisfying `J`. -/
def LiveAvoid (J : Mem → Prop) (A : List BlockId) (v : Val) : Prop :=
  VAvoid A v ∧ ∀ mm, J mm → VLive mm v

section EnvKit
variable {J : Mem → Prop}

theorem SelfJ.pure' {α : Type} {P : α → Prop} {a : α} (h : P a) : SelfJ J P (Pure.pure a : M α) :=
  RSI.pure ⟨rfl, h⟩

theorem SelfJ.bind' {α β : Type} {P : α → Prop} {Q : β → Prop} {x : M α} {f : α → M β}
    (hx : SelfJ J P x) (hf : ∀ a, P a → SelfJ J Q (f a)) : SelfJ J Q (x >>= f) :=
  RSI.bind hx fun a _ h => h.1 ▸ hf a h.2

theorem SelfJ.bindS {α β : Type} {P : α → Prop} {x : M α} {f : α → M β}
    (hx : SelfJ J P x) (hf : ∀ a, P a → SelfR J (f a)) : SelfR J (x >>= f) :=
  RSI.bind hx fun a _ h => h.1 ▸ hf a h.2

theorem SelfJ.bindR {α β : Type} {Q : β → Prop} {x : M α} {f : α → M β}
    (hx : SelfR J x) (hf : ∀ a, SelfJ J Q (f a)) : SelfJ J Q (x >>= f) :=
  RSI.bind hx fun a _ h => h ▸ hf a

theorem SelfJ.memRead' {α : Type} {P : α → Prop} {f : Mem → Except Outcome α}
    (h : ReadBlind J f) (hP : ∀ mm a, f mm = .ok a → P a) : SelfJ J P (memRead f : M α) := by
  intro o o' s s' l r t _ hI hI' hs hx
  rw [run_memRead] at hx; cases hx
  refine .inr (.inr ⟨_, _, run_memRead _ _ _, ?_, hs, hI, hI'⟩)
  have hR := h _ _ hs.mem hI hI'
  cases h1 : f s.mem <;> cases h2 : f s'.mem <;> rw [h1, h2] at hR
  · exact hR
  · exact hR.elim
  · exact hR.elim
  · exact ⟨hR, hP _ _ h1⟩

theorem SelfJ.get_bind {α : Type} {P : α → Prop} {k : St → M α} (hk : ∀ s, k (St.blind s) = k s)
    (hk' : ∀ s, SelfJ J P (k s)) : SelfJ J P (get >>= k) := by
  have e : ∀ o s, (get >>= k : M α).run o s = (k s).run o s := fun o s => by
    rw [run_bind_ok (IR.run_get o s), T.prepend_nil]
  intro o o' s s' l r t he hI hI' hs hx
  rw [e] at hx
  have hks : k s' = k s := by rw [← hk s', ← hk s]; exact congrArg k hs.symm
  rw [e, hks]
  exact hk' s o o' s s' l r t he hI hI' hs hx

theorem SelfJ.mapM' {α β : Type} {Pa : α → Prop} {Pb : β → Prop} {g : α → M β}
    (hg : ∀ a, Pa a → SelfJ J Pb (g a)) :
    ∀ xs : List α, (∀ a ∈ xs, Pa a) → SelfJ J (fun ys => ∀ b ∈ ys, Pb b) (xs.mapM g)
  | [], _ => SelfJ.pure' (by simp)
  | a :: as, h => by
    rw [List.mapM_cons]
    refine SelfJ.bind' (hg a (h a List.mem_cons_self)) fun b hb => ?_
    refine SelfJ.bind' (SelfJ.mapM' hg as fun x hx => h x (List.mem_cons_of_mem _ hx)) fun bs hbs => ?_
    exact SelfJ.pure' fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hb
      · exact hbs y hy

theorem SelfJ.liftExcept_post {α : Type} {P : α → Prop} (x : Except Outcome α)
    (h : ∀ a, x = .ok a → P a) : SelfJ J P (IR.liftExcept x : M α) := by
  cases x with
  | ok a => exact SelfJ.pure' (h a rfl)
  | error e => exact RSI.throw e

end EnvKit

section EnvArm
variable [Who] {J : Mem → Prop} {A : List BlockId}

theorem selfJ_applyLeaf {v : Val} (hv : LiveAvoid J A v) :
    SelfJ J (LiveAvoid J A) (ValMd.applyLeaf {} v : M Val) := by
  cases v with
  | int n x => rw [applyLeaf_empty_int']; exact SelfJ.pure' hv
  | ptr p =>
    rw [applyLeaf_empty_ptr]
    refine SelfJ.memRead' (fun m m' h _ _ => ?_) fun mm a ha => ?_
    · show (if (p.addr? m).isSome then Val.ptr p else .ptr .poison) =
        (if (p.addr? m').isSome then Val.ptr p else .ptr .poison)
      rw [addr?_isSome_ren h p]
    · cases ha
      split
      · exact hv
      · exact ⟨.ptr _ (PAvoid.poison A), fun _ _ => .poison⟩
  | _ => exact SelfJ.pure' hv

theorem selfJ_checkAttrs_empty (what : String) {v : Val} (hv : LiveAvoid J A v) :
    SelfJ J (LiveAvoid J A) (checkAttrs what {} v : M Val) := by
  have e : (checkAttrs what {} v : M Val) = ValMd.applyPoison {} v := by
    simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
    simp
  rw [e]
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    have hvs : ∀ a ∈ vs, LiveAvoid J A a := fun a ha =>
      ⟨by cases hv.1 with | vec _ h => exact h a ha,
       fun mm hm => by cases hv.2 mm hm with | vec _ h => exact h a ha⟩
    refine SelfJ.bind' (SelfJ.mapM' (fun a ha => selfJ_applyLeaf ha) vs hvs) fun ws hws => ?_
    exact SelfJ.pure' ⟨.vec _ fun w hw => (hws w hw).1,
      fun mm hm => .vec _ fun w hw => (hws w hw).2 mm hm⟩
  | _ => exact selfJ_applyLeaf hv

theorem selfJ_checkArgs_builtin (what : String) {ps : List ParamAttrs} (hp : ∀ a ∈ ps, a = {})
    {args : List Val} (ha : ∀ v ∈ args, LiveAvoid J A v) :
    SelfJ J (fun vs => ∀ v ∈ vs, LiveAvoid J A v)
      (checkArgs what Libc.builtinChecks ps args : M (List Val)) := by
  unfold checkArgs
  refine SelfJ.mapM' (Pa := fun x : Val × Nat => LiveAvoid J A x.1) (fun x hx => ?_) _ fun x hx =>
    ha _ (List.fst_mem_of_mem_zipIdx hx)
  obtain ⟨v, i⟩ := x
  show SelfJ J (LiveAvoid J A) (checkAttrs what (Libc.builtinChecks (paramAt ps i)) v)
  rw [paramAt_empty hp, builtinChecks_empty]
  exact selfJ_checkAttrs_empty what hx

theorem selfJ_prelude (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (hp : ∀ a ∈ dc.paramAttrs, a = {})
    (ha : ∀ v ∈ e.args, LiveAvoid J A v) :
    SelfJ J (fun vs => ∀ v ∈ vs, LiveAvoid J A v) (Libc.prelude f e dc : M (List Val)) := by
  unfold Libc.prelude
  refine SelfJ.bind' (selfJ_checkArgs_builtin _ hp ha) fun args hargs => ?_
  dsimp only
  repeat' (first
    | exact SelfJ.pure' hargs
    | exact RSI.throw _
    | (refine SelfJ.get_bind (fun _ => rfl) fun _ => ?_)
    | (refine SelfJ.bindR (by semwalk (disch := first | rfl | (intro s; rfl))) fun _ => ?_)
    | split)

end EnvArm


section EnvStdio
variable {J : Mem → Prop} {A : List BlockId}

theorem selfR_checkEffectJ (p : PPtr) (n : Nat) (w d : Bool) :
    SelfR J (checkEffect p n w d : M (List Nat)) := by
  unfold checkEffect
  refine SelfR.get_bind (fun s => ?_) (fun s => ?_)
  · show (if (St.blind s).accessFree = true then _ else _) = if s.accessFree = true then _ else _
    have ha : (St.blind s).accessFree = s.accessFree := rfl
    rw [ha]
    split
    · rfl
    · cases p with
      | val q =>
        simp only [St.accessVerdict_eq, checkForeign_mem, rootSets_blind]
        rw [accessVerdictIn_blind,
          show (St.blind s).relaxNone = St.blind s.relaxNone from rfl, accessVerdictIn_blind]
        cases accessVerdictIn s q n w true with
        | error e =>
          cases accessVerdictIn s.relaxNone q n false true with
          | error e' => rfl
          | ok r => cases r with
            | none => rfl
            | some t => rfl
        | ok r => cases r with
          | none => rfl
          | some t => rfl
      | _ => rfl
  · split
    · exact SelfR.pure' _
    · split
      · rename_i q
        simp only [checkForeign_mem]
        refine SelfR.bind (SelfR.pure' _) fun _ => ?_
        split
        · split
          · split
            · exact SelfR.ub' _
            · exact SelfR.pure' _
            · exact SelfR.bind (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => SelfR.pure' _
          · exact SelfR.ub' _
        · exact SelfR.pure' _
        · exact SelfR.bind (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => SelfR.pure' _
      · exact SelfR.pure' _

theorem readCStr_go_ren4 {m m' : Mem} (h : AddrRen m m') (q : Ptr)
    (hv : ∃ k, m.meta? q.blk = some k ∧ k.live ≠ .dead)
    (hnf : ∀ o, NotFrag (m.byteAt q.blk o)) (left : Nat) :
    ∀ (fuel i : Nat) (acc : Array UInt8),
      Mem.readCStr.go m' q left fuel i acc = Mem.readCStr.go m q left fuel i acc
  | 0, _, _ => rfl
  | fuel + 1, i, acc => by
    have hl : ∀ (o : BitVec 64), m'.loadU (.int 8) (.val { blk := q.blk, off := o, tags := q.tags }) 1
        = m.loadU (.int 8) (.val { blk := q.blk, off := o, tags := q.tags }) 1 := fun o =>
      loadU_ren4 h (p := .val { blk := q.blk, off := o, tags := q.tags }) (.ptr _ hv) (.int 8) 1
        (fun q2 hq2 => by cases hq2; exact hnf)
    unfold Mem.readCStr.go
    simp only [hl, uninitAt_ren h, readCStr_go_ren4 h q hv hnf left fuel]

theorem readCStr_ren4 {m m' : Mem} (h : AddrRen m m') (hJ : MemJ4 A m) {p : PPtr} (hp : PAvoid A p)
    (hl : PLive m p) (max : Option Nat) : m'.readCStr p max = m.readCStr p max := by
  cases p with
  | noprov => rfl
  | poison => rfl
  | val q =>
    have hq : q.blk ∉ A := hp.1 q rfl
    have hv : ∃ k, m.meta? q.blk = some k ∧ k.live ≠ .dead := by
      cases hl with
      | ptr _ h => exact h
    obtain ⟨ad, hc⟩ := UBFreeOracleIndepARen.check_ren_notDead h (PLive.notDead hl) 1 1 .read
    have hhid : m'.hiddenAt q.blk = m.hiddenAt q.blk := by
      unfold Mem.hiddenAt
      rcases h.meta?_eq q.blk with ⟨h1, h2⟩ | ⟨k, a, h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; rfl
    have hsz : ((m'.meta? q.blk).map (·.size)) = ((m.meta? q.blk).map (·.size)) := by
      rcases h.meta?_eq q.blk with ⟨h1, h2⟩ | ⟨k, a, h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; rfl
    simp only [Mem.readCStr, Mem.deref, bind, Except.bind, hhid, hc, hsz]
    split
    · rfl
    · cases m.check q 1 1 .read with
      | error e => rfl
      | ok k =>
        simp only [Except.map]
        split
        · rfl
        · exact readCStr_go_ren4 h q hv (hJ.noFrag q.blk hq) _ _ _ _

theorem readCStr_blind4 {p : PPtr} (hp : PAvoid A p) (max : Option Nat) (ur : List Nat) :
    ReadBlind (fun mm => MemJ4 A mm ∧ PLive mm p)
      (fun mm => (mm.maskUnread p ur).readCStr p max) := by
  intro m m' h hJ _
  show ResRelU Eq ((m.maskUnread p ur).readCStr p max) ((m'.maskUnread p ur).readCStr p max)
  rw [readCStr_ren4 (h.maskUnread p ur) (hJ.1.maskUnread p ur) hp (hJ.2.maskUnread p ur) max]
  exact ResRelU.refl _


variable [Who]

theorem selfR_cStr4 (hJ4 : ∀ mm, J mm → MemJ4 A mm) {p : PPtr} (hp : PAvoid A p)
    (hl : ∀ mm, J mm → PLive mm p) (max : Option Nat) (defer : Bool) :
    SelfR J (Libc.cStr p max defer : M (List UInt8)) := by
  have hR : ∀ ur, ReadBlind J (fun mm => (mm.maskUnread p ur).readCStr p max) :=
    fun ur m m' h hm hm' =>
      readCStr_blind4 hp max ur m m' h ⟨hJ4 _ hm, hl _ hm⟩ ⟨hJ4 _ hm', hl _ hm'⟩
  unfold Libc.cStr
  simp only [access_mem, memAccess_readCStr]
  refine SelfR.bind (SelfR.memRead' (hR [])) fun bs => ?_
  split
  · exact SelfR.bind (selfR_checkEffectJ p _ false defer) fun ur => SelfR.memRead' (hR ur)
  · exact SelfR.bind (SelfR.pure' _) fun ur => SelfR.memRead' (hR ur)

theorem selfR_actMarkJ (nf : Bool) : SelfR J (LHeap.access ‹Who› (.actMark nf) : M Nat) := by
  have e : (LHeap.access ‹Who› (.actMark nf) : M Nat) = memRead (fun mm => .ok mm.blocks.size) := by
    apply SemM.ext; intro o s; rw [run_access_actMark, run_memRead]
  rw [e]
  exact SelfR.memRead' fun m m' h _ _ => by
    show m.blocks.size = m'.blocks.size
    exact h.size

theorem selfR_exitLimitsJ (b : Bool) : SelfR J (exitLimits b : M Unit) := by
  unfold exitLimits
  split
  · exact SelfR.pure' _
  · simp only [access_actExit_mem]
    exact SelfR.bind (SelfR.pure' _) fun _ => SelfR.modify' (fun _ => rfl) (fun _ => rfl)

theorem withLimits_selfJ {α : Type} {P : α → Prop} (e : EnvFrame) {x : M α} (stays : α → Bool)
    (hx : SelfJ J P x) : SelfJ J P (withLimits e x stays : M α) := by
  unfold withLimits
  refine SelfJ.bindR (selfR_actMarkJ _) fun _ => ?_
  refine SelfJ.bindR (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => ?_
  exact SelfJ.bind' hx fun r hr => SelfJ.bindR (selfR_exitLimitsJ _) fun _ => SelfJ.pure' hr

omit [Who] in
theorem selfR_writeJ (out : Array Char) : SelfR J (Libc.write out : M Unit) := selfR_writeW out _

theorem selfR_writeOrFailJ (out : Array Char) :
    SelfR J (Libc.writeOrFail out : M (Except Nat Nat)) := selfR_writeOrFailW out _

/-- `errnoSet` is blind at every `J` closed under writes of non-fragment bytes (`hJW`): a
failure stores `errno` (`Libc.errnoStore`, an `i32` initialiser, llvm2lean
IR/Sem/Libc/Base.lean:366-402). -/
theorem selfR_errnoSetJ
    (hJW : ∀ mm b o bs, (∀ x ∈ bs, NotFrag x) → J mm → J (mm.writeBytes b o bs))
    (e : EnvFrame) (dc : Decl) (failed : Bool) (code : Option Nat) :
    SelfR J (Libc.errnoSet e dc failed code : M Unit) := selfR_errnoSetW hJW e dc failed code

omit [Who] in
theorem selfR_outEnd?J (e : EnvFrame) : SelfR J (Libc.outEnd? e : M (Option Libc.Res)) := by
  unfold Libc.outEnd?
  refine SelfR.bind SelfR.chooseEnv' fun k => ?_
  split
  · exact SelfR.pure' _
  · exact SelfR.pure' _
  · exact SelfR.pure' _

theorem selfR_stdioTailJ
    (hJW : ∀ mm b o bs, (∀ x ∈ bs, NotFrag x) → J mm → J (mm.writeBytes b o bs))
    (e : EnvFrame) (dc : Decl) (out : Array Char) (res : Nat → Val) :
    SelfR J (do
      if let some r := ← Libc.outEnd? e then return r
      match ← Libc.writeOrFail out with
      | .ok j => return Libc.Res.ret (res j)
      | .error _ => do Libc.errnoSet e dc (code := none); return .ret Libc.eof : M Libc.Res) := by
  refine SelfR.bind (selfR_outEnd?J e) fun o => ?_
  split
  · exact SelfR.pure' _
  · refine SelfR.bind (selfR_writeOrFailJ out) fun wr => ?_
    split
    · exact SelfR.pure' _
    · exact SelfR.bind (selfR_errnoSetJ hJW e dc true none) fun _ => SelfR.pure' _

omit [Who] in
theorem selfR_natArgJ (w : Nat) (v : Val) : SelfR J (Libc.natArg w v : M Nat) := by
  unfold Libc.natArg
  refine SelfR.bind ?_ fun x => ?_
  · unfold Val.asInt
    split
    · split
      · exact SelfR.pure' _
      · exact SelfR.throwIllFormed' _
    · exact SelfR.throwIllFormed' _
  · split
    · exact SelfR.pure' _
    · exact SelfR.ub' _

/-- **`puts`/`putchar` under their limits** are blind under `J` when `J` gives `MemJ4 A` and the
arguments avoid `A` and are live under `J`. -/
theorem stdio_selfJ (hJ4 : ∀ mm, J mm → MemJ4 A mm)
    (hJW : ∀ mm b o bs, (∀ x ∈ bs, NotFrag x) → J mm → J (mm.writeBytes b o bs))
    (cfg : SemCfg) {m : Module} (e : EnvFrame)
    (dc : Decl) (f : Libc.Fn) (args : List Val) (hf : f = .puts ∨ f = .putchar)
    (hargs : ∀ v ∈ args, LiveAvoid J A v) :
    SelfR J (withLimits e (Libc.exec cfg m f e dc args) Libc.Res.endsRun : M Libc.Res) := by
  have h := withLimits_selfJ (J := J) (P := fun _ : Libc.Res => True) e Libc.Res.endsRun
    (x := Libc.exec cfg m f e dc args) ?_
  · exact RSI.mono h (fun _ _ h => h.1)
  refine RSI.mono (Rv := Eq) ?_ (fun a b h => ⟨h, trivial⟩)
  rcases hf with rfl | rfl
  · show SelfR J (Libc.execStdio cfg .puts e dc args : M Libc.Res)
    rcases args with _ | ⟨s, _ | ⟨b, rest⟩⟩
    · exact RSI.throw _
    · have hs : LiveAvoid J A s := hargs s List.mem_cons_self
      show SelfR J (do
        let bs ← Libc.cStr (← IR.liftExcept (Libc.ptrVal s))
        if let some r := ← Libc.outEnd? e then return r
        match ← Libc.writeOrFail ((bs.map Libc.byteChar).toArray.push '\n') with
        | .ok j => return .ret (.int 32 (.val (BitVec.ofNat 32 ((j + 1) % 2 ^ 31))))
        | .error _ => do Libc.errnoSet e dc (code := none); return .ret Libc.eof : M Libc.Res)
      have hpv := SelfJ.liftExcept_post (J := J)
        (P := fun p => PAvoid A p ∧ ∀ mm, J mm → PLive mm p) (Libc.ptrVal s) (fun p hp => by
          cases s with
          | ptr q =>
            cases hp
            refine ⟨?_, fun mm hm => hs.2 mm hm⟩
            cases hs.1 with | ptr _ h => exact h
          | _ => cases hp)
      refine SelfJ.bindS hpv fun p hp => ?_
      refine SelfR.bind (selfR_cStr4 hJ4 hp.1 hp.2 none false) fun bs => ?_
      exact selfR_stdioTailJ hJW e dc _ _
    · exact RSI.throw _
  · show SelfR J (Libc.execStdio cfg .putchar e dc args : M Libc.Res)
    rcases args with _ | ⟨c, _ | ⟨b, rest⟩⟩
    · exact RSI.throw _
    · show SelfR J (do
        let b := (← Libc.natArg 32 c) % 256
        if let some r := ← Libc.outEnd? e then return r
        match ← Libc.writeOrFail #[Char.ofNat b] with
        | .ok _ => return .ret (.int 32 (.val (BitVec.ofNat 32 b)))
        | .error _ => do Libc.errnoSet e dc (code := none); return .ret Libc.eof : M Libc.Res)
      refine SelfR.bind (selfR_natArgJ 32 c) fun n => ?_
      exact selfR_stdioTailJ hJW e dc _ _
    · exact RSI.throw _


theorem selfR_builtinResultJ (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val)
    (hp : ∀ a ∈ dc.paramAttrs, a = {}) : SelfR J (builtinResult e dc args v : M Val) := by
  unfold builtinResult
  rw [exitParams_nil' _ _ _ _ _ hp]
  split
  · exact SelfR.bind (SelfR.throw' _) fun _ => SelfR.pure' _
  · simp only [pure_bind]
    exact SelfR.pure' _

omit [Who] in
theorem selfR_pendingJ (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (acts : List Act) (m : Module) :
    SelfR J ((match Libc.pending f e dc acts m with
        | some why => unsupported why
        | none => pure () : M Unit)) := by
  split
  · exact SelfR.unsupported' _
  · exact SelfR.pure' _

theorem selfR_beginExitJ (e : EnvFrame) (c : BitVec 32) :
    SelfR J (beginExit e (.status c) : M StepRes) := by
  unfold beginExit
  refine SelfR.get_bind (fun _ => rfl) fun s => ?_
  dsimp only
  repeat' (first
    | exact SelfR.pure' _
    | exact RSI.throw _
    | exact SelfR.bind (SelfR.throw' _) fun _ => SelfR.pure' _
    | (refine SelfR.bind (selfR_actMarkJ _) fun _ => ?_)
    | (refine SelfR.bind (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => ?_)
    | split)

theorem selfR_envStep_builtinJ (hJ4 : ∀ mm, J mm → MemJ4 A mm)
    (hJW : ∀ mm b o bs, (∀ x ∈ bs, NotFrag x) → J mm → J (mm.writeBytes b o bs))
    (cfg : SemCfg) (m : Module)
    (e : EnvFrame) (dc : Decl) (f : Libc.Fn) (hf : f = .puts ∨ f = .putchar)
    (hp : ∀ a ∈ dc.paramAttrs, a = {}) (he : ∀ v ∈ e.args, LiveAvoid J A v) :
    SelfR J (do
      if e.started then return .inl (.env e)
      let args ← Libc.prelude f e dc
      let s ← get
      match ← withLimits e (Libc.exec cfg m f e dc args) Libc.Res.endsRun with
      | .ret v =>
        let v ← builtinResult e dc args v
        let _ ← (match Libc.pending f e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inr (.inl (.ret v))
      | .exit c =>
        let _ ← (match Libc.pending f e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return ← beginExit e (.status c)
      | .trap =>
        let _ ← (match Libc.pending f e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return ← (throw .trap : M StepRes)
      | .hang =>
        let _ ← (match Libc.pending f e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inl (.env { e with started := true })
      | .next c =>
        let _ ← (match Libc.pending f e dc s.acts m with
          | some why => unsupported why
          | none => pure () : M Unit)
        return .inl (.env { e with sys := some c }) : M StepRes) := by
  split
  · exact SelfR.pure' _
  refine SelfJ.bindS (selfJ_prelude f e dc hp he) fun args hargs => ?_
  refine SelfR.get_bind (fun _ => rfl) fun s => ?_
  refine SelfR.bind (stdio_selfJ hJ4 hJW cfg e dc f args hf hargs) fun r => ?_
  cases r with
  | ret v =>
    refine SelfR.bind (selfR_builtinResultJ e dc args v hp) fun w => ?_
    exact SelfR.bind (selfR_pendingJ _ _ _ _ _) fun _ => SelfR.pure' _
  | exit c => exact SelfR.bind (selfR_pendingJ _ _ _ _ _) fun _ => selfR_beginExitJ e c
  | trap => exact SelfR.bind (selfR_pendingJ _ _ _ _ _) fun _ => RSI.throw _
  | hang => exact SelfR.bind (selfR_pendingJ _ _ _ _ _) fun _ => SelfR.pure' _
  | next c => exact SelfR.bind (selfR_pendingJ _ _ _ _ _) fun _ => SelfR.pure' _

end EnvStdio

/-- **`EnvCallSimAStmt` from `EnvReachFacts` and `EnvMemJ4Stmt`.** Exit processing: no exit handler
at either state (`EnvReachFacts` at `x`; `StRen` keeps the handlers), so both sides return or throw
the same. A `puts`/`putchar` frame (kind `.call` excludes `malloc`/`free` and a missing
declaration): blind under `J mm := MemJ4 A mm ∧ ∀ v ∈ e.args, VLive mm v`
(`selfR_envStep_builtinJ`), `MemJ4 A` and the arguments' avoidance from `EnvMemJ4Stmt`, liveness
from `InvOwn4` at both states. -/
theorem envCallSimA_of (hR : UBFreeOracleIndepAEnvCase.EnvReachFacts) (hM : EnvMemJ4Stmt) :
    EnvCallSimAStmt := by
  intro p m file o x x' hP e st hx hk
  obtain ⟨f0, args0, hst, hreach, -⟩ := hP.2.2.1
  have hMJ := hM p m file o x x' hP e st hx hk
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at hx
  subst hx
  have hc : c' = .exec (.env e) st := hP.2.2.2.2.1.symm
  subst hc
  have hs : StRen s s' := hP.2.2.2.2.2.1
  have he : o.env = Orc.zero.env := env_zero_of_libOk hP.2.2.2.1
  letI : Who := Who.main
  show RunSim Eq (envStep {} m e : M StepRes) (envStep {} m e : M StepRes) o s s'
  cases hex : e.exit with
  | some how =>
    have hE : (envStep {} m e : M StepRes) = exitStep m e how := by
      unfold envStep; simp only [hex]
    rw [hE]
    have h1 : s.atexit.handlers = [] :=
      hR m f0 args0 o ⟨p, file, hP.1, hst, hP.2.2.2.1⟩ e st s hreach
    have h2 : s'.atexit.handlers = [] := by
      have : (St.blind s).atexit = (St.blind s').atexit := congrArg (·.atexit) hs
      exact (show s'.atexit = s.atexit from this.symm) ▸ h1
    intro l r t hr
    unfold exitStep at hr ⊢
    rw [run_bind_ret (IR.run_get o s)] at hr
    rw [run_bind_ret (IR.run_get Orc.zero s')]
    simp only [h1] at hr
    simp only [h2]
    cases how with
    | main =>
      exact (RSI.throw (I := fun _ => True) (Rv := Eq) _).toRS o Orc.zero s s' l r t he trivial
        trivial hs hr
    | ret v =>
      exact (RSI.pure (I := fun _ => True) (Rv := Eq) rfl :
        RSI _ Eq (pure (.inr (.inl (.ret v))) : M StepRes) _).toRS o Orc.zero s s' l r t he trivial
        trivial hs hr
    | status c =>
      exact (RSI.throw (I := fun _ => True) (Rv := Eq) _).toRS o Orc.zero s s' l r t he trivial
        trivial hs hr
  | none =>
    obtain ⟨hp4, h2, hcorr, h4, h5⟩ := hP.1
    have hdb : Equiv.Corr.DeclsBuiltin m :=
      Equiv.Corr.declsBuiltin_of_corr hcorr.1 (Equiv.Corr.lower_F4 p hp4)
    cases hd : m.decls[e.decl]? with
    | none =>
      exfalso
      simp [UBFreeOracleIndepAStepKind.stepKind, hex, hd] at hk
    | some dc =>
      have hD : m.decl? e.decl = (pure dc : M Decl) := by unfold Module.decl?; rw [hd]
      obtain ⟨f, hb, hf⟩ := hdb _ _ hd
      have hmem : dc ∈ m.decls.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? hd)
      have hnm : ¬ (dc.name = "malloc" ∨ dc.name = "free") := by
        intro h
        simp [UBFreeOracleIndepAStepKind.stepKind, hex, hd, h] at hk
      have hf' : f = .puts ∨ f = .putchar := by
        rcases hf with rfl | rfl | hf
        · exact absurd (Or.inl (name_malloc hb)) hnm
        · exact absurd (Or.inr (name_free hb)) hnm
        · exact hf
      have hr : m.replaces? f = none := by rcases hf' with rfl | rfl <;> rfl
      have hE : (envStep {} m e : M StepRes) = (do
          if e.started then return .inl (.env e)
          let args ← Libc.prelude f e dc
          let s ← get
          match ← withLimits e (Libc.exec {} m f e dc args) Libc.Res.endsRun with
          | .ret v =>
            let v ← builtinResult e dc args v
            let _ ← (match Libc.pending f e dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit)
            return .inr (.inl (.ret v))
          | .exit c =>
            let _ ← (match Libc.pending f e dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit)
            return ← beginExit e (.status c)
          | .trap =>
            let _ ← (match Libc.pending f e dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit)
            return ← (throw .trap : M StepRes)
          | .hang =>
            let _ ← (match Libc.pending f e dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit)
            return .inl (.env { e with started := true })
          | .next c =>
            let _ ← (match Libc.pending f e dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit)
            return .inl (.env { e with sys := some c }) : M StepRes) := by
        have hx' := hex
        unfold envStep
        simp only [hex, hD, hb, hr, pure_bind]
        rcases e with ⟨d1, a1, t1, at1, ex1, st1, el1, sy1⟩
        cases hx'
        rfl
      rw [hE]
      obtain ⟨A, hJ, hJ', hav⟩ := hMJ
      let J : Mem → Prop := fun mm => MemJ4 A mm ∧ ∀ v ∈ e.args, VLive mm v
      have hp := (declAttrsNilL_of_setting hP.1 dc hmem).1
      have hI := hP.2.2.2.2.2.2.1
      have hI' := hP.2.2.2.2.2.2.2
      have hl : ∀ v ∈ e.args, VLive s.mem v := fun v hv => (hI.2.2.1.1 v hv).1
      have hl' : ∀ v ∈ e.args, VLive s'.mem v := fun v hv => (hI'.2.2.1.1 v hv).1
      exact RunSim.of_selfR (J := J)
        (selfR_envStep_builtinJ (A := A) (fun _ h => h.1)
          (fun mm b o bs hbs h => ⟨h.1.writeBytes b o hbs, fun v hv =>
            UBFreeOracleIndepAFrame.vLive_transfer (P := fun _ => True)
              (fun b' hl _ => by simpa [UBFreeOracleIndepAFrame.BlkLive] using hl)
              (h.2 v hv) fun _ _ => trivial⟩) {} m e dc f hf' hp
          fun v hv => ⟨hav v hv, fun _ h => h.2 v hv⟩)
        he ⟨hJ, hl⟩ ⟨hJ', hl'⟩ hs

/-- **`StepSimAOn .call`** from `.A.route`'s `ResumeF4Stmt`, `EnvReachFacts` and `EnvMemJ4Stmt`. -/
theorem stepSimA_call_of_mem (hS : UBFreeOracleIndepAReachResume.ResumeF4Stmt)
    (hR : UBFreeOracleIndepAEnvCase.EnvReachFacts) (hM : EnvMemJ4Stmt) : StepSimAOn .call :=
  stepSimA_call_of_env hS (envCallSimA_of hR hM)

/-- **`StepSimAOn .call`** with `EnvMemJ4Stmt` as its only premise: `ResumeF4Stmt` is
`UBFreeOracleIndepAStack.resumeF4_of_reach` and `EnvReachFacts` is
`UBFreeOracleIndepAEnvFacts.envReachFacts_of_reach`, both proved on `.A.route`. -/
theorem stepSimA_call_of_memJ4 (hM : EnvMemJ4Stmt) : StepSimAOn .call :=
  stepSimA_call_of_mem UBFreeOracleIndepAStack.resumeF4_of_reach
    UBFreeOracleIndepAEnvFacts.envReachFacts_of_reach hM

/-! ### Rule 6 for `FrameF4` (the conjunct of `ResumeF4Stmt` used here) -/

/-- A suspended frame of an F4 call (`fnStep`'s default call fields). -/
def frF4 : FnFrame := { fn := 0, blk := 0, pc := 0, env := #[] }

/-- **Rule 6, instance**: `frF4` has the F4 shape, so `selfT_fnResume` applies to it. -/
theorem frameF4_frF4 : FrameF4 frF4 :=
  FrameF4.of_default _ (fun _ _ h => by cases h) rfl rfl rfl rfl

/-- **Rule 6, mutation**: the same frame with a pending `byval` charge (`copyCharge = 8`) is not
F4-shaped, so `ResumeF4Stmt` excludes it at a reached return and `fnResume`'s `releaseCopies` is not skipped there. -/
theorem not_frameF4_charge : ¬ FrameF4 { frF4 with copyCharge := 8 } := by
  intro h; exact absurd h.2.2.2.2.2.1 (by decide)

/-! ### Rule 6 for `EnvMemJ4Stmt`'s argument part -/

/-- **Rule 6, instance**: a `puts` argument into a block outside `A` satisfies the argument part. -/
theorem vAvoid_putsArg {A : List BlockId} {q : Ptr} (h : q.blk ∉ A) : VAvoid A (.ptr (.val q)) :=
  .ptr _ (PAvoid.val h)

/-- **Rule 6, mutation**: an argument pointing into an argv block does not, so `EnvMemJ4Stmt`
excludes a `puts` of an argv string (whose bytes may be fragments in `A`). -/
theorem not_vAvoid_argv {A : List BlockId} {q : Ptr} (h : q.blk ∈ A) : ¬ VAvoid A (.ptr (.val q)) := by
  intro hv; cases hv with | ptr _ hp => exact hp.1 q rfl h

/-- **Rule 6, mutation**: nor does a `noprov` argument. -/
theorem not_vAvoid_noprov (A : List BlockId) : ¬ VAvoid A (.ptr (.noprov 0 none false none)) := by
  intro hv; cases hv with | ptr _ hp => exact hp.2 0 none false none rfl

end Equiv.Whole.UBFreeOracleIndepAStepCall
