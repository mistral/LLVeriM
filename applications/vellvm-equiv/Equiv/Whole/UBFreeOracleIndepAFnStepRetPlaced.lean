import Equiv.Whole.UBFreeOracleIndepAFnStepRet
import Equiv.Whole.UBFreeOracleIndepAAux
import LLVM2Lean.IR.Sound.Run

/-!
# Oracle independence (A): `PlacedReachStmt`

`UBFreeOracleIndepAFnStepRet`'s `retOwnCase_of` takes `PlacedReachStmt`: every function frame running at a
`ReachL`-reached state is placed in its function (vendored `FnFrame.Placed`). This file proves it by
transporting the vendored frame invariant of checker soundness (`Sound/Frame.lean`'s `FrameOk`,
`Susp`, `Pre`, `Post`; `Sound/Run.lean`'s `RootFrame`) along `ReachL`, one machine step at a time.

* `Chain m c₀ st g c`: the suspended stack `st` above which the activation of call `c` at ghost
  depth `g` runs, for the entry call `c₀`. The bottom is `rootStack` waiting for `c₀`'s result
  (`start`), or the start frame in exit processing (`RootFrame`) waiting for an exit handler
  (`root`); each suspended frame is `Susp` with the next call, at ghost `calleeG` (`cons`).
* `MachOk m c₀ x s`: a `.call c st` is `Pre` at `c`'s ghost, an `.exec fr st` is `FrameOk`, a
  `.ret r st` is `Post` for the call `r` answers; when `st` is empty the running frame is the start
  frame itself (`RootFrame`, ghost 0).
* `machOk_start`: `mainSetupG` gives `.call c₀ rootStack` with `Pre m 0 c₀` (`ST.initModule`,
  the argument set-up keeps `Inv m 0`, and `mainArgsL`'s arguments have `main`'s parameter types).
* `machOk_step`: one `machineT` step keeps `MachOk`, from the five primitive frame steps
  `FrameStepsW` (`init`, `fnStep`, `envStep`, `fnResume`, `envResume`; the vendored `FrameSteps`
  triples read at ok results only, `FrameSteps.weaken`) and `ST.rootStep` / `ST.rootResume` /
  `ST.startResume`.
* `placedReach_of (hS) : PlacedReachStmt`, where `hS : FrameStepsSettingStmt` is `FrameStepsW {} m`
  (as the main thread) at `InSetting` modules.
* Rule 6: `machOk_mainargs` (the reached entry frame of `mainargs.ll`'s `@main`, unconditional) and
  `not_machOk_badPc` (a frame past its block's end is in no `MachOk` configuration).

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAFnStepRetPlaced
open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Sound Equiv.Whole Equiv.Whole.UBFreeOracleIndepAReach
open Equiv.Whole.UBFreeOracleIndepAFnStepRet LLVM2Lean.IR.CallKept

set_option autoImplicit false

/-! ## The environment input -/

/-- **The five primitive frame steps, ok results only**: the fields of the vendored `FrameSteps`
(Sound/Main.lean:22) as `KT`s (vendored `CallKept.KT`, CallKept/Main.lean:43, error post
`anyErr`): from a state of the precondition, a primitive that returns leaves its postcondition. The
`illFormed`-freedom of `FrameSteps`' `ST`s is dropped. `MachOk`'s transport (`machOk_step`) reads
only a primitive's ok result (`run_map_ok`), and a run that ends in an outcome has no `ReachL`
successor, so it needs no more.

Why it is weaker than `FrameSteps`: a failing built-in stores `errno` (`Libc.errnoSet`,
IR/Sem/Libc/Base.lean:394-402, through
`errnoStore`, :366-377), whose `initGlobal` (IR/Memory/Mem.lean:1899-1905) is `illFormed` when
`addrs.errno` names a missing block. `Inv` (St.Ok and the frame count) says nothing of
`addrs.errno`, so `FrameSteps.envStep` is false at a module that declares `malloc`, `puts` or
`putchar`; on an ok result the store succeeded and kept the frames and sizes. -/
structure FrameStepsW [Who] (cfg : SemCfg) (m : Module) : Prop where
  init : ∀ g c, KT (Pre m g c) (IR.init cfg m c) (FrameOk m g c)
  fnStep : ∀ g c fr, KT (FrameOk m g c (.fn fr)) (IR.fnStep cfg m fr) (StepOk m g c)
  envStep : ∀ g c e, KT (FrameOk m g c (.env e)) (IR.envStep cfg m e) (StepOk m g c)
  fnResume : ∀ g c fr c' r, Susp m c (.fn fr) c' →
    KT (Post m (g + 1) c' r) (IR.fnResume m fr r) (ResumeOk m g c)
  envResume : ∀ g c e c' r, Susp m c (.env e) c' →
    KT (Post m g c' r) (EnvFrame.resume e r) (ResumeOk m g c)

/-- The vendored triples give the weak ones (`ST.toKT`). -/
theorem FrameSteps.weaken [Who] {cfg : SemCfg} {m : Module} (S : FrameSteps cfg m) :
    FrameStepsW cfg m where
  init g c := ST.toKT (S.init g c)
  fnStep g c fr := ST.toKT (S.fnStep g c fr)
  envStep g c e := ST.toKT (S.envStep g c e)
  fnResume g c fr c' r h := ST.toKT (S.fnResume g c fr c' r h)
  envResume g c e c' r h := ST.toKT (S.envResume g c e c' r h)

/-- The five primitive frame steps (`FrameStepsW`, ok results only), as the main thread, at every
`InSetting` module. The proof covers `init`, `fnStep`, `fnResume`, `envResume` from the vendored
triples, `envStep` from the built-in half of `envStepOk` (an `InSetting` module's declarations are
all built-ins, so `envStep` never reaches `EnvFrame.step`); `frameSteps` from
`LibcExecOk`/`EnvActOk` would ask for the unknown-external step at built-in declarations too. -/
def FrameStepsSettingStmt : Prop :=
  ∀ m f args o, InSetting m f args o → haveI : Who := Who.main; FrameStepsW {} m

/-! ## The machine-stack invariant -/

/-- **The suspended stack** of an activation: `Chain m c₀ st g c` holds when the activation of
call `c` at ghost depth `g` runs above the suspended frames `st`, in a run whose entry call is
`c₀`. -/
inductive Chain (m : Module) (c₀ : CallTarget) : List CallFrame → Nat → CallTarget → Prop
  /-- The entry call, above the start frame that waits for its result. -/
  | start : Chain m c₀ rootStack 0 c₀
  /-- An exit handler called by the start frame in exit processing. -/
  | root {fr : CallFrame} {c : CallTarget} : RootFrame m c₀ fr → Chain m c₀ [fr] 0 c
  /-- A callee of a suspended frame of call `c` at depth `g`. -/
  | cons {fr : CallFrame} {st : List CallFrame} {g : Nat} {c c' : CallTarget} :
      Chain m c₀ st g c → Susp m c fr c' → Chain m c₀ (fr :: st) (calleeG g fr) c'

/-- **The machine-state invariant** at state `s`, for the entry call `c₀`. -/
def MachOk (m : Module) (c₀ : CallTarget) : MState CallTarget CallFrame Ret → St → Prop
  | .call c st, s => ∃ g, Chain m c₀ st g c ∧ Pre m g c s
  | .exec fr [], s => RootFrame m c₀ fr ∧ Inv m 0 s
  | .exec fr st, s => ∃ g c, Chain m c₀ st g c ∧ FrameOk m g c fr s
  | .ret r [], s => Post m 0 c₀ r s
  | .ret r st, s => ∃ g c, Chain m c₀ st g c ∧ Post m g c r s

/-! ## The start -/

/-- What `startL` gives: `main`'s function and `mainArgsL`'s set-up of its arguments. -/
theorem startL_fn {m : Module} {file : String} {f : FnId} {args : M (List Val)}
    (hs : Equiv.Whole.startL m file = some (f, args)) :
    ∃ fn, m.funcs[f]? = some fn ∧ Equiv.Whole.mainArgsL file fn = .ok args := by
  unfold Equiv.Whole.startL at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨f₀, hf₀, fn, hfn, h⟩ := hs
  revert h
  split
  · rename_i a ha
    intro h
    cases h
    exact ⟨fn, hfn, ha⟩
  · intro h; cases h

/-- A successful `mapM` whose every step returns a value of its type gives values of the types. -/
theorem haveTys_of_mapM {g : Ty → Except String Val}
    (hg : ∀ t v, g t = .ok v → v.hasTy t = true) :
    ∀ (ts : List Ty) (vs : List Val), ts.mapM g = .ok vs → Val.haveTys vs ts = true
  | [], vs, h => by
    simp only [List.mapM_nil] at h; cases h; rfl
  | t :: ts, vs, h => by
    simp only [List.mapM_cons] at h
    cases ht : g t with
    | error e => rw [ht] at h; cases h
    | ok v =>
      rw [ht] at h
      cases hs : ts.mapM g with
      | error e => simp [hs, bind, Except.bind] at h
      | ok vs' =>
        simp [hs, bind, Except.bind, pure, Except.pure] at h
        subst h
        simp [Val.haveTys, hg t v ht, haveTys_of_mapM hg ts vs' hs]

section
variable [Who]

/-- `argv`'s set-up keeps `Inv m 0` (it allocates globals and writes bytes) and returns a
pointer. -/
theorem kt_argvSetupL_inv (m : Module) (file : String) :
    KT (Inv m 0) (Equiv.Sim.L.argvSetupL file : M Val)
      (fun v s => Inv m 0 s ∧ v.hasTy .ptr = true) := by
  unfold Equiv.Sim.L.argvSetupL
  refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c => ?_
  refine (KT.liftMem (Q := fun _ s => Inv m 0 s) fun s hs str mm e => ?_).bind fun str => ?_
  · obtain ⟨s₀, h1, rfl⟩ := hs
    simp only [Mem.allocGlobal] at e
    exact (h1.bump _).setMem (by rw [Sound.Mem.alloc_frames e]; exact (h1.bump _).frames)
  refine (KT.memWrite (Q := fun _ s => Inv m 0 s) fun s hs mm e => ?_).bind fun _ => ?_
  · cases e; exact hs.setMem (by simpa using hs.frames)
  refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c2 => ?_
  refine (KT.liftMem (Q := fun _ s => Inv m 0 s) fun s hs arr mm e => ?_).bind fun arr => ?_
  · obtain ⟨s₀, h1, rfl⟩ := hs
    simp only [Mem.allocGlobal] at e
    exact (h1.bump _).setMem (by rw [Sound.Mem.alloc_frames e]; exact (h1.bump _).frames)
  refine (KT.memWrite (Q := fun _ s => Inv m 0 s) fun s hs mm e => ?_).bind fun _ =>
    KT.pure _ fun _ h => ⟨h, rfl⟩
  cases e; exact hs.setMem (by simpa using hs.frames)

/-- `mainArgsL`'s set-up keeps `Inv m 0` and returns values of `main`'s parameter types. -/
theorem kt_mainArgsL_tys (m : Module) {file : String} {fn : Func} {args : M (List Val)}
    (h : Equiv.Whole.mainArgsL file fn = .ok args) :
    KT (Inv m 0) args (fun vs s => Inv m 0 s ∧ Val.haveTys vs fn.ty.params = true) := by
  unfold Equiv.Whole.mainArgsL at h
  split at h
  · rename_i hty
    cases h
    have hfn : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ := beq_iff_eq.1 hty
    refine (kt_argvSetupL_inv m file).bind fun v => KT.pure _ fun s ⟨hs, hv⟩ => ⟨hs, ?_⟩
    rw [hfn]; simp [Val.haveTys, hv]
  · revert h
    generalize hr : (List.mapM (m := Except String) _ fn.ty.params : Except String (List Val)) = r
    cases r with
    | error _ => intro h; cases h
    | ok vs =>
      intro h; cases h
      refine KT.pure _ fun s hs => ⟨hs, haveTys_of_mapM (fun t v h => ?_) _ _ hr⟩
      split at h
      · cases h; simp [Val.hasTy]
      · cases h; simp [Val.hasTy]
      · cases h; rfl
      · cases h

end


/-- **The set-up establishes `MachOk`**: `mainSetupG` returns the entry call above `rootStack`,
with `Pre m 0`. -/
theorem machOk_start {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : InSetting m f args o) {l : List Event} {c : CallTarget} {s : St}
    (h : (mainSetupG m f args).run o St.init = .ret l (.ok c, s)) :
    MachOk m c (.call c rootStack) s := by
  have hm := wf_of_setting hC
  obtain ⟨p, file, -, hst, -⟩ := hC
  obtain ⟨fn, hfn, ha⟩ := startL_fn hst
  have hk : KT InitBase (mainSetupG m f args) (fun c s => Pre m 0 c s) := by
    unfold Equiv.Whole.mainSetupG
    refine (ST.toKT (ST.initModule (w := Who.main) hm)).bind fun _ => ?_
    refine KT.bind (R := fun vs s => Inv m 0 s ∧ Val.haveTys vs fn.ty.params = true)
      (@kt_mainArgsL_tys Who.main m _ _ _ ha) fun vs => KT.pure _ fun s ⟨hs, hv⟩ => ?_
    have hl := Typing.haveTys_length hv
    exact ⟨hs, fn, hfn, by rw [← hl, List.take_length]; exact hv, Or.inr hl⟩
  have := hk.run (o := o) (s := St.init) InitBase.empty
  rw [h] at this
  exact ⟨0, .start, this⟩

/-! ## One step -/

/-- **One machine step keeps `MachOk`**, from the five primitive triples `S` (`FrameStepsW`) and
the start frame's. -/
theorem machOk_step {m : Module} {o : Orc} (S : haveI : Who := Who.main; FrameStepsW {} m)
    {c₀ : CallTarget} {x x' : MCfg} {l : List Event} (hx : MachOk m c₀ x.1 x.2)
    (h : machineT {} m o x = .ret l (.inl x')) : MachOk m c₀ x'.1 x'.2 := by
  letI : Who := Who.main
  have hr := machineT_inl h
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at hr hx ⊢
  match c, hx, hr with
  | .call cc st, hx, hr =>
    obtain ⟨g, hch, hpre⟩ := hx
    obtain ⟨y, h1, he⟩ := run_map_ok hr
    cases he
    have := (S.init g cc).run (o := o) hpre
    rw [show (sem {} m).init cc = IR.init {} m cc from rfl] at h1
    rw [h1] at this
    cases hch with
    | start => exact ⟨_, _, .start, this⟩
    | root hR => exact ⟨_, _, .root hR, this⟩
    | cons hch hs => exact ⟨_, _, .cons hch hs, this⟩
  | .exec fr [], hx, hr =>
    obtain ⟨y, h1, he⟩ := run_map_ok hr
    have := (ST.rootStep (w := Who.main) (m := m) {} 0 c₀ fr).run (o := o) hx
    rw [h1] at this
    rcases y with fr' | r | ⟨cc, susp⟩ <;> cases he
    · exact this
    · exact this
    · exact ⟨0, .root this.1, this.2⟩
  | .exec fr (a :: st), hx, hr =>
    obtain ⟨g, cc, hch, hfr⟩ := hx
    obtain ⟨y, h1, he⟩ := run_map_ok hr
    have hy : StepOk m g cc y s' := by
      cases fr with
      | fn fr =>
        have := (S.fnStep g cc fr).run (o := o) hfr
        rw [show (sem {} m).fstep (.fn fr) = IR.fnStep {} m fr from rfl] at h1
        rw [h1] at this
        exact this
      | env e =>
        have := (S.envStep g cc e).run (o := o) hfr
        rw [sem_fstep_env] at h1
        rw [h1] at this
        exact this
    rcases y with fr' | r | ⟨cc', susp⟩ <;> cases he
    · exact ⟨g, cc, hch, hy⟩
    · exact ⟨g, cc, hch, hy⟩
    · exact ⟨_, .cons hch hy.1, hy.2⟩
  | .ret r [], _, hr =>
    simp [mstep, SemM.run_pure] at hr
  | .ret r (susp :: st), hx, hr =>
    obtain ⟨y, h1, he⟩ := run_map_ok hr
    obtain ⟨g, cc, hch, hpost⟩ := hx
    cases hch with
    | start =>
      have := (ST.startResume (w := Who.main) (m := m) {} 0 c₀ r).run (o := o) hpost
      rw [h1] at this
      rcases y with fr' | r' <;> cases he
      · exact this
      · exact this
    | root hR =>
      have := (ST.rootResume (w := Who.main) (m := m) {} 0 c₀ susp cc r hR).run (o := o) hpost
      rw [h1] at this
      rcases y with fr' | r' <;> cases he
      · exact this
      · exact this
    | @cons _ st' g' c1 _ hch hs =>
      have hy : ResumeOk m g' c1 y s' := by
        cases susp with
        | fn fr =>
          have := (S.fnResume g' c1 fr cc r hs).run (o := o) hpost
          rw [show (sem {} m).resume (.fn fr) r = IR.fnResume m fr r from rfl] at h1
          rw [h1] at this
          exact this
        | env e =>
          have := (S.envResume g' c1 e cc r hs).run (o := o) hpost
          rw [sem_resume_env] at h1
          rw [h1] at this
          exact this
      rcases y with fr' | r' <;> cases he
      · cases hch with
        | start => exact ⟨_, _, .start, hy⟩
        | root hR => exact ⟨_, _, .root hR, hy⟩
        | cons hch hs => exact ⟨_, _, .cons hch hs, hy⟩
      · cases hch with
        | start => exact ⟨_, _, .start, hy⟩
        | root hR => exact ⟨_, _, .root hR, hy⟩
        | cons hch hs => exact ⟨_, _, .cons hch hs, hy⟩

/-- **`MachOk` along `ReachL`**, for some entry call. -/
theorem machOk_of_reach {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : InSetting m f args o) (S : haveI : Who := Who.main; FrameStepsW {} m)
    {x : MCfg} (hx : ReachL m f args o x) : ∃ c₀, MachOk m c₀ x.1 x.2 := by
  induction hx with
  | start h => exact ⟨_, machOk_start hC h⟩
  | step _ hmt ih =>
    obtain ⟨c₀, h⟩ := ih
    exact ⟨c₀, machOk_step S h hmt⟩

/-- A running function frame is placed: `FrameOk`'s second conjunct (`RootFrame` excludes a
function frame at the bottom). -/
theorem placed_of_machOk {m : Module} {c₀ : CallTarget} {fr : FnFrame} {st : List CallFrame}
    {s : St} (h : MachOk m c₀ (.exec (.fn fr) st) s) :
    ∃ fn, m.funcs[fr.fn]? = some fn ∧ fr.Placed fn := by
  cases st with
  | nil => exact h.1.elim
  | cons _ _ =>
    obtain ⟨g, c, -, -, hp, -⟩ := h
    exact hp

/-- **`PlacedReachStmt`**, from the two environment leaves. -/
theorem placedReach_of (hS : FrameStepsSettingStmt) : PlacedReachStmt :=
  fun _ _ _ _ hC _ _ _ hx =>
    let ⟨_, h⟩ := machOk_of_reach hC (hS _ _ _ _ hC) hx
    placed_of_machOk h

/-! ## Rule 6

Instance: corpus `stage0/fidelity/mainargs.ll` (`define i32 @main(i32 %argc, ptr %argv)`, file
`"todo"`, no declarations, so `frameSteps` gives `FrameSteps` from `LibcExecOk.of_decls_empty` /
`EnvActOk.of_decls_empty`). Kernel-run at the zero oracle, its set-up and one machine step reach
`@main`'s entry frame; `machOk_of_reach` gives `MachOk` there, and so its placement.

Mutation: the same frame moved past its block's end (`pc := 1`; block 0 has no instruction) is not
placed, so no `MachOk` configuration holds it. -/

section Examples
open Equiv.Whole.RelF1ArgcExamples (mainargsM argcFn argcFn_get)
open Equiv.Whole.ExamplesRunF1 (mainargsP)

/-- `startL`'s set-up of `mainargs.ll`'s arguments (file `"todo"`). -/
def mainargsArgs : M (List Val) :=
  do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL "todo"]

/-- The set-up, then one machine step, reach `@main`'s frame at block 0, `pc` 0. -/
def mainargsEntry : Bool :=
  match (mainSetupG mainargsM 0 mainargsArgs).run Orc.zero St.init with
  | .ret _ (.ok c, s) =>
    match machineT {} mainargsM Orc.zero (.call c rootStack, s) with
    | .ret _ (.inl (.exec (.fn fr) _, _)) => fr.fn == 0 && fr.blk == 0 && fr.pc == 0
    | _ => false
  | _ => false

theorem mainargsEntry_true : mainargsEntry = true := by decide +kernel

theorem inSetting_mainargs : InSetting mainargsM 0 mainargsArgs Orc.zero :=
  ⟨mainargsP, "todo", UBFreeOracleIndepAStart.setting_mainargs,
    UBFreeOracleIndepAStart.start_mainargs, libOk_zero _ _⟩

theorem decls_mainargs : mainargsM.decls.size = 0 := by decide +kernel

/-- `@main`'s entry frame is reached. -/
theorem reach_mainargs : ∃ fr st s,
    ReachL mainargsM 0 mainargsArgs Orc.zero (.exec (.fn fr) st, s) ∧
    fr.fn = 0 ∧ fr.blk = 0 ∧ fr.pc = 0 := by
  have h := mainargsEntry_true
  unfold mainargsEntry at h
  split at h
  · rename_i l c s hrun
    split at h
    · rename_i l' fr st s' hm
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨fr, st, s', .step (.start hrun) hm, h.1.1, h.1.2, h.2⟩
    · cases h
  · cases h

/-- **Instance**: at the reached entry frame of `@main`, `MachOk` holds (no hypothesis left:
`mainargs.ll` has no declaration), and the frame is placed in `@main`. -/
theorem machOk_mainargs : ∃ fr st s c₀,
    ReachL mainargsM 0 mainargsArgs Orc.zero (.exec (.fn fr) st, s) ∧
      fr.fn = 0 ∧ fr.blk = 0 ∧ fr.pc = 0 ∧ MachOk mainargsM c₀ (.exec (.fn fr) st) s ∧
      fr.Placed argcFn := by
  obtain ⟨fr, st, s, hr, h0, h1, h2⟩ := reach_mainargs
  obtain ⟨c₀, hm⟩ := machOk_of_reach inSetting_mainargs
    (@FrameSteps.weaken Who.main _ _ (frameSteps (wf_of_setting inSetting_mainargs)
      (LibcExecOk.of_decls_empty decls_mainargs) (EnvActOk.of_decls_empty decls_mainargs))) hr
  obtain ⟨fn, hfn, hp⟩ := placed_of_machOk hm
  rw [h0, argcFn_get] at hfn
  cases hfn
  exact ⟨fr, st, s, c₀, hr, h0, h1, h2, hm, hp⟩

/-- **Mutation**: a frame of `@main` at block 0 with `pc := 1`, past the block's end (it has no
instruction), is not placed, so it is in no `MachOk` configuration (at any stack, state, entry). -/
theorem not_machOk_badPc (c₀ : CallTarget) (fr : FnFrame) (st : List CallFrame) (s : St)
    (h0 : fr.fn = 0) (h1 : fr.blk = 0) :
    ¬ MachOk mainargsM c₀ (.exec (.fn { fr with pc := 1 }) st) s := by
  intro hm
  obtain ⟨fn, hfn, b, hb, hpc, -⟩ := placed_of_machOk hm
  simp only [h0, argcFn_get, Option.some.injEq] at hfn
  subst hfn
  obtain ⟨b', hb', hi, -⟩ := argcFn_block0
  simp only [h1] at hb
  rw [hb'] at hb; cases hb
  simp [hi] at hpc

end Examples

end Equiv.Whole.UBFreeOracleIndepAFnStepRetPlaced
