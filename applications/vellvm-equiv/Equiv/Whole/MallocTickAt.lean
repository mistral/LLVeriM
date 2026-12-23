import Equiv.Whole.LibOkExact
import Equiv.Ops.HeapCallSiteExamples
import LLVM2Lean.IR.Concurrency.Bind.StepShape

/-!
# `malloc`'s first step always reads its answer

`LibChoiceOk`'s `malloc` arm is guarded: `tick s .int < tick s' .int → o.int (tick s .int) ≠ 1`.
`WalkLibF4At.MallocOkAt` is not: it asks `o.int (tick s .int) ≠ 1` at the cursor's state `s`. This file
shows the guard always holds at the step that runs the built-in, so `LibStepOk` (hence `LibOk'`)
gives `MallocOkAt`'s answer at that step's state.

At an environment frame `e` of `@malloc` (not started, not exiting, plain attributes, one `i64`
argument, plain activations), `envStep`'s run passes `Libc.prelude` (`HeapSite.malloc_prelude`),
then `Libc.execAlloc`'s `malloc` arm: `natArg` cannot fail on an `i64` literal, and `heapAlloc` reads
`allocSucceeds`'s `chooseInt` and then the placement's (`Libc/Stdlib.lean:25`, `Libc/Base.lean:136`).
Both reads come before anything that can fail (`Mem.malloc`'s error, `errnoSet`'s UB), so every run
ends with the `int` counter moved by 2.

* `malloc_env_tick_lt`: the run of `envStep` ends (no `div`), with no events, at a state whose `int`
  counter is past `tick s .int`.
* `machineT_env_run`: a machine step of an environment frame is `envStep`'s run (any result).
* `machineT_malloc_tick_lt`, `machineT_malloc_ret`: the machine step at the frame ends, and every
  ending has the counter past `tick s .int`.
* `libChoiceOk_malloc_iff`: at such a step `LibChoiceOk` is exactly `o.int (tick s .int) ≠ 1`.
* `libStepOk_malloc`: `LibStepOk m o` at the frame gives `o.int (tick s .int) ≠ 1`.

**Composition:** "`LibOk'` at a reached cursor gives `o.int (tick s .int) ≠ 1`" is
`MallocOkPin.mallocOk_pin` (from `LibCallOkAt`, which `LibOkExactReachCurL.libCallOkAt_of_libOk'`
gives at any reached `CurL`). Its reached instance and mutation are
`RelF4WalkLibPinReached.small_walk` / `small_mut` (`mallocsmall.ll`'s entry cursor), and
`RelF4WalkLibPinExamples.libCallOkAt_zero` / `not_libCallOkAt_oM` (the machine's own cursor).

**Status:** proved, no `sorry`. Rule 6: `malloc_frame_inst` (`heapProg`'s `@malloc`, from
`HeapCallSiteExamples`, at `s0` and `Orc.zero`: all premises hold, the step reads answer 0),
`malloc_step_zero` (instance) and `malloc_step_fail` (mutation).
-/

namespace Equiv.Whole.MallocTickAt

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Ops Equiv.Ops.HeapSite

section
variable [Who]

/-! ## `errnoSet`'s store keeps the choice counters

In llvm2lean 0.4.1, `malloc` ends with `errnoSet e dc (isNullVal r && n != 0)` (llvm2lean
`IR/Sem/Libc/Stdlib.lean:47`), whose store `errnoStore (some enomem)` (`Libc/Base.lean:366-377`)
reads no answer: a `get`, `checkForeign` (nothing at `Mem`), the `noalias` judgement and the
`initGlobal` write. `QTick x`: every run of `x` ends with no events at a state with the same counters. -/

/-- Every run of `x` ends, with no events, keeping the choice counters. -/
def QTick {α : Type} (x : M α) : Prop :=
  ∀ o (s : St), ∃ r s', x.run o s = .ret [] (r, s') ∧ s'.ticks = s.ticks

omit [Who] in
theorem QTick.pure {α : Type} (a : α) : QTick (Pure.pure a : M α) := fun _ _ => ⟨_, _, rfl, rfl⟩
omit [Who] in
theorem QTick.throw {α : Type} (e : Outcome) : QTick (throw e : M α) := fun _ _ => ⟨_, _, rfl, rfl⟩
omit [Who] in
theorem QTick.modify (g : St → St) (hg : ∀ s, (g s).ticks = s.ticks) : QTick (modify g : M Unit) :=
  fun _ s => ⟨_, _, rfl, hg s⟩
omit [Who] in
theorem QTick.bind {α β : Type} {x : M α} {f : α → M β} (hx : QTick x) (hf : ∀ a, QTick (f a)) :
    QTick (x >>= f) := by
  intro o s
  obtain ⟨r, s1, h1, t1⟩ := hx o s
  cases r with
  | error e => exact ⟨.error e, s1, SemM.run_bind_error h1, t1⟩
  | ok a =>
    obtain ⟨r', s2, h2, t2⟩ := hf a o s1
    exact ⟨r', s2, by rw [SemM.run_bind_ok h1, h2]; rfl, t2.trans t1⟩
omit [Who] in
theorem QTick.get_bind {α : Type} {f : St → M α} (hf : ∀ s, QTick (f s)) : QTick (get >>= f) := by
  intro o s
  obtain ⟨r, s', h, t⟩ := hf s o s
  exact ⟨r, s', by rw [SemM.run_bind_ok (run_get o s), T.prepend_nil]; exact h, t⟩
omit [Who] in
theorem qTick_memWrite (f : Mem → Except Outcome Mem) : QTick (memWrite f : M Unit) := by
  intro o s
  rw [run_memWrite]
  cases f s.mem <;> exact ⟨_, _, rfl, rfl⟩

/-- `errnoStore` of a fixed code reads no answer and emits nothing (`Libc/Base.lean:366-377`). -/
theorem qTick_errnoStore (c : Nat) : QTick (Libc.errnoStore (some c) : M Unit) := by
  unfold Libc.errnoStore
  refine QTick.get_bind fun s => ?_
  split
  · simp only [pure_bind, checkForeign_mem, access_mem, memAccess]
    split
    · split
      · exact QTick.bind (QTick.throw _) fun _ => qTick_memWrite _
      · exact QTick.bind (QTick.modify _ fun _ => rfl) fun _ => qTick_memWrite _
    · exact qTick_memWrite _
  · exact QTick.pure _

theorem qTick_ite_errnoStore (p : Prop) [Decidable p] (c : Nat) :
    QTick (if p then Libc.errnoStore (some c) else pure () : M Unit) := by
  split
  · exact qTick_errnoStore c
  · exact QTick.pure _

/-- **`malloc`'s environment step reads its answer**: it ends, with no events, at a state whose
`int` counter is past `s`'s (by 2: `allocSucceeds`, then the placement). -/
theorem malloc_env_tick_lt (m : Module) (e : EnvFrame) (dc : Decl) (nb : BitVec 64) (o : Orc)
    (s : St)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .malloc)
    (hrep : m.replaces? .malloc = none) (hst : e.started = false) (hex : e.exit = none)
    (ha : EnvPlain e.attrs) (hargs : e.args = [.int 64 (.val nb)])
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) :
    ∃ r s', (envStep {} m e : M StepRes).run o s = .ret [] (r, s') ∧
      HasTicks.tick s .int < HasTicks.tick s' .int := by
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind,
    malloc_prelude e dc nb o s ha hargs hpa hK, withLimits, exitLimits, Libc.Res.endsRun, Libc.exec,
    run_memRead_size]
  rw [show s.setActs _ = pushed e.attrs s from rfl]
  unfold Libc.execAlloc Libc.natArg Libc.heapAlloc Libc.allocOk Libc.allocSucceeds Libc.heapFits
  simp only [Val.asInt_int, bind_assoc, pure_bind, access_mem, memAccess_malloc]
  rw [SemM.run_bind, SemM.run_choose]
  simp only [T.ret_bind, T.prepend_nil]
  rw [SemM.run_bind, SemM.run_choose]
  simp only [T.ret_bind, T.prepend_nil]
  rw [SemM.run_bind, run_liftMem]
  have hnr : e.attrs.noreturn = false := ha.noreturn
  have hS : ∀ m' : Mem, HasTicks.tick s .int <
      HasTicks.tick ((HasTicks.bump (HasTicks.bump (pushed e.attrs s) .int) .int).setMem m') .int := by
    intro m'
    show HasTicks.tick s .int <
      HasTicks.tick (HasTicks.bump (HasTicks.bump (pushed e.attrs s) .int) .int) .int
    simp only [HasTicks.tick_bump_self]
    show HasTicks.tick s .int < HasTicks.tick s .int + 1 + 1
    omega
  generalize Mem.malloc _ _ _ _ _ _ = R
  rcases R with err | ⟨q, m'⟩ <;>
  simp [Libc.errnoSet, Libc.isNullVal, builtinResult, hnr, exitParams_empty _ _ _ _ _ hpa,
    pending_none _ _ dc m _ ha.mem hK ht, pushed, SemM.run_bind]
  · exact ⟨_, _, ⟨rfl, rfl⟩, hS s.mem⟩
  · by_cases hc : ((Libc.isNullArg (PPtr.val q) = true ∧ ¬nb.toNat = 0) ∧
        (e.attrs.mem.errnomem.excludes Access.write = true ∨
          ∃ x, x ∈ (HasTicks.bump (HasTicks.bump
              (StG.setActs s (e.attrs.envAct s.mem.blocks.size :: s.acts)) ChoiceKind.int)
              ChoiceKind.int).acts ∧ x.errnomem.excludes Access.write = true))
    · simp only [hc] at *
      simp [ub, SemM.run_throw]
      exact ⟨_, _, ⟨rfl, rfl⟩, hS m'⟩
    · simp only [hc] at *
      simp
      obtain ⟨r1, s1, h1, t1⟩ := qTick_ite_errnoStore (Libc.isNullArg (PPtr.val q) = true ∧ ¬nb.toNat = 0)
        Libc.enomem o ((HasTicks.bump (HasTicks.bump
          (StG.setActs s (e.attrs.envAct s.mem.blocks.size :: s.acts)) ChoiceKind.int)
          ChoiceKind.int).setMem m')
      have ht1 : HasTicks.tick s1 .int = HasTicks.tick ((HasTicks.bump (HasTicks.bump
          (StG.setActs s (e.attrs.envAct s.mem.blocks.size :: s.acts)) ChoiceKind.int)
          ChoiceKind.int).setMem m') .int := by
        show (StG.ticks s1).get _ = (StG.ticks _).get _
        rw [t1]
      rw [SemM.run_map, h1]
      rcases r1 with err | ⟨⟩
      · exact ⟨_, _, rfl, ht1 ▸ hS m'⟩
      · exact ⟨_, _, rfl, ht1 ▸ hS m'⟩

end

/-- **A machine step of an environment frame is `envStep`'s run**: whatever it ends in, the run of
`envStep` ends with the same events at the step's post-state (`machineT_env_ret` for any result). -/
theorem machineT_env_run {m : Module} {o : Orc} {e : EnvFrame} {st : List CallFrame}
    {s : St} {l : List Event} {y : MCfg ⊕ MEnd}
    (h : machineT {} m o (.exec (.env e) st, s) = .ret l y) :
    ∃ r, (haveI : Who := Who.main; (envStep {} m e : M StepRes)).run o s = .ret l (r, postSt y) := by
  unfold machineT SemM.cstep at h
  simp only [mstep_exec, SemM.run_map] at h
  change route <$> (fun p => (Except.map (FVM.execK st) p.fst, p.snd)) <$>
    (haveI : Who := Who.main; (envStep {} m e : M StepRes)).run o s = _ at h
  generalize (haveI : Who := Who.main; (envStep {} m e : M StepRes)).run o s = r at h ⊢
  cases r with
  | div d => cases h
  | ret l0 p =>
    obtain ⟨x, s0⟩ := p
    rw [T.map_ret, T.map_ret] at h
    refine ⟨x, ?_⟩
    cases x with
    | error err => simp [route, Except.map] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    | ok x =>
      cases hk : FVM.execK st x <;> simp [route, Except.map, hk] at h <;>
        obtain ⟨rfl, rfl⟩ := h <;> rfl

/-- The premises of a plain `malloc` frame at state `s` (those of `HeapSite.malloc_env_ok` without
the answers). -/
structure MallocFrame (m : Module) (e : EnvFrame) (dc : Decl) (s : St) : Prop where
  decl : m.decls[e.decl]? = some dc
  builtin : dc.builtin? = some .malloc
  norep : m.replaces? .malloc = none
  started : e.started = false
  exit : e.exit = none
  attrs : EnvPlain e.attrs
  arg : ∃ nb : BitVec 64, e.args = [.int 64 (.val nb)]
  params : ∀ a ∈ dc.paramAttrs, a = {}
  kinds : s.acts.all (·.kindsFree) = true
  threads : m.mayRunThreads = false

/-- **The machine step at a `malloc` frame ends** (no `div`). -/
theorem machineT_malloc_ret {m : Module} {e : EnvFrame} {dc : Decl} {o : Orc} {s : St}
    (st : List CallFrame) (hF : MallocFrame m e dc s) :
    ∃ l y, machineT {} m o (.exec (.env e) st, s) = .ret l y := by
  obtain ⟨nb, hargs⟩ := hF.arg
  obtain ⟨r, s', hr, -⟩ := haveI : Who := Who.main
    malloc_env_tick_lt m e dc nb o s hF.decl hF.builtin hF.norep hF.started hF.exit hF.attrs hargs
      hF.params hF.kinds hF.threads
  refine ⟨[], route ((Except.map (FVM.execK st) r), s'), ?_⟩
  unfold machineT SemM.cstep
  simp only [mstep_exec, SemM.run_map]
  change route <$> (fun p => (Except.map (FVM.execK st) p.fst, p.snd)) <$>
    (haveI : Who := Who.main; (envStep {} m e : M StepRes)).run o s = _
  rw [hr, T.map_ret, T.map_ret]

/-- **Every ending of the machine step at a `malloc` frame has read the answer**: the `int` counter
of its post-state is past `tick s .int`. -/
theorem machineT_malloc_tick_lt {m : Module} {e : EnvFrame} {dc : Decl} {o : Orc} {s : St}
    {st : List CallFrame} (hF : MallocFrame m e dc s) {l : List Event} {y : MCfg ⊕ MEnd}
    (h : machineT {} m o (.exec (.env e) st, s) = .ret l y) :
    HasTicks.tick s .int < HasTicks.tick (postSt y) .int := by
  obtain ⟨nb, hargs⟩ := hF.arg
  obtain ⟨r, hr⟩ := machineT_env_run h
  obtain ⟨r', s', hr', hlt⟩ := haveI : Who := Who.main
    malloc_env_tick_lt m e dc nb o s hF.decl hF.builtin hF.norep hF.started hF.exit hF.attrs hargs
      hF.params hF.kinds hF.threads
  rw [hr'] at hr
  cases hr
  exact hlt

/-- **At a `malloc` step, `LibChoiceOk` is the unguarded answer condition.** -/
theorem libChoiceOk_malloc_iff {m : Module} {e : EnvFrame} {dc : Decl} {o : Orc} {s : St}
    {st : List CallFrame} (hF : MallocFrame m e dc s) {l : List Event} {y : MCfg ⊕ MEnd}
    (h : machineT {} m o (.exec (.env e) st, s) = .ret l y) :
    LibChoiceOk o e dc s (postSt y) ↔ o.int (HasTicks.tick s .int) ≠ 1 := by
  unfold LibChoiceOk
  rw [hF.builtin]
  exact ⟨fun hc => hc (machineT_malloc_tick_lt hF h), fun hc _ => hc⟩

/-- **`LibStepOk` at a `malloc` frame gives the answer** `o.int (tick s .int) ≠ 1` (the premise of
`WalkLibF4At.MallocOkAt` at the frame's state). -/
theorem libStepOk_malloc {m : Module} {e : EnvFrame} {dc : Decl} {o : Orc} {s : St}
    {st : List CallFrame} (hF : MallocFrame m e dc s) (hok : LibStepOk m o (.exec (.env e) st, s)) :
    o.int (HasTicks.tick s .int) ≠ 1 := by
  obtain ⟨l, y, h⟩ := machineT_malloc_ret (o := o) st hF
  exact (libChoiceOk_malloc_iff hF h).1 (hok hF.exit hF.started dc hF.decl l y h)

/-! ## Examples (rule 6) -/

section Examples
open Equiv.Ops.HeapCallSiteExamples (heapProg)
open Equiv.Ops.HeapCallExecExamples (s0)

/-- `heapProg`'s `@malloc` (declaration 0) called with `i64 16`, as `malloc_site_inst` calls it. -/
def mallocFrame0 : EnvFrame :=
  { decl := 0, args := [.int 64 (.val 16#64)], argTys := [.int 64],
    attrs := (heapProg.decls[0]!).attrs.meet {} }

/-- **Instance**: every premise of `MallocFrame` holds at `heapProg`'s `@malloc` frame from `s0`. -/
theorem malloc_frame_inst : MallocFrame heapProg mallocFrame0 (heapProg.decls[0]!) s0 :=
  ⟨rfl, by decide +kernel, by decide +kernel, rfl, rfl,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨16#64, rfl⟩, by decide +kernel, rfl, by decide +kernel⟩

/-- **Instance**: the step at that frame ends, and every ending has read the answer at 0
(`Orc.zero` answers 0, which succeeds: `LibChoiceOk` holds). -/
theorem malloc_step_zero : ∃ l y, machineT {} heapProg Orc.zero (.exec (.env mallocFrame0) [], s0) = .ret l y ∧
    HasTicks.tick s0 .int < HasTicks.tick (postSt y) .int ∧
    LibChoiceOk Orc.zero mallocFrame0 (heapProg.decls[0]!) s0 (postSt y) := by
  obtain ⟨l, y, h⟩ := machineT_malloc_ret (o := Orc.zero) [] malloc_frame_inst
  exact ⟨l, y, h, machineT_malloc_tick_lt malloc_frame_inst h,
    (libChoiceOk_malloc_iff malloc_frame_inst h).2 (by decide)⟩

/-- **Mutation**: an oracle answering the failing `1` at the read position violates the step's
`LibChoiceOk` (the guard holds, so the condition is not vacuous). -/
theorem malloc_step_fail : ∃ l y, machineT {} heapProg ⟨fun _ => 1, fun _ => 0⟩ (.exec (.env mallocFrame0) [], s0) =
      .ret l y ∧ ¬ LibChoiceOk ⟨fun _ => 1, fun _ => 0⟩ mallocFrame0 (heapProg.decls[0]!) s0 (postSt y) := by
  obtain ⟨l, y, h⟩ := machineT_malloc_ret (o := ⟨fun _ => 1, fun _ => 0⟩) [] malloc_frame_inst
  exact ⟨l, y, h, fun hc => (libChoiceOk_malloc_iff malloc_frame_inst h).1 hc rfl⟩

end Examples

end Equiv.Whole.MallocTickAt
