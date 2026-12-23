import Equiv.Whole.LibIOEnvAt
import Equiv.Whole.MallocTickAt

/-!
# An output call's first step reads both its answers

`LibChoiceOk`'s `puts`/`putchar` arm is guarded: the first answer must not decode to `abort`/`spin`
if the step moved the `env` counter past `tick s .env`, and the second must be even if it moved it
past `tick s .env + 1`. `LibIOEnvAt.OutOkAt` (the premise of `RelF4CallCur`'s lemmas) is not
guarded. This file shows the guards hold at the step that runs a plain `puts`/`putchar` built-in,
so `LibStepOk` (hence `LibOk'`) gives `OutOkAt` at that step's state (as `MallocTickAt` does for
`malloc`):

* `putchar_stdio_tick`, `puts_stdio_tick`: every ending of `Libc.execStdio` reads `outEnd?`'s
  answer, and, unless it is `abort`/`spin`, `writeOrFail`'s (`OutTicks`). For `puts`, after a
  string read that succeeds and keeps the `env` counter.
* `stdio_env_tick`: `envStep` ends where the built-in's run left the counter, in every arm of its
  result (`.ret`, `.exit` through `beginExit`, `.trap`, `.hang`, an error).
* `machineT_out`, `libStepOk_out`: the machine step, then `LibChoiceOk` unguarded.
* `libStepOk_putchar` (`PutcharFrame`), `libStepOk_puts` (`PutsFrame`).

Rule 6 is in `OutTickAtExamples`.
-/

namespace Equiv.Whole.OutTickAt

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.LibIOEnvAt Equiv.Whole.LibIOPlainF4

section
local instance : Who := Who.main
open Equiv.Whole.LibIOF4.L

/-! ## Runs that keep or advance the `env` counter

In llvm2lean 0.4.1, an output error ends with `errnoSet e dc (code := none)` (`Libc/Stdio.lean:36,43`), whose
store draws the stored value from the environment (`errnoStore none`, `Libc/Base.lean:366-377`), so
the tail of a failed write may read one more answer. `QEnv x`: every run of `x` ends, at a state
whose `env` counter is at least the start's. -/

/-- Every run of `x` ends, at a state whose `env` counter is at least the start's. -/
def QEnv {α : Type} (x : M α) : Prop :=
  ∀ o (s : St), ∃ l r s', x.run o s = .ret l (r, s') ∧
    HasTicks.tick s .env ≤ HasTicks.tick s' .env

theorem QEnv.of_qTick {α : Type} {x : M α} (h : MallocTickAt.QTick x) : QEnv x := by
  intro o s
  obtain ⟨r, s', h1, t⟩ := h o s
  refine ⟨[], r, s', h1, ?_⟩
  show (StG.ticks s).get _ ≤ (StG.ticks s').get _
  rw [t]; exact Nat.le_refl _

theorem QEnv.bind {α β : Type} {x : M α} {f : α → M β} (hx : QEnv x) (hf : ∀ a, QEnv (f a)) :
    QEnv (x >>= f) := by
  intro o s
  obtain ⟨l, r, s1, h1, t1⟩ := hx o s
  cases r with
  | error e => exact ⟨l, .error e, s1, SemM.run_bind_error h1, t1⟩
  | ok a =>
    obtain ⟨l', r', s2, h2, t2⟩ := hf a o s1
    exact ⟨l ++ l', r', s2, by rw [SemM.run_bind_ok h1, h2]; rfl, Nat.le_trans t1 t2⟩

theorem QEnv.get_bind {α : Type} {f : St → M α} (hf : ∀ s, QEnv (f s)) : QEnv (get >>= f) := by
  intro o s
  obtain ⟨l, r, s', h, t⟩ := hf s o s
  exact ⟨l, r, s', by rw [SemM.run_bind_ok (run_get o s), T.prepend_nil]; exact h, t⟩

theorem qEnv_chooseEnv : QEnv (chooseEnv : M Nat) := by
  intro o s
  refine ⟨[], _, _, (rfl : SemM.run (chooseEnv : M Nat) o s =
    .ret [] (.ok (o.env (HasTicks.tick s .env)), HasTicks.bump s .env)), ?_⟩
  rw [HasTicks.tick_bump_self]; omega

open Equiv.Ops Equiv.Ops.HeapSite in
/-- `errnoStore` of any code ends, keeping or advancing the `env` counter (`Libc/Base.lean:366-377`:
`none` draws one answer). -/
theorem qEnv_errnoStore (code : Option Nat) : QEnv (Libc.errnoStore code : M Unit) := by
  unfold Libc.errnoStore
  refine QEnv.get_bind fun s => ?_
  split
  · refine QEnv.bind ?_ fun v => ?_
    · cases code with
      | none => exact QEnv.bind qEnv_chooseEnv fun _ => .of_qTick (MallocTickAt.QTick.pure _)
      | some c => exact .of_qTick (MallocTickAt.QTick.pure _)
    · refine .of_qTick ?_
      simp only [pure_bind, checkForeign_mem, access_mem, memAccess]
      split
      · split
        · exact MallocTickAt.QTick.bind (MallocTickAt.QTick.throw _) fun _ =>
            MallocTickAt.qTick_memWrite _
        · exact MallocTickAt.QTick.bind (MallocTickAt.QTick.modify _ fun _ => rfl) fun _ =>
            MallocTickAt.qTick_memWrite _
      · exact MallocTickAt.qTick_memWrite _
  · exact .of_qTick (MallocTickAt.QTick.pure _)

/-- `errnoSet` ends, keeping or advancing the `env` counter (`Libc/Base.lean:395-402`). -/
theorem qEnv_errnoSet (e : EnvFrame) (dc : Decl) (failed : Bool) (code : Option Nat) :
    QEnv (Libc.errnoSet e dc failed code : M Unit) := by
  unfold Libc.errnoSet
  refine QEnv.get_bind fun s => ?_
  have hj : ∀ u : Unit, QEnv (if failed = true then Libc.errnoStore code else pure () : M Unit) :=
    fun _ => by
      split
      · exact qEnv_errnoStore code
      · exact .of_qTick (MallocTickAt.QTick.pure _)
  dsimp only
  split
  · exact QEnv.bind (.of_qTick fun _ _ => ⟨_, _, rfl, rfl⟩) hj
  · exact hj ()

/-- `Libc.outTarget` (`Libc/Base.lean:232-234`) on the main thread reads the OS state's table. -/
theorem outTarget_any (fd : Nat) (o : Orc) (s : St) :
    (Libc.outTarget fd : M Libc.OutTo).run o s = .ret [] (.ok (Libc.OutTo.ofState s.os fd), s) := by
  have hm : Sys.mainOnly (inferInstance : Who) = true := rfl
  unfold Libc.outTarget
  rw [if_pos hm, SemM.run_bind]
  rfl

theorem writeOrFail_any (out : Array Char) (o : Orc) (s : St) :
    ∃ l w, (Libc.writeOrFail out : M (Except Nat Nat)).run o s =
      .ret l (.ok w, HasTicks.bump s .env) := by
  unfold Libc.writeOrFail
  rw [SemM.run_bind, show SemM.run (chooseEnv : M Nat) o s =
    .ret [] (.ok (o.env (HasTicks.tick s .env)), HasTicks.bump s .env) from rfl]
  simp only [T.ret_bind, T.prepend_nil]
  rw [SemM.run_bind, outTarget_any 1 o _]
  simp only [T.ret_bind, T.prepend_nil]
  generalize Libc.OutTo.ofState _ 1 = to
  split
  · simp only [Libc.write, SemM.run_bind]
    split
    · exact ⟨_, _, rfl⟩
    · cases to <;> exact ⟨_, _, rfl⟩
  · simp only [SemM.run_bind]
    cases to <;> exact ⟨_, _, rfl⟩

/-- The output and its `errno` tail: one answer, then a tail that keeps or advances the counter. -/
theorem write_tail {α : Type} (out : Array Char) (e : EnvFrame) (dc : Decl) (a : Nat → α) (b : α)
    (o : Orc) (s : St) :
    ∃ l r s', (do
        let w ← (Libc.writeOrFail out : M (Except Nat Nat))
        match w with
        | .ok j => pure (a j)
        | .error _ => do Libc.errnoSet e dc (code := none); pure b : M α).run o s =
      .ret l (r, s') ∧ HasTicks.tick s .env + 1 ≤ HasTicks.tick s' .env := by
  obtain ⟨l, w, hw⟩ := writeOrFail_any out o s
  rw [SemM.run_bind, hw, T.ret_bind]
  have h1 : HasTicks.tick s .env + 1 ≤ HasTicks.tick (HasTicks.bump s .env) .env := by
    rw [HasTicks.tick_bump_self]; exact Nat.le_refl _
  cases w with
  | ok _ => exact ⟨_, _, _, rfl, h1⟩
  | error _ =>
    obtain ⟨l2, r2, s2, h2, t2⟩ := QEnv.bind (qEnv_errnoSet e dc true none)
      (fun _ => .of_qTick (MallocTickAt.QTick.pure b)) o (HasTicks.bump s .env)
    exact ⟨_, _, _, congrArg (T.prepend l) h2, Nat.le_trans h1 t2⟩

theorem putchar_stdio_tick (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (x : BitVec 32) (o : Orc)
    (s : St) :
    ∃ l r s', (Libc.execStdio cfg .putchar e dc [.int 32 (.val x)] : M Libc.Res).run o s =
        .ret l (r, s') ∧
      HasTicks.tick s .env < HasTicks.tick s' .env ∧
      (Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) ≠ .abort →
        Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) ≠ .spin →
        HasTicks.tick s .env + 1 < HasTicks.tick s' .env) := by
  unfold Libc.execStdio Libc.natArg Libc.outEnd?
  simp only [Val.asInt_int, SemM.run_bind, SemM.run_pure, T.ret_bind, T.prepend_nil]
  rw [show SemM.run (chooseEnv : M Nat) o s =
    .ret [] (.ok (o.env (HasTicks.tick s .env)), HasTicks.bump s .env) from rfl]
  simp only [T.ret_bind, T.prepend_nil]
  generalize hA : Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) = A
  have h1 : HasTicks.tick s .env < HasTicks.tick (HasTicks.bump s .env) .env := by
    rw [HasTicks.tick_bump_self]; omega
  cases A
  all_goals first
    | exact ⟨_, _, _, rfl, h1, fun h _ => absurd rfl h⟩
    | exact ⟨_, _, _, rfl, h1, fun _ h => absurd rfl h⟩
    | skip
  all_goals
    simp only [SemM.run_pure, T.ret_bind, T.prepend_nil]
    obtain ⟨l, r, s', h, ht⟩ := write_tail #[Char.ofNat (x.toNat % 256)] e dc
      (fun _ => Libc.Res.ret (Val.int 32 (PVal.val (BitVec.ofNat 32 (x.toNat % 256))))) (Libc.Res.ret Libc.eof)
      o (HasTicks.bump s .env)
    rw [HasTicks.tick_bump_self] at ht
    exact ⟨_, _, _, h, by omega, fun _ _ => by omega⟩

theorem puts_stdio_tick (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (p : PPtr) (bs : List UInt8)
    (o : Orc) (s s1 : St) (l0 : List Event)
    (hc : (Libc.cStr p : M (List UInt8)).run o s = .ret l0 (.ok bs, s1))
    (ht : HasTicks.tick s1 .env = HasTicks.tick s .env) :
    ∃ l r s', (Libc.execStdio cfg .puts e dc [.ptr p] : M Libc.Res).run o s = .ret l (r, s') ∧
      HasTicks.tick s .env < HasTicks.tick s' .env ∧
      (Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) ≠ .abort →
        Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) ≠ .spin →
        HasTicks.tick s .env + 1 < HasTicks.tick s' .env) := by
  rw [← ht]
  unfold Libc.execStdio Libc.outEnd?
  simp only [Libc.ptrVal, IR.liftExcept, SemM.run_bind, SemM.run_pure, T.ret_bind, T.prepend_nil, hc]
  rw [show SemM.run (chooseEnv : M Nat) o s1 =
    .ret [] (.ok (o.env (HasTicks.tick s1 .env)), HasTicks.bump s1 .env) from rfl]
  simp only [T.ret_bind, T.prepend_nil]
  generalize hA : Libc.outAct e.attrs (o.env (HasTicks.tick s1 .env)) = A
  have h1 : HasTicks.tick s1 .env < HasTicks.tick (HasTicks.bump s1 .env) .env := by
    rw [HasTicks.tick_bump_self]; omega
  cases A
  all_goals first
    | exact ⟨_, _, _, rfl, h1, fun h _ => absurd rfl h⟩
    | exact ⟨_, _, _, rfl, h1, fun _ h => absurd rfl h⟩
    | skip
  all_goals
    simp only [SemM.run_pure, T.ret_bind, T.prepend_nil]
    obtain ⟨l, r, s', h, ht⟩ := write_tail ((bs.map Libc.byteChar).toArray.push '\n') e dc
      (fun j => Libc.Res.ret (Val.int 32 (PVal.val (BitVec.ofNat 32 ((j + 1) % 2 ^ 31))))) (Libc.Res.ret Libc.eof)
      o (HasTicks.bump s1 .env)
    rw [HasTicks.tick_bump_self] at ht
    exact ⟨l0 ++ l, r, s', (congrArg (T.prepend l0) h).trans (by simp [T.prepend_ret]),
      by omega, fun _ _ => by omega⟩

/-- The ticks the answer reading of an output built-in must reach: past `n`, and past `n + 1`
unless its first answer ends the call (`abort`/`spin`). -/
def OutTicks (a : FnAttrs) (o : Orc) (n : Nat) (s' : St) : Prop :=
  n < HasTicks.tick s' .env ∧
    (Libc.outAct a (o.env n) ≠ .abort → Libc.outAct a (o.env n) ≠ .spin →
      n + 1 < HasTicks.tick s' .env)

/-- **The environment step of a plain `puts`/`putchar` frame reads its answers**: whatever the
built-in's run ends in (`.ret`, `.exit`, `.trap`, `.hang` or an error), the step ends at a state
whose `env` counter is where the run left it, so `OutTicks` carries over. -/
theorem stdio_env_tick (m : Module) (e : EnvFrame) (dc : Decl) (fn : Libc.Fn)
    (hf : fn = .puts ∨ fn = .putchar) (args : List Val) (o : Orc) (s : St)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some fn)
    (hrep : m.replaces? fn = none) (hst : e.started = false) (hex : e.exit = none)
    (hpre : (Libc.prelude fn e dc : M (List Val)).run o s = .ret [] (.ok args, s))
    (hnr : e.attrs.noreturn = false) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hpend : Libc.pending fn e dc s.acts m = none)
    (hX : ∃ l r s2, (Libc.execStdio {} fn e dc args : M Libc.Res).run o
        (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)) = .ret l (r, s2) ∧
      OutTicks e.attrs o (HasTicks.tick s .env) s2) :
    ∃ l r s', (envStep {} m e : M StepRes).run o s = .ret l (r, s') ∧
      OutTicks e.attrs o (HasTicks.tick s .env) s' := by
  obtain ⟨l, r, s2, hr, h1, h2⟩ := hX
  rcases hf with rfl | rfl <;>
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind, hpre, withLimits, exitLimits,
    Libc.Res.endsRun, Libc.exec, run_memRead_size, hr, builtinResult, hnr,
    exitParams_empty _ _ _ _ _ hpa, hpend] <;>
  rcases r with err | (v | c | _ | _)
  all_goals first
    | exact ⟨_, _, _, rfl, h1, h2⟩
    | (simp [SemM.run_modify, SemM.run_pure, SemM.run_throw]
       exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h1, h2⟩)
    | skip
  all_goals
    simp only [SemM.run_pure, T.ret_bind, T.prepend_nil, ite_true]
    unfold beginExit
    by_cases hx : s2.atexit.exiting = true <;>
      simp [SemM.run_bind, SemM.run_get, hx, ub, SemM.run_throw] <;>
      first
      | exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h1, h2⟩
      | (split
         · simp [SemM.run_throw]; exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h1, h2⟩
         · simp [SemM.run_bind, SemM.run_modify, run_memRead_size, SemM.run_map, T.map_ret]
           exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h1, h2⟩)

theorem putchar_env_tick (m : Module) (e : EnvFrame) (dc : Decl) (x : BitVec 32) (o : Orc) (s : St)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .putchar)
    (hrep : m.replaces? .putchar = none) (hst : e.started = false) (hex : e.exit = none)
    (hpre : (Libc.prelude .putchar e dc : M (List Val)).run o s = .ret [] (.ok [.int 32 (.val x)], s))
    (hnr : e.attrs.noreturn = false) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hpend : Libc.pending .putchar e dc s.acts m = none) :
    ∃ l r s', (envStep {} m e : M StepRes).run o s = .ret l (r, s') ∧
      OutTicks e.attrs o (HasTicks.tick s .env) s' := by
  refine stdio_env_tick m e dc .putchar (.inr rfl) _ o s hd hb hrep hst hex hpre hnr hpa hpend ?_
  obtain ⟨l, r, s2, hr, h1, h2⟩ := putchar_stdio_tick {} e dc x o
    (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts))
  rw [tick_setActs] at h1 h2
  exact ⟨l, r, s2, hr, h1, h2⟩

theorem puts_env_tick (m : Module) (e : EnvFrame) (dc : Decl) (p : PPtr) (bs : List UInt8)
    (o : Orc) (s : St) (l0 : List Event) (s1 : St)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .puts)
    (hrep : m.replaces? .puts = none) (hst : e.started = false) (hex : e.exit = none)
    (hpre : (Libc.prelude .puts e dc : M (List Val)).run o s = .ret [] (.ok [.ptr p], s))
    (hnr : e.attrs.noreturn = false) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hpend : Libc.pending .puts e dc s.acts m = none)
    (hc : (Libc.cStr p : M (List UInt8)).run o
        (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)) = .ret l0 (.ok bs, s1))
    (ht : HasTicks.tick s1 .env = HasTicks.tick s .env) :
    ∃ l r s', (envStep {} m e : M StepRes).run o s = .ret l (r, s') ∧
      OutTicks e.attrs o (HasTicks.tick s .env) s' := by
  refine stdio_env_tick m e dc .puts (.inl rfl) _ o s hd hb hrep hst hex hpre hnr hpa hpend ?_
  obtain ⟨l, r, s2, hr, h1, h2⟩ := puts_stdio_tick {} e dc p bs o _ s1 l0 hc
    (by rw [ht, tick_setActs])
  rw [tick_setActs] at h1 h2
  exact ⟨l, r, s2, hr, h1, h2⟩

/-- **The machine step at an output frame**: if `envStep` ends with `OutTicks`, the machine step
ends, and every ending is at a post-state with `OutTicks`. -/
theorem machineT_out {m : Module} {e : EnvFrame} {o : Orc} {s : St} (st : List CallFrame)
    (hE : ∃ l r s', (envStep {} m e : M StepRes).run o s = .ret l (r, s') ∧
      OutTicks e.attrs o (HasTicks.tick s .env) s') :
    (∃ l y, machineT {} m o (.exec (.env e) st, s) = .ret l y) ∧
    ∀ l y, machineT {} m o (.exec (.env e) st, s) = .ret l y →
      OutTicks e.attrs o (HasTicks.tick s .env) (postSt y) := by
  obtain ⟨l, r, s', hr, hT⟩ := hE
  refine ⟨⟨l, route ((Except.map (FVM.execK st) r), s'), ?_⟩, fun l' y h => ?_⟩
  · unfold machineT SemM.cstep
    simp only [mstep_exec, SemM.run_map]
    change route <$> (fun p => (Except.map (FVM.execK st) p.fst, p.snd)) <$>
      (envStep {} m e : M StepRes).run o s = _
    rw [hr, T.map_ret, T.map_ret]
  · obtain ⟨r', hr'⟩ := MallocTickAt.machineT_env_run h
    rw [hr] at hr'
    cases hr'
    exact hT

/-- **`LibStepOk` at an output frame gives `OutOkAt`**, when the frame's step reads its answers
(`OutTicks` at every ending of `envStep`). -/
theorem libStepOk_out {m : Module} {e : EnvFrame} {dc : Decl} {o : Orc} {s : St}
    {st : List CallFrame} (hd : m.decls[e.decl]? = some dc)
    (hb : dc.builtin? = some .puts ∨ dc.builtin? = some .putchar)
    (hex : e.exit = none) (hst : e.started = false)
    (hE : ∃ l r s', (envStep {} m e : M StepRes).run o s = .ret l (r, s') ∧
      OutTicks e.attrs o (HasTicks.tick s .env) s')
    (hok : LibStepOk m o (.exec (.env e) st, s)) : OutOkAt e.attrs o s := by
  obtain ⟨⟨l, y, h⟩, hT⟩ := machineT_out st hE
  have hc := hok hex hst dc hd l y h
  obtain ⟨h1, h2⟩ := hT l y h
  have hc' : (HasTicks.tick s .env < HasTicks.tick (postSt y) .env →
        Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) ≠ .abort ∧
        Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) ≠ .spin) ∧
      (HasTicks.tick s .env + 1 < HasTicks.tick (postSt y) .env →
        o.env (HasTicks.tick s .env + 1) % 2 = 0) := by
    unfold LibChoiceOk at hc
    rcases hb with hb | hb <;> rw [hb] at hc <;> exact hc
  obtain ⟨ha, hs⟩ := hc'.1 h1
  exact ⟨ha, hs, hc'.2 (h2 ha hs)⟩

/-- The premises of a plain `putchar(x)` frame at state `s`. -/
structure PutcharFrame (m : Module) (e : EnvFrame) (dc : Decl) (s : St) : Prop where
  decl : m.decls[e.decl]? = some dc
  builtin : dc.builtin? = some .putchar
  norep : m.replaces? .putchar = none
  started : e.started = false
  exit : e.exit = none
  attrs : PlainAttrs e.attrs
  arg : ∃ x : BitVec 32, e.args = [.int 32 (.val x)]
  params : ∀ a ∈ dc.paramAttrs, a = {}
  kinds : s.acts.all (·.kindsFree) = true
  threads : m.mayRunThreads = false

/-- The premises of a plain `puts(q)` frame at state `s`, with the string read succeeding (at the
state the built-in runs from, keeping the `env` counter). -/
structure PutsFrame (m : Module) (e : EnvFrame) (dc : Decl) (o : Orc) (s : St) : Prop where
  decl : m.decls[e.decl]? = some dc
  builtin : dc.builtin? = some .puts
  norep : m.replaces? .puts = none
  started : e.started = false
  exit : e.exit = none
  attrs : PlainAttrs e.attrs
  arg : ∃ (q : Ptr) (a : BitVec 64), e.args = [.ptr (.val q)] ∧ (PPtr.val q).addr? s.mem = some a ∧
    ∃ l0 bs s1, (Libc.cStr (.val q) : M (List UInt8)).run o
        (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)) = .ret l0 (.ok bs, s1) ∧
      HasTicks.tick s1 .env = HasTicks.tick s .env
  params : ∀ a ∈ dc.paramAttrs, a = {}
  kinds : s.acts.all (·.kindsFree) = true
  threads : m.mayRunThreads = false

/-- **`LibStepOk` at a plain `putchar` frame gives `OutOkAt`** (both answers of the call). -/
theorem libStepOk_putchar {m : Module} {e : EnvFrame} {dc : Decl} {o : Orc} {s : St}
    {st : List CallFrame} (hF : PutcharFrame m e dc s)
    (hok : LibStepOk m o (.exec (.env e) st, s)) : OutOkAt e.attrs o s := by
  obtain ⟨x, hargs⟩ := hF.arg
  exact libStepOk_out hF.decl (.inr hF.builtin) hF.exit hF.started
    (putchar_env_tick m e dc x o s hF.decl hF.builtin hF.norep hF.started hF.exit
      (putchar_prelude e dc x o s hF.attrs hargs hF.params hF.kinds) hF.attrs.noreturn hF.params
      (pending_none _ _ dc m _ hF.attrs hF.kinds hF.threads)) hok

/-- **`LibStepOk` at a plain `puts` frame whose string read succeeds gives `OutOkAt`**. -/
theorem libStepOk_puts {m : Module} {e : EnvFrame} {dc : Decl} {o : Orc} {s : St}
    {st : List CallFrame} (hF : PutsFrame m e dc o s)
    (hok : LibStepOk m o (.exec (.env e) st, s)) : OutOkAt e.attrs o s := by
  obtain ⟨q, a, hargs, hp, l0, bs, s1, hc, ht⟩ := hF.arg
  exact libStepOk_out hF.decl (.inl hF.builtin) hF.exit hF.started
    (puts_env_tick m e dc (.val q) bs o s l0 s1 hF.decl hF.builtin hF.norep hF.started hF.exit
      (LibIOPutsPlainF4.puts_prelude e dc q a o s hF.attrs hargs hF.params hF.kinds hp)
      hF.attrs.noreturn hF.params (pending_none _ _ dc m _ hF.attrs hF.kinds hF.threads) hc ht) hok

end

end Equiv.Whole.OutTickAt
