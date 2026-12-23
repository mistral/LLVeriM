import Equiv.Whole.LibOkExact
import Equiv.Ops.TickKeepF5
import Equiv.Ops.HeapCallExec
import LLVM2Lean.IR.Concurrency.Bind.StepShape
/-!
# What a D-0047 failing step does (proof of `failStep_effect_stmt`)

`failStep_effect` proves `LibOkExact.failStep_effect_stmt`: at a `FailStep` (a reached first step
of a built-in's environment frame that reads one of D-0047's failing answers), a `malloc` step
returns no pointer but null, and a `puts`/`putchar` step returns `EOF` or no value at all (the
`outEnd?` trap or hang). The step may instead end in an outcome its later checks raise.

Route: every library primitive the step runs keeps the tick counters (`Fixes tk`, the `k_*`
lemmas, from `TickKeepF5`'s walk) except the reads of `allocSucceeds`, `outEnd?` and
`writeOrFail`; `env_ret` reduces a returning `envStep` to `Libc.exec`'s result; `malloc_exec`,
`puts_exec` and `putchar_exec` read off the value from the answers at the counters
(`Sem/Libc/Stdlib.lean`, `Sem/Libc/Stdio.lean`, `Sem/Libc/Base.lean` under
`../../llvm2lean/LLVM2Lean/IR/`), and `machineT_env_ret` turns a machine step
that returns into the `envStep` run.

**Status: proved** (no `sorry`; axioms propext, Classical.choice, Quot.sound).
-/

open LLVM2Lean LLVM2Lean.IR FVM
namespace Equiv.Whole.LibOkExactEffect
set_option linter.unusedSectionVars false
variable {α : Type} {w : Who}
def tk {H : Type} (s : StG H) : Ticks := s.ticks
theorem k_liftExcept (e : Except Outcome α) : Fixes tk (liftExcept e) := by
  cases e <;> simp only [liftExcept_ok, liftExcept_error] <;> keeps
theorem k_ub (why : String) : Fixes tk (ub why : M α) := Fixes.throw' _
theorem k_unsupported (w : String) : Fixes tk (unsupported w : M α) := Fixes.throw' _
theorem k_throwIllFormed (w : String) : Fixes tk (throwIllFormed w : M α) := Fixes.throw' _
theorem k_getMem : Fixes tk getMem := by unfold getMem; keeps
theorem k_setMem (mm : Mem) : Fixes tk (setMem mm) := by unfold setMem; keeps
attribute [local semwalk] k_liftExcept k_ub k_unsupported k_throwIllFormed k_getMem k_setMem
theorem k_memRead (f : Mem → Except Outcome α) : Fixes tk (memRead f) := by
  unfold memRead; keeps
theorem k_memWrite (f : Mem → Except Outcome Mem) : Fixes tk (memWrite f) := by
  unfold memWrite; keeps
theorem k_liftMem (f : Mem → Except Outcome (α × Mem)) : Fixes tk (liftMem f) := by
  unfold liftMem; keeps
attribute [local semwalk] k_memRead k_memWrite k_liftMem
theorem k_access {β : Type} (r : CReq β) : Fixes tk (LHeap.access (H := Mem) w r) := by
  cases r <;> simp only [access_mem, memAccess] <;> first
    | exact k_memRead _ | exact k_memWrite _ | exact k_liftMem _
    | exact Fixes.pure' _
    | (split <;> exact k_memWrite _)
attribute [local semwalk] k_access
theorem k_checkEffect (p : PPtr) (n : Nat) (w d : Bool) :
    Fixes tk (checkEffect p n w d) := by
  unfold checkEffect; simp only [checkForeign_mem, pure_bind]; keeps
theorem k_asInt (w : Nat) (v : Val) : Fixes tk (v.asInt w : M (PVal w)) := by
  unfold Val.asInt; keeps
theorem k_fixedR (p : PPtr) : Fixes tk (p.fixedR) := by
  unfold PPtr.fixedR; keeps
attribute [local semwalk] k_checkEffect k_asInt k_fixedR
theorem k_applyLeaf (md : ValMd) (v : Val) : Fixes tk (md.applyLeaf v) := by
  unfold ValMd.applyLeaf; keeps
attribute [local semwalk] k_applyLeaf
theorem k_applyPoison (md : ValMd) (v : Val) : Fixes tk (md.applyPoison v) := by
  unfold ValMd.applyPoison; keeps
theorem k_resolveR (p : PPtr) (n al : Nat) (c : Bool) :
    Fixes tk (p.resolveR n al c) := by
  unfold PPtr.resolveR; keeps
attribute [local semwalk] k_applyPoison k_resolveR
theorem k_resolveP (p : PPtr) (n : Nat) (c : Bool) : Fixes tk (p.resolveP n c) := by
  unfold PPtr.resolveP; keeps
theorem k_checkDerefBytes (w a : String) (p : Ptr) (n : Nat) :
    Fixes tk (checkDerefBytes w a p n) := by
  unfold checkDerefBytes; keeps
attribute [local semwalk] k_resolveP k_checkDerefBytes
theorem k_checkAttrs (w : String) (a : ParamAttrs) (v : Val) : Fixes tk (checkAttrs w a v) := by
  unfold checkAttrs; keeps
attribute [local semwalk] k_checkAttrs
theorem k_checkArgs (w : String) (c : _) (pa : List ParamAttrs) (args : List Val) :
    Fixes tk (checkArgs w c pa args : M _) := by
  unfold checkArgs; keeps
attribute [local semwalk] k_checkArgs
theorem k_prelude (f : Libc.Fn) (e : EnvFrame) (dc : Decl) :
    Fixes tk (Libc.prelude f e dc : M _) := by
  unfold Libc.prelude; keeps
theorem k_natArg (w : Nat) (v : Val) : Fixes tk (Libc.natArg w v : M _) := by
  unfold Libc.natArg; keeps
theorem k_cStr (p : PPtr) (mx : Option Nat) (d : Bool) : Fixes tk (Libc.cStr p mx d : M _) := by
  unfold Libc.cStr; keeps
theorem tick_of_tk {s s' : St} (h : tk s' = tk s) (k : ChoiceKind) :
    HasTicks.tick s' k = HasTicks.tick s k := by
  show (s'.ticks).get k = (s.ticks).get k
  unfold tk at h; rw [h]

section
variable [Who]
theorem malloc_null {n : Nat} {o : Orc} {s s' : St} {l : List Event} {v : Val}
    (h : (Libc.heapAlloc {} .malloc n : M Val).run o s = .ret l (.ok v, s'))
    (h1 : o.int (HasTicks.tick s .int) = 1) : v = .ptr (.val Ptr.null) := by
  simp only [Libc.heapAlloc, Libc.allocOk, Libc.allocSucceeds, Libc.heapFits, SemM.run_bind,
    bind_assoc, pure_bind] at h
  have h1' : o.get .int (HasTicks.tick s .int) = 1 := h1
  simp only [FVM.chooseInt, FVM.SemM.run_choose, FVM.T.ret_bind, FVM.T.prepend_nil, h1',
    access_mem, memAccess_malloc, run_liftMem, bne_self_eq_false, Bool.false_and, SemM.run_pure] at h
  simp only [Mem.malloc, Bool.not_false, Bool.true_or, ↓reduceIte, FVM.T.ret_bind,
    FVM.T.prepend_nil] at h
  simp at h
  exact h.2.1.symm
theorem env_ret {m : Module} {e : EnvFrame} {o : Orc} {s s' : St} {l : List Event} {v : Val}
    {f : Libc.Fn} {dc : Decl}
    (hex : e.exit = none) (hst : e.started = false) (hd : m.decls[e.decl]? = some dc)
    (hb : dc.builtin? = some f)
    (h : (envStep {} m e : M StepRes).run o s = .ret l (.ok (.inr (.inl (.ret v))), s')) :
    ∃ args s3 l3 s4, tk s3 = tk s ∧
      (Libc.exec {} m f e dc args : M _).run o s3 = .ret l3 (.ok (.ret v), s4) := by
  simp only [envStep, hex, Module.decl?, hd, hb, hst, pure_bind, Bool.false_eq_true,
    ↓reduceIte] at h
  obtain ⟨l1, args, s1, l2, h1, h⟩ := run_bind_ok_inv h
  have t1 := (k_prelude f e dc).run h1
  cases hrep : m.replaces? f with
  | some n =>
    simp only [hrep] at h
    exfalso
    have hu : ∀ {β : Type} (w : String) (k : β → M StepRes) o s,
        ((unsupported w : M β) >>= k).run o s = .ret [] (.error (.unsupported w), s) := by
      intros; rfl
    have hub : ∀ {β : Type} (w : String) (k : β → M StepRes) o s,
        ((ub w : M β) >>= k).run o s = .ret [] (.error (.ub w), s) := by
      intros; rfl
    repeat (first
      | (rw [hub] at h; cases h)
      | (rw [hu] at h; cases h)
      | (split at h)
      | (obtain ⟨_, _, _, _, _, h⟩ := run_bind_ok_inv h))
  | none =>
    simp only [hrep] at h
    obtain ⟨_, s0, s2, _, hg, h⟩ := run_bind_ok_inv h
    have t2 : tk s2 = tk s1 := (Fixes.get' (f := tk)).run hg
    obtain ⟨_, r, s5, _, hw, h⟩ := run_bind_ok_inv h
    unfold withLimits at hw
    obtain ⟨_, mk, s3, _, ha, hw⟩ := run_bind_ok_inv hw
    have t3 : tk s3 = tk s2 := (k_access _).run ha
    obtain ⟨_, _, s3', _, hm, hw⟩ := run_bind_ok_inv hw
    have t3' : tk s3' = tk s3 := (Fixes.modify' (f := tk) (g := fun s => s.setActs (e.attrs.envAct mk :: s.acts)) (fun _ => rfl)).run hm
    obtain ⟨l4, r', s4, _, hx, hw⟩ := run_bind_ok_inv hw
    obtain ⟨_, _, _, _, _, hw⟩ := run_bind_ok_inv hw
    simp only [SemM.run_pure] at hw
    cases hw
    cases r with
    | ret v0 =>
      simp only at h
      obtain ⟨_, v1, _, _, hbr, h⟩ := run_bind_ok_inv h
      obtain ⟨_, _, _, _, _, h⟩ := run_bind_ok_inv h
      simp only [SemM.run_pure] at h
      have hv : v1 = v := by simp at h; exact h.2.1
      subst hv
      have hv0 : v1 = v0 := by
        unfold builtinResult at hbr
        cases hnr : e.attrs.noreturn
        · simp only [hnr, Bool.false_eq_true, ↓reduceIte] at hbr
          obtain ⟨_, _, _, _, _, hbr⟩ := run_bind_ok_inv hbr
          simp only [SemM.run_pure] at hbr
          simp at hbr; exact hbr.2.1.symm
        · simp only [hnr, ↓reduceIte] at hbr
          obtain ⟨_, _, _, _, hu, _⟩ := run_bind_ok_inv hbr
          simp [ub, SemM.run_throw] at hu
      subst hv0
      exact ⟨args, s3', l4, s4, by rw [t3', t3, t2, t1], hx⟩
    | exit c =>
      exfalso
      simp only at h
      obtain ⟨_, _, _, _, _, h⟩ := run_bind_ok_inv h
      have hr : Rets (fun r : StepRes => r.isLeft) (beginExit e (.status c) : M StepRes) := by
        unfold beginExit
        repeat (first
          | (refine Rets.bind fun _ => ?_)
          | split
          | (dsimp only)
          | exact Rets.throw _
          | exact Rets.pure rfl)
      simpa using hr _ _ _ _ _ h
    | trap =>
      exfalso
      simp only at h
      obtain ⟨_, _, _, _, _, h⟩ := run_bind_ok_inv h
      cases h
    | hang =>
      exfalso
      simp only at h
      obtain ⟨_, _, _, _, _, h⟩ := run_bind_ok_inv h
      simp [SemM.run_pure] at h
    | next c =>
      exfalso
      simp only at h
      obtain ⟨_, _, _, _, _, h⟩ := run_bind_ok_inv h
      simp [SemM.run_pure] at h
theorem malloc_exec {m : Module} {e : EnvFrame} {dc : Decl} {args : List Val} {o : Orc} {s s' : St}
    {l : List Event} {v : Val}
    (h : (Libc.exec {} m .malloc e dc args : M _).run o s = .ret l (.ok (.ret v), s'))
    (h1 : o.int (HasTicks.tick s .int) = 1) : v = .ptr (.val Ptr.null) := by
  change (Libc.execAlloc {} .malloc e dc args : M _).run o s = _ at h
  unfold Libc.execAlloc at h
  match args, h with
  | [n], h =>
    simp only at h
    obtain ⟨_, k, s1, _, hn, h⟩ := run_bind_ok_inv h
    have t1 : tk s1 = tk s := (k_natArg 64 n).run hn
    obtain ⟨_, r, s2, _, ha, h⟩ := run_bind_ok_inv h
    obtain ⟨_, _, _, _, _, h⟩ := run_bind_ok_inv h
    simp only [SemM.run_pure] at h
    have hr : r = v := by simp at h; exact h.2.1
    subst hr
    exact malloc_null ha (by rw [tick_of_tk t1]; exact h1)
  | [], h => cases h
  | _ :: _ :: _, h => cases h
theorem chooseEnv_inv {o : Orc} {s s' : St} {l : List Event} {k : Nat}
    (h : (FVM.chooseEnv : M Nat).run o s = .ret l (.ok k, s')) :
    k = o.env (HasTicks.tick s .env) ∧ s' = HasTicks.bump s .env := by
  have h0 : (FVM.chooseEnv : M Nat).run o s =
      .ret [] (.ok (o.env (HasTicks.tick s .env)), HasTicks.bump s .env) := rfl
  rw [h0] at h
  simp at h; exact ⟨h.2.1.symm, h.2.2.symm⟩

theorem outEnd_inv {e : EnvFrame} {o : Orc} {s s' : St} {l : List Event} {r : Option Libc.Res}
    (h : (Libc.outEnd? e : M _).run o s = .ret l (.ok r, s')) :
    s' = HasTicks.bump s .env ∧
    (Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) = .abort → r = some .trap) ∧
    (Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) = .spin → r = some .hang) ∧
    (Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) ≠ .abort →
      Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) ≠ .spin → r = none) := by
  unfold Libc.outEnd? at h
  obtain ⟨_, k, s1, _, hk, h⟩ := run_bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := chooseEnv_inv hk
  generalize ha : Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) = a at h ⊢
  cases a <;> simp [SemM.run_pure] at h <;> simp [h]

theorem writeOrFail_odd {out : Array Char} {o : Orc} {s s' : St} {l : List Event}
    {x : Except Nat Nat} (hne : out.isEmpty = false)
    (h : (Libc.writeOrFail out : M _).run o s = .ret l (.ok x, s'))
    (hodd : o.env (HasTicks.tick s .env) % 2 = 1) : ∃ q, x = .error q := by
  unfold Libc.writeOrFail at h
  obtain ⟨_, k, s1, _, hk, h⟩ := run_bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := chooseEnv_inv hk
  obtain ⟨_, _, _, _, _, h⟩ := run_bind_ok_inv h
  have hc : (decide (o.env (HasTicks.tick s .env) % 2 = 0) || out.isEmpty) = false := by
    simp [hodd, hne]
  set_option linter.deprecated false in
  rw [if_neg (by rw [hc]; exact Bool.false_ne_true)] at h
  obtain ⟨_, _, _, _, _, h⟩ := run_bind_ok_inv h
  simp [SemM.run_pure] at h
  exact ⟨_, h.2.1.symm⟩

theorem puts_exec {m : Module} {e : EnvFrame} {dc : Decl} {args : List Val} {o : Orc} {s s' : St}
    {l : List Event} {v : Val}
    (h : (Libc.exec {} m .puts e dc args : M _).run o s = .ret l (.ok (.ret v), s')) :
    Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) ≠ .abort ∧
    Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) ≠ .spin ∧
    (o.env (HasTicks.tick s .env + 1) % 2 = 1 → v = Libc.eof) := by
  change (Libc.execStdio {} .puts e dc args : M _).run o s = _ at h
  unfold Libc.execStdio at h
  match args, h with
  | [p], h =>
    simp only at h
    obtain ⟨_, q, s1, _, hq, h⟩ := run_bind_ok_inv h
    have t1 : tk s1 = tk s := (k_liftExcept _).run hq
    obtain ⟨_, bs, s2, _, hb, h⟩ := run_bind_ok_inv h
    have t2 : tk s2 = tk s1 := (k_cStr _ _ _).run hb
    obtain ⟨_, r, s3, _, ho, h⟩ := run_bind_ok_inv h
    have tt : HasTicks.tick s2 .env = HasTicks.tick s .env := by
      rw [tick_of_tk t2, tick_of_tk t1]
    obtain ⟨rfl, hab, hsp, hno⟩ := outEnd_inv ho
    rw [tt] at hab hsp hno
    refine ⟨fun hc => ?_, fun hc => ?_, fun hodd => ?_⟩
    · rw [hab hc] at h; simp [SemM.run_pure] at h
    · rw [hsp hc] at h; simp [SemM.run_pure] at h
    · by_cases ha : Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) = .abort
      · rw [hab ha] at h; simp [SemM.run_pure] at h
      by_cases hs : Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) = .spin
      · rw [hsp hs] at h; simp [SemM.run_pure] at h
      rw [hno ha hs] at h
      simp only at h
      obtain ⟨_, x, s4, _, hw, h⟩ := run_bind_ok_inv h
      have tb : HasTicks.tick (HasTicks.bump s2 .env) .env = HasTicks.tick s .env + 1 := by
        rw [FVM.HasTicks.tick_bump_self, tt]
      obtain ⟨q, rfl⟩ := writeOrFail_odd (by simp) hw (by rw [tb]; exact hodd)
      simp only at h
      obtain ⟨_, _, _, _, _, h⟩ := run_bind_ok_inv h
      simp [SemM.run_pure] at h
      exact h.2.1.symm
  | [], h => cases h
  | _ :: _ :: _, h => cases h
theorem putchar_exec {m : Module} {e : EnvFrame} {dc : Decl} {args : List Val} {o : Orc} {s s' : St}
    {l : List Event} {v : Val}
    (h : (Libc.exec {} m .putchar e dc args : M _).run o s = .ret l (.ok (.ret v), s')) :
    Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) ≠ .abort ∧
    Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) ≠ .spin ∧
    (o.env (HasTicks.tick s .env + 1) % 2 = 1 → v = Libc.eof) := by
  change (Libc.execStdio {} .putchar e dc args : M _).run o s = _ at h
  unfold Libc.execStdio at h
  match args, h with
  | [p], h =>
    simp only at h
    obtain ⟨_, b, s1, _, hq, h⟩ := run_bind_ok_inv h
    have t1 : tk s1 = tk s := (k_natArg _ _).run hq
    obtain ⟨_, r, s3, _, ho, h⟩ := run_bind_ok_inv h
    have tt : HasTicks.tick s1 .env = HasTicks.tick s .env := by
      rw [tick_of_tk t1]
    obtain ⟨rfl, hab, hsp, hno⟩ := outEnd_inv ho
    rw [tt] at hab hsp hno
    refine ⟨fun hc => ?_, fun hc => ?_, fun hodd => ?_⟩
    · rw [hab hc] at h; simp [SemM.run_pure] at h
    · rw [hsp hc] at h; simp [SemM.run_pure] at h
    · by_cases ha : Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) = .abort
      · rw [hab ha] at h; simp [SemM.run_pure] at h
      by_cases hs : Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) = .spin
      · rw [hsp hs] at h; simp [SemM.run_pure] at h
      rw [hno ha hs] at h
      simp only at h
      obtain ⟨_, x, s4, _, hw, h⟩ := run_bind_ok_inv h
      have tb : HasTicks.tick (HasTicks.bump s1 .env) .env = HasTicks.tick s .env + 1 := by
        rw [FVM.HasTicks.tick_bump_self, tt]
      obtain ⟨q, rfl⟩ := writeOrFail_odd (by simp) hw (by rw [tb]; exact hodd)
      simp only at h
      obtain ⟨_, _, _, _, _, h⟩ := run_bind_ok_inv h
      simp [SemM.run_pure] at h
      exact h.2.1.symm
  | [], h => cases h
  | _ :: _ :: _, h => cases h
end

theorem machineT_env_ret {m : Module} {o : Orc} {e : EnvFrame} {st st' : List CallFrame}
    {s s' : St} {l : List Event} {v : Val}
    (h : machineT {} m o (.exec (.env e) st, s) = .ret l (.inl (.ret (.ret v) st', s'))) :
    (haveI : Who := Who.main; (envStep {} m e : M StepRes)).run o s =
      .ret l (.ok (.inr (.inl (.ret v))), s') := by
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
    cases x with
    | error err => simp [route, Except.map] at h
    | ok x =>
      rcases x with fr | rr | ⟨c, susp⟩
      · simp [route, Except.map] at h
      · simp [route, Except.map] at h
        obtain ⟨rfl, ⟨rfl, -⟩, rfl⟩ := h
        rfl
      · simp [route, Except.map] at h

/-- **`failStep_effect_stmt`, proved.** -/
theorem failStep_effect : failStep_effect_stmt := by
  intro m o e st s dc l y hf hd hm
  obtain ⟨e', st', s0, dc', l', y', hx, hex, hst, hd', hm', hno⟩ := hf
  cases hx
  rw [hd] at hd'; cases hd'
  rw [hm] at hm'; cases hm'
  refine ⟨fun hb v st1 s1 hy => ?_, fun hb v st1 s1 hy => ?_⟩
  · subst hy
    have hr := machineT_env_ret hm
    letI : Who := Who.main
    obtain ⟨args, s3, l3, s4, t3, hx⟩ := env_ret hex hst hd hb hr
    simp only [LibChoiceOk, hb, postSt] at hno
    have h1 : o.int (HasTicks.tick s .int) = 1 := by
      exact Classical.byContradiction fun hc => hno fun _ => hc
    exact malloc_exec hx (by rw [tick_of_tk t3]; exact h1)
  · subst hy
    have hr := machineT_env_ret hm
    letI : Who := Who.main
    rcases hb with hb | hb
    · obtain ⟨args, s3, l3, s4, t3, hx⟩ := env_ret hex hst hd hb hr
      obtain ⟨ha, hs, hodd⟩ := puts_exec hx
      rw [tick_of_tk t3] at ha hs hodd
      simp only [LibChoiceOk, hb, postSt] at hno
      apply hodd
      exact Classical.byContradiction fun hc => hno ⟨fun _ => ⟨ha, hs⟩, fun _ => by omega⟩
    · obtain ⟨args, s3, l3, s4, t3, hx⟩ := env_ret hex hst hd hb hr
      obtain ⟨ha, hs, hodd⟩ := putchar_exec hx
      rw [tick_of_tk t3] at ha hs hodd
      simp only [LibChoiceOk, hb, postSt] at hno
      apply hodd
      exact Classical.byContradiction fun hc => hno ⟨fun _ => ⟨ha, hs⟩, fun _ => by omega⟩

end Equiv.Whole.LibOkExactEffect
