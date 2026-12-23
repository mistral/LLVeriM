import LLVM2Lean.IR.Sjlj.Hooks
import LLVM2Lean.IR.Sjlj.Progress
import LLVM2Lean.IR.Sem.Exec
import LLVM2Lean.IR.AliasMd.Tiers

/-!
# Non-local jumps: the executable driver

(docs: non-local jumps, "Running and reporting a module that jumps")

The jump twin of `IR/Sem/Exec`: the machine of `semJL` (LLVM's frame semantics with the jump
wrapper and the record hooks' bodies) in the Core's fuelled loop, one configuration step at a time.

* `machineTJ` is the configuration step of `semJL` at fixed oracles; `ExecJ.run` is the Core's
  `Exec.runCall` at `semJL`, from the call the set-up returns, above the start frame with a fresh
  jump state (`rootStackJ`).
* `runPJ` is `ExecJ.run` with the tap reading a summary taken before each step, as `runP` is
  `Exec.run` (`runJ_eq_runPJ`).
* `endOf` and `haltOf` read an end and a halt of the jump machine as the plain machine's: a jump
  that leaves the outer call is undefined (C17 7.13.2.1p2: no activation holds its record), as
  `BadEndJ` says.
* The alias tap's adequacy over the jump machine (`AATap.loopPJ_done`, `AATap.loopPJ_outOfFuel`):
  the exact run of a jumping module counts no violation exactly when the judgement of its run
  (`AAOkFromJ`) holds.

**Adequacy.** A finished run is the reference run of `semJL` at the same oracles (`ExecJ.run_done`,
the Core's `runCall_done`). So what the executable prints for a run of a jumping module that ended
within its fuel is what the jump semantics says, at those oracles.
-/

namespace LLVM2Lean.IR.Sjlj

open LLVM2Lean FVM FVM.TStep LLVM2Lean.IR

/-- The start frame with a fresh jump state: the stack the jump machine starts above. -/
def rootStackJ : List (CallFrame × JmpSt Watch) := rootStack.map (·, {})

/-- One step of the jump machine at fixed oracles: the configuration step of `mstep (semJL cfg m)`
(as `machineT` is `IR.sem`'s). -/
def machineTJ (cfg : SemCfg) (m : Module) (o : Orc) :
    MCfgJ Watch → T Event (MCfgJ Watch ⊕ MEndJ) :=
  haveI : Who := Who.main
  SemM.cstep (mstep (semJL cfg m)) o

/-- The reference run of a set-up computation followed by the jump machine from the call it
returns, above the start frame (as `runSetup` is `IR.sem`'s). -/
def runSetupJ (cfg : SemCfg) (m : Module) (setup : M CallTarget) : M (Ret ⊕ LongJmp) :=
  haveI : Who := Who.main
  setup >>= fun c => runM (semJL cfg m) (.call c rootStackJ)

namespace ExecJ

variable {O : Type}

/-- **The executable run of a jumping module**: `setup` from the initial state, then at most
`fuel` steps of the jump machine (the Core's `Exec.runCall` at `semJL`). -/
def run (cfg : SemCfg) (m : Module) (setup : M CallTarget) (o : Orc)
    (tap : O → MCfgJ Watch → List Event → O) (fuel : Nat) (o₀ : O) :
    Exec.Halt Event (MCfgJ Watch) MEndJ × O :=
  haveI : Who := Who.main
  FVM.Exec.runCall (semJL cfg m) rootStackJ setup o St.init id tap fuel o₀

/-- **A finished executable run is the reference run** of the jump semantics at the same oracles
(`runCall_done`). -/
theorem run_done (cfg : SemCfg) (m : Module) (setup : M CallTarget) (o : Orc)
    (tap : O → MCfgJ Watch → List Event → O) (fuel : Nat) (o₀ o' : O) (out : Array Event)
    (y : MEndJ) (h : run cfg m setup o tap fuel o₀ = (.done out y, o')) :
    (runSetupJ cfg m setup).run o St.init = .ret out.toList y := by
  unfold run at h; unfold runSetupJ
  exact FVM.Exec.runCall_done _ rootStackJ setup o St.init id tap fuel o₀ o' out y h

end ExecJ

/-! ## The run with the tap's summary taken before each step -/

/-- `ExecJ.run` over the Core's `Exec.loop`: the tap `tap` reads the summary `π x` of each
configuration `x`, taken before the configuration's step (the twin of `runP`). -/
def runPJ {O P : Type} (cfg : SemCfg) (m : Module) (setup : M CallTarget) (o : Orc)
    (π : MCfgJ Watch → P) (tap : O → P → List Event → O) (fuel : Nat) (o₀ : O) :
    Exec.Halt Event (MCfgJ Watch) MEndJ × O :=
  match setup.run o St.init with
  | .ret l (.ok c, s) =>
    FVM.Exec.loop (machineTJ cfg m o) π tap fuel l.toArray o₀ (.call c rootStackJ, s)
  | .ret l (.error e, s) => (.done l.toArray (.error e, s), o₀)
  | .div _ => (.stuck #[], o₀)

/-- The Core's loop with the summary `id` and an observer that reads `π x` is the loop with the
summary `π`. -/
theorem loop_id_eq_loop {X Y E O P : Type} (step : X → FVM.T E (X ⊕ Y)) (π : X → P)
    (tap : O → P → List E → O) :
    ∀ (n : Nat) (acc : Array E) (o : O) (x : X),
      FVM.Exec.loop step id (fun o x l => tap o (π x) l) n acc o x =
        FVM.Exec.loop step π tap n acc o x
  | 0, _, _, _ => rfl
  | n + 1, acc, o, x => by
    simp only [FVM.Exec.loop]
    cases step x with
    | div => rfl
    | ret l r =>
      cases r with
      | inl x' => exact loop_id_eq_loop step π tap n _ _ x'
      | inr y => rfl

/-- **`runPJ` is `ExecJ.run`** with the tap reading the summary, so a finished `runPJ` is the
reference run (`ExecJ.run_done`). -/
theorem runJ_eq_runPJ {O P : Type} (cfg : SemCfg) (m : Module) (setup : M CallTarget) (o : Orc)
    (π : MCfgJ Watch → P) (tap : O → P → List Event → O) (fuel : Nat) (o₀ : O) :
    ExecJ.run cfg m setup o (fun t x l => tap t (π x) l) fuel o₀ =
      runPJ cfg m setup o π tap fuel o₀ := by
  unfold ExecJ.run FVM.Exec.runCall runPJ
  cases setup.run o St.init with
  | div => rfl
  | ret l p =>
    obtain ⟨r, s⟩ := p
    cases r with
    | ok c => exact loop_id_eq_loop (machineTJ cfg m o) π tap fuel _ _ _
    | error => rfl

/-! ## The ends of a run -/

/-- Why a jump that left the outer call is undefined. -/
def escapeMessage : String :=
  "longjmp: no live activation holds a record on this jmp_buf (C17 7.13.2.1p2)"

/-- **An end of the jump machine as one of the plain machine**: a result stays; a jump that left
the outer call is UB (`BadEndJ`). -/
def endOf : MEndJ → MEnd
  | (.ok (.inl r), s) => (.ok r, s)
  | (.ok (.inr _), s) => (.error (.ub escapeMessage), s)
  | (.error e, s) => (.error e, s)

/-- **A halt of the jump machine as one of the plain machine**: a finished run's end read by
`endOf`, a cut run's last configuration by `cfgProj`, the events unchanged. -/
def haltOf : Exec.Halt Event (MCfgJ Watch) MEndJ → Exec.Halt Event MCfg MEnd
  | .done evs y => .done evs (endOf y)
  | .outOfFuel evs x => .outOfFuel evs (cfgProj x)
  | .stuck evs => .stuck evs

/-! ## The alias judgement of a run

The adequacy of the exact run's alias tap (`AATap.loopP_done`, `AATap.loopP_outOfFuel`), restated
over the jump machine: the tap reads each configuration through `cfgProj`, as `AAReachJ` does. -/

/-- The event step of `semJL` is the jump machine's configuration step (as
`machineStep_eq_toTStep` is `IR.sem`'s). -/
theorem machineStep_eq_toTStepJ (cfg : SemCfg) (m : Module) (o : Orc) :
    haveI : Who := Who.main
    SemM.machineStep (semJL cfg m) o = toTStep (machineTJ cfg m o) :=
  (congrArg toTStep (SemM.cstep_mstep_at _ o)).symm

section Judge
variable [Who] {W : Type} {cfg : SemCfg} {m : Module} {b : Bodies Mem W} {T : AATable} {o : Orc}

/-- A reachable pair is the start, or is reached from the start's first step. -/
theorem AAReachJ.head {x₀ x : MCfgJ W} {h₀ h : AAState} (hr : AAReachJ cfg m b T o x₀ h₀ x h) :
    (x = x₀ ∧ h = h₀) ∨ ∃ es x₁, SemM.machineStep (semJ cfg m b) o x₀ = (es, .inl x₁) ∧
      AAReachJ cfg m b T o x₁ (h₀.step T (AARec.of T m o (cfgProj x₀))) x h := by
  induction hr with
  | start => exact .inl ⟨rfl, rfl⟩
  | step _ hs ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨es₁, x₁, h₁, hr₁⟩
    · exact .inr ⟨_, _, hs, .start⟩
    · exact .inr ⟨es₁, x₁, h₁, hr₁.step hs⟩

/-- **Every reachable pair reaches the halting one**: the machine is a function, so a pair reached
before the run ends lies on the run's only path to its end. -/
theorem AAReachJ.toHalt {x₀ x y : MCfgJ W} {h₀ h k : AAState} {es : List Event} {r : MEndJ}
    (hx : AAReachJ cfg m b T o x₀ h₀ x h)
    (hs : SemM.machineStep (semJ cfg m b) o x = (es, .inr r))
    (hy : AAReachJ cfg m b T o x₀ h₀ y k) : AAReachJ cfg m b T o y k x h := by
  induction hy with
  | start => exact hx
  | step _ hst ih =>
    rcases ih.head with ⟨rfl, -⟩ | ⟨es₁, x₁, h₁, hr₁⟩
    · rw [hs] at hst; simp at hst
    · rw [hst] at h₁
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h₁
      obtain ⟨-, rfl⟩ := h₁
      exact hr₁

/-- Along a path the violations only grow (`AAState.viol_step`). -/
theorem AAReachJ.viol_grow {y x : MCfgJ W} {k h : AAState} (hr : AAReachJ cfg m b T o y k x h) :
    ∃ vs, h.viol = k.viol ++ vs := by
  induction hr with
  | start => exact ⟨[], by simp⟩
  | step _ _ ih =>
    obtain ⟨vs, hv⟩ := ih
    obtain ⟨ws, hw⟩ := AAState.viol_step T _ (AARec.of T m o (cfgProj _))
    exact ⟨vs ++ ws, by rw [hw, hv, List.append_assoc]⟩

/-- **The judgement of a run, from its end** (`AAOkFrom.of_halt` over the jump machine): a
reachable pair whose configuration ends the run, without violations, decides the run. -/
theorem AAOkFromJ.of_halt {x₀ x : MCfgJ W} {h₀ h : AAState} {es : List Event} {r : MEndJ}
    (hr : AAReachJ cfg m b T o x₀ h₀ x h)
    (hs : SemM.machineStep (semJ cfg m b) o x = (es, .inr r)) (hv : h.viol = []) :
    AAOkFromJ cfg m b T o x₀ h₀ := fun y k hy => by
  obtain ⟨vs, hg⟩ := (hr.toHalt hs hy).viol_grow
  rw [hv] at hg
  exact (List.append_eq_nil_iff.mp hg.symm).1

/-- **A violation refutes the judgement of the run**: a reachable pair whose state has one. -/
theorem not_aaOkFromJ_of_reach {x₀ x : MCfgJ W} {h₀ h : AAState}
    (hr : AAReachJ cfg m b T o x₀ h₀ x h) (hv : h.viol ≠ []) : ¬ AAOkFromJ cfg m b T o x₀ h₀ :=
  fun hok => hv (hok x h hr)

end Judge

section Run
variable [Who] {cfg : SemCfg} {m : Module} {T : AATable} {o : Orc} {x₀ : MCfgJ Watch}
  {h₀ : AAState}
  {P O : Type} (f : MCfgJ Watch → FVM.T Event (MCfgJ Watch ⊕ MEndJ))
  (hf : ∀ x, toTStep f x = SemM.machineStep (semJ cfg m (bodies m)) o x)
  (π : MCfgJ Watch → P) (proj : P → AAStep)
  (hπ : ∀ x, (proj (π x)).record = AARec.of T m o (cfgProj x))
  (tap : O → P → List Event → O) (get : O → AATap)
  (htap : ∀ a p l, get (tap a p l) = (get a).push T (proj p) l)
include hf hπ htap

/-- **A finished run** of the jump machine: its last configuration is reachable, its step ends the
run, and the tap's completed state stands for the judgement's state there
(`AATap.loopP_done_reach`). -/
theorem AATap.loopPJ_done_reach :
    ∀ (n : Nat) (acc : Array Event) (a : O) (x : MCfgJ Watch) (h : AAState),
      AAReachJ cfg m (bodies m) T o x₀ h₀ x h → ((get a).settle T).judge.Rep h →
      ∀ out y a', Exec.loop f π tap n acc a x = (.done out y, a') →
      ∃ x' h', AAReachJ cfg m (bodies m) T o x₀ h₀ x' h' ∧
        (∃ es r, SemM.machineStep (semJ cfg m (bodies m)) o x' = (es, .inr r)) ∧
        (get a').cur.judge.Rep h'
  | 0, _, _, _, _, _, _, _, _, _, hl => by simp [Exec.loop] at hl
  | n + 1, acc, a, x, h, hr, hj, out, y, a', hl => by
    simp only [Exec.loop] at hl
    cases hfx : f x with
    | div => rw [hfx] at hl; simp at hl
    | ret l r =>
      rw [hfx] at hl
      have hst : SemM.machineStep (semJ cfg m (bodies m)) o x = (l, r) := by
        rw [← hf x]; simp [toTStep, hfx]
      cases r with
      | inl x' =>
        refine AATap.loopPJ_done_reach n _ (tap a (π x) l) x' _ (hr.step hst) ?_ out y a' hl
        rw [htap, AATap.push_settle_judge, hπ]
        exact hj.fold _
      | inr y' =>
        simp only [Prod.mk.injEq] at hl
        obtain ⟨-, rfl⟩ := hl
        refine ⟨x, h, hr, ⟨l, y', hst⟩, ?_⟩
        rw [htap, AATap.push_cur]
        exact hj

/-- **The tap's adequacy on a finished run of the jump machine** (`AATap.loopP_done`): it counts no
violation exactly when the judgement of the run holds. -/
theorem AATap.loopPJ_done (n : Nat) (acc : Array Event) (a : O)
    (h0 : ((get a).settle T).judge.Rep h₀) {out : Array Event} {y : MEndJ} {a' : O}
    (hl : Exec.loop f π tap n acc a x₀ = (.done out y, a')) :
    (get a').cur.judge.violCount = 0 ↔ AAOkFromJ cfg m (bodies m) T o x₀ h₀ := by
  obtain ⟨x', h', hr, ⟨es, r, hs⟩, hj⟩ :=
    AATap.loopPJ_done_reach f hf π proj hπ tap get htap n acc a x₀ h₀ .start h0 out y a' hl
  rw [hj.2, List.length_eq_zero_iff]
  exact ⟨fun hv => AAOkFromJ.of_halt hr hs hv, fun hok => hok x' h' hr⟩

/-- **A run of the jump machine cut by its fuel** (`AATap.loopP_outOfFuel_reach`): its last
configuration is reachable and the tap's state, the pending step folded, stands for the judgement's
state there. -/
theorem AATap.loopPJ_outOfFuel_reach :
    ∀ (n : Nat) (acc : Array Event) (a : O) (x : MCfgJ Watch) (h : AAState),
      AAReachJ cfg m (bodies m) T o x₀ h₀ x h → ((get a).settle T).judge.Rep h →
      ∀ out xe a', Exec.loop f π tap n acc a x = (.outOfFuel out xe, a') →
      ∃ h', AAReachJ cfg m (bodies m) T o x₀ h₀ xe h' ∧ ((get a').settle T).judge.Rep h'
  | 0, _, a, x, h, hr, hj, out, xe, a', hl => by
    simp only [Exec.loop, Prod.mk.injEq, Exec.Halt.outOfFuel.injEq] at hl
    obtain ⟨⟨-, rfl⟩, rfl⟩ := hl
    exact ⟨h, hr, hj⟩
  | n + 1, acc, a, x, h, hr, hj, out, xe, a', hl => by
    simp only [Exec.loop] at hl
    cases hfx : f x with
    | div => rw [hfx] at hl; simp at hl
    | ret l r =>
      rw [hfx] at hl
      have hst : SemM.machineStep (semJ cfg m (bodies m)) o x = (l, r) := by
        rw [← hf x]; simp [toTStep, hfx]
      cases r with
      | inl x' =>
        refine AATap.loopPJ_outOfFuel_reach n _ (tap a (π x) l) x' _ (hr.step hst) ?_ out xe a'
          hl
        rw [htap, AATap.push_settle_judge, hπ]
        exact hj.fold _
      | inr y' => simp at hl

/-- **A violation counted on a run of the jump machine cut by its fuel refutes the judgement of the
run** (`AATap.loopP_outOfFuel`). -/
theorem AATap.loopPJ_outOfFuel (n : Nat) (acc : Array Event) (a : O)
    (h0 : ((get a).settle T).judge.Rep h₀) {out : Array Event} {xe : MCfgJ Watch} {a' : O}
    (hl : Exec.loop f π tap n acc a x₀ = (.outOfFuel out xe, a'))
    (hv : ((get a').settle T).judge.violCount ≠ 0) : ¬ AAOkFromJ cfg m (bodies m) T o x₀ h₀ := by
  obtain ⟨h', hr, hj⟩ :=
    AATap.loopPJ_outOfFuel_reach f hf π proj hπ tap get htap n acc a x₀ h₀ .start h0 out xe a' hl
  refine not_aaOkFromJ_of_reach hr fun he => hv ?_
  rw [hj.2, he]; rfl

end Run

end LLVM2Lean.IR.Sjlj
