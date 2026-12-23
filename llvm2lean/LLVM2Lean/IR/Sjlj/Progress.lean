import LLVM2Lean.IR.Sjlj.Hooks
import LLVM2Lean.FrameWrap.StepConj
import LLVM2Lean.IR.Progress.AliasMd

/-!
# Non-local jumps: the safety claims over the jump machine

The safety claims of `IR/Progress` (`SafeCallAt`; the published claim `SafeCall`, with exact
`noalias` and the alias metadata's judgement; `SafeCallWithinAt` and `SafeCallWithin`, within a
stack budget) restated over the machine of `semJ` (docs: termination and progress, "The safety
claims"). Each definition that names the machine is copied, with every predicate of `IR/Progress`
and of the alias judgement read through `cfgProj`, which drops the frames' jump states: the
helpers (`progAt`, `mpAt`, `wrAt`, `wrInfAt`, `loopAtR`, `AARec.of`) are reused unchanged. A jump
that leaves the outer call is a bad end (`BadEndJ`): no activation holds its record, and C17
7.13.2.1p2 makes it undefined.

**LLVM's claims are at LLVM's bodies.** Each copied definition takes the record hooks' bodies `b`
as a parameter, as `semJ` does; at other bodies (a landing that never poisons, say) a claim says
nothing about LLVM. The claims a proof about a module states are the forms at `bodies m`, the
bodies of `IR/Sjlj/Hooks.lean`: `SafeCallAtJL`, `SafeCallJL`, `SafeCallWithinAtJL` and
`SafeCallWithinJL`, each the claim without jumps in a module that declares no primitive
(`safeCallJL_iff` and the like).

The definitions are copied rather than generalised over the machine, so that no requirer of
`IR/Progress` changes. The copies cannot drift: in a module that declares no jump primitive, each
claim with jumps is the claim without (`safeCallAtJ_iff`, `safeCallJ_iff`, `safeCallWithinAtJ_iff`,
`safeCallWithinJ_iff`). The proofs go through the step: the jump machine's event step simulates
`IR.sem`'s (`FrameWrap.machineStep_withJump_noPrim`), and every part of a claim, the violations on
infinite runs included, is transported along it (`FrameWrap.StepConj`).
-/

namespace LLVM2Lean.IR.Sjlj

open LLVM2Lean FVM FVM.TStep FrameWrap

variable {W : Type}

/-- A configuration of the jump machine, at the real heap (as `MCfg`). -/
abbrev MCfgJ (W : Type) := MState CallTarget (CallFrame × JmpSt W) (Ret ⊕ LongJmp) × St

/-- An end of the jump machine. -/
abbrev MEndJ := Except Outcome (Ret ⊕ LongJmp) × St

/-- **A configuration of the jump machine read as one of the plain machine**: the frames without
their jump states. A jump in flight reads as a unit return: no predicate of `IR/Progress` reads a
`ret` state's result (they read the frames and the call), and the alias judgement's step record
(`AAWrites.of`) reads only that it is a normal return, which writes nothing unless the pending
call has a `dead_on_*` argument. The bytes the landing poisons are therefore not among the writes
the alias judgement sees at that step. -/
def cfgProj : MCfgJ W → MCfg
  | (.call c st, s) => (.call c (st.map Prod.fst), s)
  | (.exec fr st, s) => (.exec fr.1 (st.map Prod.fst), s)
  | (.ret r st, s) => (.ret (r.elim id fun _ => .ret .unit) (st.map Prod.fst), s)

/-- The depth of the jump machine: its frames. -/
abbrev cfgDepthJ (x : MCfgJ W) : Nat := x.1.depth

/-- A configuration of the plain machine in the jump machine: fresh jump states. -/
abbrev liftJ : MCfg → MCfgJ W := liftCfg ({} : JmpSt W)

@[simp] theorem cfgProj_liftJ (x : MCfg) : cfgProj (liftJ (W := W) x) = x := by
  obtain ⟨s, σ₀⟩ := x
  cases s <;> simp [cfgProj, liftJ, liftCfg, liftMS, List.map_map, Function.comp_def]

@[simp] theorem cfgDepthJ_liftJ (x : MCfg) : cfgDepthJ (liftJ (W := W) x) = cfgDepth x := by
  obtain ⟨s, σ₀⟩ := x
  cases s <;> simp [cfgDepthJ, cfgDepth, liftJ, liftCfg, liftMS, MState.depth]

theorem liftJ_call (c : CallTarget) (s₀ : St) :
    liftJ (W := W) (.call c [], s₀) = (.call c [], s₀) := rfl

/-- The bad ends of the jump machine: a bad outcome (`Outcome.isBad`), or a jump that escapes the
outer call (no activation holds its record: C17 7.13.2.1p2, undefined). -/
def BadEndJ : Except Outcome (Ret ⊕ LongJmp) → Prop
  | .error e => e.isBad = true
  | .ok (.inr _) => True
  | .ok (.inl _) => False

/-- `MEnd.Leaves` on the jump machine's ends: `exit` and the traps. -/
def MEndJ.Leaves : MEndJ → Prop
  | (.error e, _) => e.leaves = true
  | (.ok _, _) => False

section
variable [Who]

/-! ## The violations and the claims, over the jump machine

Copies of `IR/Progress/Violation.lean`'s `MPViol`, `LoopMPViol`, `MPInfViol`, `WillRetViol`,
`HasUB`, `HaltsBad` and `SafeCallAt`, of `IR/Progress/Budget.lean`'s `HaltsOverflow` and
`SafeCallWithinAt`, of `IR/AliasMd/Judge.lean`'s `AAReach`, `AAOkFrom` and `AAOkAt`, and of the
claims `SafeCallStrip`, `SafeCall`, `SafeCallWithinStrip` and `SafeCallWithin`. -/

/-- `MPViol` over the jump machine. -/
def MPViolJ (cfg : SemCfg) (m : Module) (b : Bodies Mem W) (o : Orc) (rd : Excuse)
    (x₀ : MCfgJ W) : Prop :=
  (SemM.machineStep (semJ cfg m b) o).ActQuietDiv cfgDepthJ (fun x => progAt rd m (cfgProj x) = true)
    (fun k x => mpAt m k (cfgProj x) = true) (fun k x => mpAt m k (cfgProj x) = false) rd x₀

/-- `LoopMPViol` over the jump machine. -/
def LoopMPViolJ (cfg : SemCfg) (m : Module) (b : Bodies Mem W) (o : Orc) (rd : Excuse)
    (x₀ : MCfgJ W) : Prop :=
  ∃ h k t x, (SemM.machineStep (semJ cfg m b) o).Star x₀ t x ∧ k ≤ cfgDepthJ x ∧
    SilentIn (SemM.machineStep (semJ cfg m b) o) cfgDepthJ k
      (fun y => loopAtR rd m h k (cfgProj y) = true ∧ progAt rd m (cfgProj y) = false) x ∧
    ¬ (SemM.machineStep (semJ cfg m b) o).Excused cfgDepthJ
      (fun k x => mpAt m k (cfgProj x) = false) rd k x

/-- `MPInfViol` over the jump machine. -/
def MPInfViolJ (cfg : SemCfg) (m : Module) (b : Bodies Mem W) (o : Orc) (x₀ : MCfgJ W) : Prop :=
  (SemM.machineStep (semJ cfg m b) o).ActQuietDiv cfgDepthJ
    (fun x => progAt .transitive m (cfgProj x) = true)
    (fun k x => mpAt m k (cfgProj x) = true ∧ wrInfAt m k (cfgProj x) = true)
    (fun k x => mpAt m k (cfgProj x) = false) .direct x₀

/-- `WillRetViol` over the jump machine. A jump that passes an activation pops it, as an unwind
does, and ends its `willreturn` obligation as an unwind ends it; leaving a pending call that is both
`nounwind` and `willreturn` is UB instead, raised by LLVM's bodies (`endPending`, through `pass` and
`land`) before the activation is popped, so this definition needs no change for it. Bodies that do
not raise it make the claim weaker than LLVM's. -/
def WillRetViolJ (cfg : SemCfg) (m : Module) (b : Bodies Mem W) (o : Orc) (x₀ : MCfgJ W) : Prop :=
  (SemM.machineStep (semJ cfg m b) o).ActNoReturn cfgDepthJ (fun k x => wrAt m k (cfgProj x) = true)
    MEndJ.Leaves x₀

/-- `HasUB` over the jump machine. -/
def HasUBJ (cfg : SemCfg) (m : Module) (b : Bodies Mem W) (o : Orc) (rd : Excuse)
    (x₀ : MCfgJ W) : Prop :=
  (∃ t why s, (SemM.machineStep (semJ cfg m b) o).Halts x₀ t (.error (.ub why), s)) ∨
    MPViolJ cfg m b o rd x₀ ∨ LoopMPViolJ cfg m b o rd x₀ ∨ WillRetViolJ cfg m b o x₀ ∨
    MPInfViolJ cfg m b o x₀

/-- `HaltsBad` over the jump machine: a bad outcome, or a jump that escapes the call. -/
def HaltsBadJ (cfg : SemCfg) (m : Module) (b : Bodies Mem W) (o : Orc) (x₀ : MCfgJ W) : Prop :=
  ∃ t e s, (SemM.machineStep (semJ cfg m b) o).Halts x₀ t (e, s) ∧ BadEndJ e

/-- **A call is safe with non-local jumps** (`SafeCallAt` over `semJ`'s machine): at every oracle,
no UB (immediate, `mustprogress`, `willreturn`), no bad outcome, and no jump that escapes the
call. -/
def SafeCallAtJ (cfg : SemCfg) (m : Module) (b : Bodies Mem W) (c : CallTarget) (s₀ : St) : Prop :=
  ∀ o, ¬ HasUBJ cfg m b o .direct (.call c [], s₀) ∧ ¬ HaltsBadJ cfg m b o (.call c [], s₀)

/-- `HaltsOverflow` over the jump machine: a run that ends in a stack overflow. -/
def HaltsOverflowJ (cfg : SemCfg) (m : Module) (b : Bodies Mem W) (o : Orc) (x₀ : MCfgJ W) :
    Prop :=
  ∃ t s, (SemM.machineStep (semJ cfg m b) o).Halts x₀ t (.error .stackOverflow, s)

/-- `SafeCallWithinAt` over the jump machine: safe under the budget `n`, and never a stack
overflow. -/
def SafeCallWithinAtJ (cfg : SemCfg) (n : Nat) (m : Module) (b : Bodies Mem W) (c : CallTarget)
    (s₀ : St) : Prop :=
  SafeCallAtJ (cfg.withBudget (some n)) m b c s₀ ∧
    ∀ o, ¬ HaltsOverflowJ (cfg.withBudget (some n)) m b o (.call c [], s₀)

/-- `AAReach` over the jump machine: the states a run reaches with the alias judgement's history,
each step's record read off the plain configuration. -/
inductive AAReachJ (cfg : SemCfg) (m : Module) (b : Bodies Mem W) (T : AATable) (o : Orc)
    (x₀ : MCfgJ W) (h₀ : AAState) : MCfgJ W → AAState → Prop where
  | start : AAReachJ cfg m b T o x₀ h₀ x₀ h₀
  | step {x : MCfgJ W} {h : AAState} {es : List Event} {x' : MCfgJ W} :
      AAReachJ cfg m b T o x₀ h₀ x h → SemM.machineStep (semJ cfg m b) o x = (es, .inl x') →
      AAReachJ cfg m b T o x₀ h₀ x' (h.step T (AARec.of T m o (cfgProj x)))

/-- `AAOkFrom` over the jump machine. -/
def AAOkFromJ (cfg : SemCfg) (m : Module) (b : Bodies Mem W) (T : AATable) (o : Orc)
    (x₀ : MCfgJ W) (h₀ : AAState) : Prop :=
  ∀ x h, AAReachJ cfg m b T o x₀ h₀ x h → h.viol = []

/-- `AAOkAt` over the jump machine: the alias judgement of the call. -/
def AAOkAtJ (cfg : SemCfg) (m : Module) (b : Bodies Mem W) (T : AATable) (c : CallTarget)
    (s₀ : St) (sh₀ : AAState) : Prop :=
  ∀ o, AAOkFromJ cfg m b T o (.call c [], s₀) sh₀

/-- `SafeCallStrip` with non-local jumps: the claim at the default configuration, exact `noalias`
included. -/
abbrev SafeCallStripJ (m : Module) (b : Bodies Mem W) (c : CallTarget) (s₀ : St) : Prop :=
  SafeCallAtJ SemCfg.exact m b c s₀

/-- **The safety claim with non-local jumps** (`SafeCall` over `semJ`'s machine): `SafeCallStripJ`,
and the alias judgement of table `T` holds of the call, from the history `sh₀`. -/
def SafeCallJ (m : Module) (b : Bodies Mem W) (T : AATable) (c : CallTarget) (s₀ : St)
    (sh₀ : AAState := {}) : Prop :=
  SafeCallStripJ m b c s₀ ∧ AAOkAtJ SemCfg.exact m b T c s₀ sh₀

/-- `SafeCallWithinStrip` with non-local jumps. -/
abbrev SafeCallWithinStripJ (n : Nat) (m : Module) (b : Bodies Mem W) (c : CallTarget) (s₀ : St) :
    Prop :=
  SafeCallWithinAtJ SemCfg.exact n m b c s₀

/-- `SafeCallWithin` with non-local jumps: `SafeCallWithinStripJ` and the alias judgement under the
budget. -/
def SafeCallWithinJ (n : Nat) (m : Module) (b : Bodies Mem W) (T : AATable) (c : CallTarget)
    (s₀ : St) (sh₀ : AAState := {}) : Prop :=
  SafeCallWithinStripJ n m b c s₀ ∧ AAOkAtJ (SemCfg.exact.withBudget (some n)) m b T c s₀ sh₀

/-! ## Transparency of the claims -/

variable {cfg : SemCfg} {m : Module} (b : Bodies Mem W)

/-- In a module that declares no jump primitive, the jump machine's event step simulates
`IR.sem`'s through `liftJ`. -/
theorem stepConjJ (hm : m.usesJumps = false) (o : Orc) :
    StepConj (SemM.machineStep (sem cfg m) o) (SemM.machineStep (semJ cfg m b) o) liftJ
      (liftEnd (J := LongJmp)) := by
  rw [semJ_of_usesJumps cfg hm b]
  exact machineStep_withJump_noPrim _ _ (hooks_prim_none cfg hm b) (hooks_pre_fresh cfg m b) o

omit [Who] in
theorem silentIn_iff {E S S' R R' : Type} {st : TStep E S R} {st' : TStep E S' R'} {φ : S → S'}
    {ψ : R → R'} (hc : StepConj st st' φ ψ) {dep : S → Nat} {dep' : S' → Nat}
    (hd : ∀ s, dep' (φ s) = dep s) {P : S → Prop} {P' : S' → Prop} (hP : ∀ y, P' (φ y) ↔ P y)
    {k : Nat} {x : S} : SilentIn st' dep' k P' (φ x) ↔ SilentIn st dep k P x := by
  constructor
  · rintro ⟨hs, hq⟩
    exact ⟨hc.silentAbove_inv hd hs, fun t y hy => (hP y).1 (hq t (φ y) (hc.star hy))⟩
  · rintro ⟨hs, hq⟩
    refine ⟨hc.silentAbove hd hs, fun t y' hy' => ?_⟩
    obtain ⟨y, rfl, hy⟩ := hc.star_inv hy'
    exact (hP y).2 (hq t y hy)

variable (hm : m.usesJumps = false) (o : Orc)
include hm

theorem mpViolJ_iff {rd : Excuse} {x₀ : MCfg} :
    MPViolJ cfg m b o rd (liftJ x₀) ↔ MPViol cfg m o rd x₀ :=
  (stepConjJ b hm o).actQuietDiv_iff cfgDepthJ_liftJ (by simp) (by simp) (by simp)

theorem mpInfViolJ_iff {x₀ : MCfg} : MPInfViolJ cfg m b o (liftJ x₀) ↔ MPInfViol cfg m o x₀ :=
  (stepConjJ b hm o).actQuietDiv_iff cfgDepthJ_liftJ (by simp) (by simp) (by simp)

theorem willRetViolJ_iff {x₀ : MCfg} : WillRetViolJ cfg m b o (liftJ x₀) ↔ WillRetViol cfg m o x₀ :=
  (stepConjJ b hm o).actNoReturn_iff cfgDepthJ_liftJ (by simp)
    (fun r => by rcases r with ⟨_ | _, _⟩ <;> rfl)

theorem loopMPViolJ_iff {rd : Excuse} {x₀ : MCfg} :
    LoopMPViolJ cfg m b o rd (liftJ x₀) ↔ LoopMPViol cfg m o rd x₀ := by
  have hc := stepConjJ b hm o (cfg := cfg)
  constructor
  · rintro ⟨h, k, t, x', hs, hk, hsi, hne⟩
    obtain ⟨x, rfl, hs₀⟩ := hc.star_inv hs
    rw [cfgDepthJ_liftJ] at hk
    exact ⟨h, k, t, x, hs₀, hk, (silentIn_iff hc cfgDepthJ_liftJ (by simp)).1 hsi,
      fun h' => hne ((hc.excused_iff cfgDepthJ_liftJ (by simp)).2 h')⟩
  · rintro ⟨h, k, t, x, hs, hk, hsi, hne⟩
    refine ⟨h, k, t, liftJ x, hc.star hs, by rw [cfgDepthJ_liftJ]; exact hk,
      (silentIn_iff hc cfgDepthJ_liftJ (by simp)).2 hsi,
      fun h' => hne ((hc.excused_iff cfgDepthJ_liftJ (by simp)).1 h')⟩

/-- A run of the jump machine from a lifted configuration ends with an error exactly when the plain
run does, with the same trace, error and state. -/
theorem haltsJ_error_iff {x₀ : MCfg} {t : List Event} {e : Outcome} {s : St} :
    (SemM.machineStep (semJ cfg m b) o).Halts (liftJ x₀) t (.error e, s) ↔
      (SemM.machineStep (sem cfg m) o).Halts x₀ t (.error e, s) := by
  have hc := stepConjJ b hm o (cfg := cfg)
  constructor
  · intro hh
    obtain ⟨⟨e₀, s'⟩, he, hh₀⟩ := hc.halts_inv hh
    rcases e₀ with e₀ | r <;> simp [liftEnd, Except.map] at he
    obtain ⟨rfl, rfl⟩ := he
    exact hh₀
  · intro hh
    exact hc.halts hh

theorem hasUBJ_iff {rd : Excuse} {x₀ : MCfg} :
    HasUBJ cfg m b o rd (liftJ x₀) ↔ HasUB cfg m o rd x₀ := by
  refine or_congr ?_ (or_congr (mpViolJ_iff b hm o) (or_congr (loopMPViolJ_iff b hm o)
    (or_congr (willRetViolJ_iff b hm o) (mpInfViolJ_iff b hm o))))
  simp only [haltsJ_error_iff b hm o]

theorem haltsBadJ_iff {x₀ : MCfg} : HaltsBadJ cfg m b o (liftJ x₀) ↔ HaltsBad cfg m o x₀ := by
  have hc := stepConjJ b hm o (cfg := cfg)
  constructor
  · rintro ⟨t, e, s, hh, hbad⟩
    obtain ⟨⟨e₀, s₀⟩, he, hh₀⟩ := hc.halts_inv hh
    simp only [liftEnd, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rcases e₀ with e₀ | r
    · exact ⟨t, e₀, _, hh₀, hbad⟩
    · exact (hbad : False).elim
  · rintro ⟨t, e, s, hh, hbad⟩
    exact ⟨t, .error e, s, hc.halts hh, hbad⟩

theorem haltsOverflowJ_iff {x₀ : MCfg} :
    HaltsOverflowJ cfg m b o (liftJ x₀) ↔ HaltsOverflow cfg m o x₀ := by
  simp only [HaltsOverflowJ, HaltsOverflow, haltsJ_error_iff b hm o]

/-- The states the jump machine reaches from a lifted configuration, with the alias judgement's
history, are the lifts of those the plain machine reaches, with the same history. -/
theorem aaReachJ_iff {T : AATable} {x₀ : MCfg} {h₀ : AAState} {y : MCfgJ W} {h : AAState} :
    AAReachJ cfg m b T o (liftJ x₀) h₀ y h ↔ ∃ x, y = liftJ x ∧ AAReach cfg m T o x₀ h₀ x h := by
  have hc := stepConjJ b hm o (cfg := cfg)
  constructor
  · intro hr
    induction hr with
    | start => exact ⟨x₀, rfl, .start⟩
    | step _ hs ih =>
      obtain ⟨x, rfl, hx⟩ := ih
      obtain ⟨x₁, rfl, hs₀⟩ := hc.inl_inv hs
      exact ⟨x₁, rfl, by rw [cfgProj_liftJ]; exact .step hx hs₀⟩
  · rintro ⟨x, rfl, hr⟩
    induction hr with
    | start => exact .start
    | step _ hs ih =>
      have h' := AAReachJ.step ih (hc.inl hs)
      rwa [cfgProj_liftJ] at h'

theorem aaOkFromJ_iff {T : AATable} {x₀ : MCfg} {h₀ : AAState} :
    AAOkFromJ cfg m b T o (liftJ x₀) h₀ ↔ AAOkFrom cfg m T o x₀ h₀ := by
  constructor
  · intro hJ x h hr
    exact hJ _ _ ((aaReachJ_iff b hm o).2 ⟨x, rfl, hr⟩)
  · intro hP y h hr
    obtain ⟨x, rfl, hx⟩ := (aaReachJ_iff b hm o).1 hr
    exact hP x h hx

end

section
variable [Who] {m : Module} (b : Bodies Mem W) (hm : m.usesJumps = false)
include hm

/-- **The claim with jumps is the claim without, in a module that declares no jump primitive**:
every part of `SafeCallAt` (the immediate UB, the `mustprogress` and `willreturn` violations on
infinite runs, the bad ends) holds of the jump machine exactly when it holds of `IR.sem`'s. -/
theorem safeCallAtJ_iff {cfg : SemCfg} (c : CallTarget) (s₀ : St) :
    SafeCallAtJ cfg m b c s₀ ↔ SafeCallAt cfg m c s₀ := by
  refine forall_congr' fun o => ?_
  rw [← liftJ_call c s₀]
  exact and_congr (not_congr (hasUBJ_iff b hm o)) (not_congr (haltsBadJ_iff b hm o))

/-- The alias judgement with jumps is the judgement without, in a module that declares no jump
primitive. -/
theorem aaOkAtJ_iff {cfg : SemCfg} {T : AATable} (c : CallTarget) (s₀ : St) (sh₀ : AAState) :
    AAOkAtJ cfg m b T c s₀ sh₀ ↔ AAOkAt cfg m T c s₀ sh₀ := by
  refine forall_congr' fun o => ?_
  rw [AAOkFromJ, ← liftJ_call c s₀]
  exact aaOkFromJ_iff b hm o

/-- **The published claim with jumps is `SafeCall`**, in a module that declares no jump
primitive. -/
theorem safeCallJ_iff {T : AATable} (c : CallTarget) (s₀ : St) (sh₀ : AAState) :
    SafeCallJ m b T c s₀ sh₀ ↔ SafeCall m T c s₀ sh₀ :=
  and_congr (safeCallAtJ_iff b hm c s₀) (aaOkAtJ_iff b hm c s₀ sh₀)

/-- The claim within a budget, with jumps, is `SafeCallWithinAt`, in a module that declares no
jump primitive. -/
theorem safeCallWithinAtJ_iff {cfg : SemCfg} (n : Nat) (c : CallTarget) (s₀ : St) :
    SafeCallWithinAtJ cfg n m b c s₀ ↔ SafeCallWithinAt cfg n m c s₀ := by
  refine and_congr (safeCallAtJ_iff b hm c s₀) (forall_congr' fun o => not_congr ?_)
  rw [← liftJ_call c s₀]
  exact haltsOverflowJ_iff b hm o

/-- `SafeCallWithin` with jumps is `SafeCallWithin`, in a module that declares no jump primitive. -/
theorem safeCallWithinJ_iff {T : AATable} (n : Nat) (c : CallTarget) (s₀ : St) (sh₀ : AAState) :
    SafeCallWithinJ n m b T c s₀ sh₀ ↔ SafeCallWithin n m T c s₀ sh₀ :=
  and_congr (safeCallWithinAtJ_iff b hm n c s₀) (aaOkAtJ_iff b hm c s₀ sh₀)

end

/-! ## The claims at LLVM's bodies

The forms a proof about a module states: the claims above at `bodies m`, the bodies of LLVM's
record hooks. -/

section
variable [Who]

/-- **A call is safe with non-local jumps, at LLVM's bodies**: `SafeCallAtJ` at `bodies m`. -/
abbrev SafeCallAtJL (cfg : SemCfg) (m : Module) (c : CallTarget) (s₀ : St) : Prop :=
  SafeCallAtJ cfg m (bodies m) c s₀

/-- **The published safety claim with non-local jumps**: `SafeCallJ` at `bodies m`. -/
abbrev SafeCallJL (m : Module) (T : AATable) (c : CallTarget) (s₀ : St) (sh₀ : AAState := {}) :
    Prop :=
  SafeCallJ m (bodies m) T c s₀ sh₀

/-- `SafeCallWithinAtJ` at `bodies m`. -/
abbrev SafeCallWithinAtJL (cfg : SemCfg) (n : Nat) (m : Module) (c : CallTarget) (s₀ : St) :
    Prop :=
  SafeCallWithinAtJ cfg n m (bodies m) c s₀

/-- **The published claim within a stack budget, with non-local jumps**: `SafeCallWithinJ` at
`bodies m`. -/
abbrev SafeCallWithinJL (n : Nat) (m : Module) (T : AATable) (c : CallTarget) (s₀ : St)
    (sh₀ : AAState := {}) : Prop :=
  SafeCallWithinJ n m (bodies m) T c s₀ sh₀

variable {m : Module} (hm : m.usesJumps = false)
include hm

/-- `SafeCallAtJL` is `SafeCallAt` in a module that declares no jump primitive. -/
theorem safeCallAtJL_iff {cfg : SemCfg} (c : CallTarget) (s₀ : St) :
    SafeCallAtJL cfg m c s₀ ↔ SafeCallAt cfg m c s₀ :=
  safeCallAtJ_iff (bodies m) hm c s₀

/-- **The published claim with jumps is `SafeCall`**, at LLVM's bodies, in a module that declares
no jump primitive. -/
theorem safeCallJL_iff {T : AATable} (c : CallTarget) (s₀ : St) (sh₀ : AAState) :
    SafeCallJL m T c s₀ sh₀ ↔ SafeCall m T c s₀ sh₀ :=
  safeCallJ_iff (bodies m) hm c s₀ sh₀

/-- `SafeCallWithinAtJL` is `SafeCallWithinAt` in a module that declares no jump primitive. -/
theorem safeCallWithinAtJL_iff {cfg : SemCfg} (n : Nat) (c : CallTarget) (s₀ : St) :
    SafeCallWithinAtJL cfg n m c s₀ ↔ SafeCallWithinAt cfg n m c s₀ :=
  safeCallWithinAtJ_iff (bodies m) hm n c s₀

/-- `SafeCallWithinJL` is `SafeCallWithin` in a module that declares no jump primitive. -/
theorem safeCallWithinJL_iff {T : AATable} (n : Nat) (c : CallTarget) (s₀ : St) (sh₀ : AAState) :
    SafeCallWithinJL n m T c s₀ sh₀ ↔ SafeCallWithin n m T c s₀ sh₀ :=
  safeCallWithinJ_iff (bodies m) hm n c s₀ sh₀

end

end LLVM2Lean.IR.Sjlj
