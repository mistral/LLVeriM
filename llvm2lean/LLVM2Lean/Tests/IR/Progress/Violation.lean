import LLVM2Lean.Tests.IR.Progress.Programs

/-!
# Tests for `LLVM2Lean.IR.Progress.Violation`

On the real LLVM machine, at every oracle and from every state with no active function (the entry
point's state):

* `while (1);` in a `mustprogress` function is a violation (`spin_mp_viol`, both carve-out
  readings), and the run's value is a divergence with an empty trace (`spin_mp_run`);
* the same loop in a function that is not `mustprogress` is not (`spin_noMP_ok`), although the
  frame-blind rule flags it (`spin_noMP_frameBlind`);
* the UB keeps the events before the silent suffix: `llvm.sideeffect` then `while (1);` diverges
  with trace `[sideeffect]` (`side_spin_run`);
* a call-site `mustprogress` makes a plain spinning callee owe progress (`cs_mp_viol`);
* the safety statement: `while (1);` in a `mustprogress` function is not `SafeCallAt`
  (`spin_not_safe`); `ret void` is, by the total-correctness route (`ret_safe`); and a run that
  reaches an `unsupported` construct is not (`vol_not_safe`: `SafeCallAt` does not hold
  vacuously for it);
* `willreturn`: a `willreturn` function that calls `abort` ends the run while it is live, a
  `willreturn` violation (`abort_wr`); the progress route needs the
  obligation separately (`ret_safe'`).

The loop calling `puts` is in `LLVM2Lean/Tests/IR/Progress/Puts.lean`.
-/

namespace LLVM2Lean.Tests.IR.Progress.Violation

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Progress Std.WP
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## `while (1);` -/

/-- `define void @main() [mustprogress] { entry: br %h  h: br %h }`. -/
def spin (mp : Bool) : Module := { funcs := #[fn "main" mp spinBody] }

#guard mpAt (spin true) 1 (.exec (.fn (frame 0 1 0)) [], { mem := Mem.empty })
#guard !mpAt (spin false) 1 (.exec (.fn (frame 0 1 0)) [], { mem := Mem.empty })
#guard !mpAt (spin false) 1 (.call (callOf 0) [], { mem := Mem.empty })
#guard mpAt (spin true) 1 (.call (callOf 0) [], { mem := Mem.empty })
-- No activation at depth 0 or above the top.
#guard !mpAt (spin true) 0 (.exec (.fn (frame 0 1 0)) [], { mem := Mem.empty })
#guard !mpAt (spin true) 2 (.exec (.fn (frame 0 1 0)) [], { mem := Mem.empty })

/-- Two silent steps enter the loop; the loop state recurs after one silent step at its depth. -/
theorem spin_lasso (mp : Bool) (o : Orc) (σ : St) (hσ : σ.active = []) :
    ∃ y, TStep.silentAbove? (stepOf (spin mp) o) cfgDepth 0 2 (.call (callOf 0) [], σ) = some y ∧
      y.1 = .exec (.fn (frame 0 1 0)) [] ∧
      TStep.silentAbove? (stepOf (spin mp) o) cfgDepth (cfgDepth y) 1 y = some y := by
  obtain ⟨M, tk, A, L, eh, acts, ae, na, tg, hd, kp, dw, sp, os, sg⟩ := σ
  simp only at hσ; subst hσ
  exact ⟨_, rfl, rfl, rfl⟩

/-- **`while (1);` in a `mustprogress` function is a violation**, under both readings. -/
theorem spin_mp_viol (o : Orc) (σ : St) (hσ : σ.active = []) (rd : Excuse) :
    MPViol {} (spin true) o rd (.call (callOf 0) [], σ) := by
  obtain ⟨⟨s, σ'⟩, h₁, rfl, h₃⟩ := spin_lasso true o σ hσ
  exact MPViol.of_mpViolFA rfl (TStep.actSilentDiv_of_cycle (TStep.star_of_silentAbove? h₁) rfl
    Nat.one_pos h₃)

/-- Its reference run diverges with no event: UB after the empty trace. -/
theorem spin_mp_run (o : Orc) (σ : St) (hσ : σ.active = []) :
    (runM (sem {} (spin true)) (.call (callOf 0) [])).run o σ = .div (Str.ofList []) := by
  obtain ⟨y, h₁, -, h₃⟩ := spin_lasso true o σ hσ
  exact mpViol_run (x₀ := (.call (callOf 0) [], σ)) (TStep.star_of_silentAbove? h₁)
    (TStep.silentAbove_of_cycle Nat.one_pos h₃)

/-- The configurations the non-`mustprogress` loop reaches from its call. -/
def SpinReach (x : MCfg) : Prop :=
  (x.1 = .call (callOf 0) [] ∧ x.2.active = []) ∨ x.1 = .exec (.fn (frame 0 0 0)) [] ∨
    x.1 = .exec (.fn (frame 0 1 0)) []

theorem spin_reach (o : Orc) {x y : MCfg} {t : List Event}
    (hs : (stepOf (spin false) o).Star x t y) (hx : SpinReach x) : SpinReach y := by
  refine TStep.Star.inv ?_ hs hx
  rintro ⟨s, σ⟩ x' es (⟨h, ha⟩ | h | h) hst <;> simp only at h <;> subst h
  · obtain ⟨M, tk, A, L, eh, acts, ae, na, tg, hd, kp, dw, sp, os, sg⟩ := σ
    simp only at ha; subst ha
    obtain ⟨σ', hσ⟩ : ∃ σ', stepOf (spin false) o (.call (callOf 0) [], ⟨M, tk, A, [], eh, acts, ae, na, tg, hd, kp, dw, sp, os, sg⟩) =
        ([], .inl (.exec (.fn (frame 0 0 0)) [], σ')) := ⟨_, rfl⟩
    rw [hσ] at hst; cases hst; exact .inr (.inl rfl)
  · have hσ : stepOf (spin false) o (.exec (.fn (frame 0 0 0)) [], σ) =
        ([], .inl (.exec (.fn (frame 0 1 0)) [], σ)) := rfl
    rw [hσ] at hst; cases hst; exact .inr (.inr rfl)
  · have hσ : stepOf (spin false) o (.exec (.fn (frame 0 1 0)) [], σ) =
        ([], .inl (.exec (.fn (frame 0 1 0)) [], σ)) := rfl
    rw [hσ] at hst; cases hst; exact .inr (.inr rfl)

/-- **The same loop in a function that is not `mustprogress` is not a violation**: no activation
owes progress. -/
theorem spin_noMP_ok (o : Orc) (σ : St) (hσ : σ.active = []) (rd : Excuse) :
    ¬ MPViol {} (spin false) o rd (.call (callOf 0) [], σ) := by
  refine noMPViol_of_not_mp fun t ⟨s, σ'⟩ k hs hk => ?_
  rcases spin_reach o hs (.inl ⟨rfl, hσ⟩) with ⟨h, -⟩ | h | h <;> simp only at h <;> subst h <;>
    change k ≤ 1 at hk <;> obtain _ | _ | k := k <;> first | rfl | omega

/-- ... while the frame-blind rule flags it. -/
theorem spin_noMP_frameBlind (o : Orc) (σ : St) (hσ : σ.active = []) :
    (stepOf (spin false) o).ReachesSilentDiv (.call (callOf 0) [], σ) := by
  obtain ⟨y, h₁, -, h₃⟩ := spin_lasso false o σ hσ
  exact ⟨[], y, TStep.star_of_silentAbove? h₁,
    (TStep.silentAbove_of_cycle Nat.one_pos h₃).silentForever⟩

/-! ## The UB keeps the events before the silent suffix -/

/-- `call void @llvm.sideeffect()`. -/
def sideeffect : Inst := .call { callee := .intrinsic .sideeffect, fty := voidTy, args := [] }

/-- `define void @main() mustprogress { entry: call @llvm.sideeffect(); br %h  h: br %h }`. -/
def sideSpin : Module :=
  { funcs := #[fn "main" true #[blk none [sideeffect] (br 1), blk (some 0) [] (br 1)]] }

/-- The configurations of `sideSpin`: a silent step into `main`, the event, then the loop. -/
theorem side_lasso (o : Orc) (σ : St) (hσ : σ.active = []) :
    ∃ x₁ x₂ y, stepOf sideSpin o (.call (callOf 0) [], σ) = ([], .inl x₁) ∧
      stepOf sideSpin o x₁ = ([.sideeffect], .inl x₂) ∧
      TStep.silentAbove? (stepOf sideSpin o) cfgDepth 0 1 x₂ = some y ∧
      TStep.silentAbove? (stepOf sideSpin o) cfgDepth (cfgDepth y) 1 y = some y ∧
      mpAt sideSpin (cfgDepth y) y = true := by
  obtain ⟨M, tk, A, L, eh, acts, ae, na, tg, hd, kp, dw, sp, os, sg⟩ := σ
  simp only at hσ; subst hσ
  exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- **`llvm.sideeffect` then `while (1);` is UB after the event**: the run's value is a divergence
whose trace is the one event before the silent suffix. -/
theorem side_spin_run (o : Orc) (σ : St) (hσ : σ.active = []) :
    (runM (sem {} sideSpin) (.call (callOf 0) [])).run o σ = .div (Str.ofList [.sideeffect]) := by
  obtain ⟨x₁, x₂, y, h₁, h₂, h₃, h₄, -⟩ := side_lasso o σ hσ
  have hstar := TStep.Star.next _ x₁ y [] _ h₁
    (TStep.Star.next _ x₂ y [.sideeffect] _ h₂ (TStep.star_of_silentAbove? h₃))
  simpa using mpViol_run (x₀ := (.call (callOf 0) [], σ)) hstar
    (TStep.silentAbove_of_cycle Nat.one_pos h₄)

/-- ... and it is a violation. -/
theorem side_spin_viol (o : Orc) (σ : St) (hσ : σ.active = []) (rd : Excuse) :
    MPViol {} sideSpin o rd (.call (callOf 0) [], σ) := by
  obtain ⟨x₁, x₂, y, h₁, h₂, h₃, h₄, hmp⟩ := side_lasso o σ hσ
  exact MPViol.of_mpViolFA rfl (TStep.actSilentDiv_of_cycle (TStep.Star.next _ x₁ y [] _ h₁
    (TStep.Star.next _ x₂ y [.sideeffect] _ h₂ (TStep.star_of_silentAbove? h₃))) hmp
    Nat.one_pos h₄)

/-! ## Who owes progress: call sites and environment frames -/

/-- `call void @h() mustprogress` of a plain spinner. -/
def csMod : Module :=
  { funcs := #[fn "main" false #[blk none [.call { callSite 1 with attrs := { mustprogress := true } }]
      (.ret none)], fn "h" false spinBody] }

/-- **A call-site `mustprogress` makes the callee owe progress** (docs: attributes and operand
bundles, "Call site attributes"): the spinning callee's activation, at depth 2, reads it off its
caller's suspended frame. -/
theorem cs_mp_viol (o : Orc) (σ : St) (hσ : σ.active = []) (rd : Excuse) :
    MPViol {} csMod o rd (.call (callOf 0) [], σ) := by
  obtain ⟨M, tk, A, L, eh, acts, ae, na, tg, hd, kp, dw, sp, os, sg⟩ := σ
  simp only at hσ; subst hσ
  obtain ⟨y, h₁, h₂, h₃⟩ : ∃ y, TStep.silentAbove? (stepOf csMod o) cfgDepth 0 4
      (.call (callOf 0) [], ⟨M, tk, A, [], eh, acts, ae, na, tg, hd, kp, dw, sp, os, sg⟩) = some y ∧
      TStep.silentAbove? (stepOf csMod o) cfgDepth (cfgDepth y) 1 y = some y ∧
      mpAt csMod (cfgDepth y) y = true := ⟨_, rfl, rfl, rfl⟩
  exact MPViol.of_mpViolFA rfl
    (TStep.actSilentDiv_of_cycle (TStep.star_of_silentAbove? h₁) h₃ Nat.one_pos h₂)

/-- A declaration `ext`, `mustprogress` or not. -/
def extMod (mp : Bool) : Module :=
  { decls := #[{ name := "ext", ty := voidTy, attrs := { mustprogress := mp } }] }

-- An environment frame owes progress by its effective attributes (the declaration's met with the
-- call site's, as `init` sets them), or its call site (the suspended frame's `site`).
#guard mpAt (extMod true) 1 (.call { code := .decl 0, args := [] } [], { mem := Mem.empty })
#guard mpAt (extMod false) 1
  (.exec (.env { decl := 0, args := [], attrs := { mustprogress := true } }) [], { mem := Mem.empty })
#guard !mpAt (extMod false) 1 (.exec (.env { decl := 0, args := [] }) [], { mem := Mem.empty })
-- The start frame below a whole-program run owes nothing, whatever declaration `0` is.
#guard !mpAt (extMod true) 1 (.exec (.env EnvFrame.start) [], { mem := Mem.empty })
#guard !wrAt (extMod true) 1 (.call (callOf 0) rootStack, { mem := Mem.empty })
#guard mpAt (extMod false) 1
  (.exec (.env { decl := 0, args := [], attrs := { willreturn := true } }) [], { mem := Mem.empty })
#guard mpAt (extMod false) 2 (.exec (.env { decl := 0, args := [] })
  [.fn (frame 0 0 0 { callSite 0 with attrs := { mustprogress := true } })], { mem := Mem.empty })
-- A suspended activation is read at its own depth; a call state's callee at the call's depth.
#guard mpAt csMod 1 (.call (callOf 1) [.fn (frame 0 0 0 (callSite 1))], { mem := Mem.empty }) == false
#guard mpAt csMod 2
  (.call (callOf 1) [.fn (frame 0 0 0 { callSite 1 with attrs := { mustprogress := true } })],
    { mem := Mem.empty })
#guard mpAt (spin true) 1 (.exec (.fn (frame 1 0 0)) [.fn (frame 0 0 0 (callSite 1))],
  { mem := Mem.empty })
#guard wrAt (extMod false) 1
  (.exec (.env { decl := 0, args := [], attrs := { willreturn := true } }) [], { mem := Mem.empty })

/-! ## The safety statement -/

/-- **`while (1);` in a `mustprogress` function is not safe.** -/
theorem spin_not_safe (σ : St) (hσ : σ.active = []) : ¬ SafeCallAt {} (spin true) (callOf 0) σ :=
  fun h => (h Orc.zero).1 (.inr (.inl (spin_mp_viol Orc.zero σ hσ .direct)))

/-- The empty state. -/
def s0 : St := { mem := Mem.empty }

/-- `define void @main() { ret void }`. -/
def retMod : Module := { funcs := #[fn "main" false retBody] }

/-- **A returning function is safe**, by the total-correctness route (`safeCallAt_of_wp_total`):
at every oracle the run returns. -/
theorem ret_safe : SafeCallAt {} retMod (callOf 0) s0 := by
  apply safeCallAt_of_wp_total
  intro o
  obtain ⟨s₁, s₂, h₁, h₂, h₃⟩ : ∃ s₁ s₂,
      stepOf retMod o (.call (callOf 0) [], s0) =
        ([], .inl (.exec (.fn (frame 0 0 0)) [], s₁)) ∧
      stepOf retMod o (.exec (.fn (frame 0 0 0)) [], s₁) = ([], .inl (.ret (.ret .unit) [], s₂)) ∧
      stepOf retMod o (.ret (.ret .unit) [], s₂) = ([], .inr (.ok (.ret .unit), s₂)) :=
    ⟨_, _, rfl, rfl, rfl⟩
  rw [SemM.wp_eq, ← Module.call, llvm_callBig_run_eq,
    TStep.run_of_halts _ (.next _ _ _ _ _ h₁ (.next _ _ _ _ _ h₂ (.ret _ _ _ h₃)))]
  trivial

/-- `%v = load volatile i128, ptr null`: outside the modelled fragment (`unsupported`: a volatile
access of a width the backend may split, `volatileOk`). -/
def volLoad : Inst := .load (.int 128) (.const .null) 4 true

def volMod : Module := { funcs := #[fn "main" false #[blk none [volLoad] (.ret none)]] }

/-- **A run that reaches an `unsupported` construct is not safe**: it has no UB, but it leaves the
modelled fragment, and the safety theorem is `False` there (docs: termination and progress, "The
safety claims"). A program that reaches `unsupported` at a call of `@rand` (a standard-library
function without built-in semantics) is the natural example; its kernel check is blocked by
`Decl.isStdLib` (a hash set), so the test uses a volatile load, and
`LLVM2Lean/Tests/IR/Progress/Detect.lean` runs the `@rand` program (`randUB`). -/
theorem vol_not_safe : ¬ SafeCallAt {} volMod (callOf 0) s0 := by
  intro h
  obtain ⟨s₁, w, s₂, h₁, h₂⟩ : ∃ s₁ w s₂,
      stepOf volMod Orc.zero (.call (callOf 0) [], s0) =
        ([], .inl (.exec (.fn (frame 0 0 0)) [], s₁)) ∧
      stepOf volMod Orc.zero (.exec (.fn (frame 0 0 0)) [], s₁) =
        ([], .inr (.error (.unsupported w), s₂)) :=
    ⟨_, _, _, rfl, rfl⟩
  exact (h Orc.zero).2 ⟨_, _, _, .next _ _ _ _ _ h₁ (.ret _ _ _ h₂), rfl⟩

/-- ... and it has no UB: only the strengthened `SafeCallAt` rejects it. -/
theorem vol_noUB (o : Orc) : ¬ HasUB {} volMod o .direct (.call (callOf 0) [], s0) := by
  obtain ⟨s₁, w, s₂, h₁, h₂⟩ : ∃ s₁ w s₂,
      stepOf volMod o (.call (callOf 0) [], s0) =
        ([], .inl (.exec (.fn (frame 0 0 0)) [], s₁)) ∧
      stepOf volMod o (.exec (.fn (frame 0 0 0)) [], s₁) =
        ([], .inr (.error (.unsupported w), s₂)) :=
    ⟨_, _, _, rfl, rfl⟩
  have hh : (SemM.machineStep (sem {} volMod) o).Halts (.call (callOf 0) [], s0) ([] ++ [])
      (.error (.unsupported w), s₂) := .next _ _ _ _ _ h₁ (.ret _ _ _ h₂)
  rintro (⟨t, why, s, hh'⟩ | hv | hl | hw | hi)
  · cases halts_unique hh hh'
  · obtain ⟨t, ht⟩ := TStep.ActSilentDiv.run_div hv.actSilentDiv
    rw [TStep.run_of_halts _ hh] at ht; cases ht
  · exact noLoopMPViol_of_halts hh hl
  · exact noWillRetViol_of_halts hh Bool.false_ne_true hw
  · obtain ⟨t, ht⟩ := TStep.ActSilentDiv.run_div hi.mpViol.actSilentDiv
    rw [TStep.run_of_halts _ hh] at ht; cases ht

/-- **The progress route** (`safeCallAt_of_wp`), with the `willreturn` obligation from the halting
run; and the total-correctness `wp` also refutes the `mustprogress` violation directly. -/
theorem ret_safe' : SafeCallAt {} retMod (callOf 0) s0 := by
  have hh : ∀ o, ∃ s, (SemM.machineStep (sem {} retMod) o).Halts (.call (callOf 0) [], s0) []
      (.ok (.ret .unit), s) := fun o => by
    obtain ⟨s₁, s₂, h₁, h₂, h₃⟩ : ∃ s₁ s₂,
        stepOf retMod o (.call (callOf 0) [], s0) =
          ([], .inl (.exec (.fn (frame 0 0 0)) [], s₁)) ∧
        stepOf retMod o (.exec (.fn (frame 0 0 0)) [], s₁) =
          ([], .inl (.ret (.ret .unit) [], s₂)) ∧
        stepOf retMod o (.ret (.ret .unit) [], s₂) = ([], .inr (.ok (.ret .unit), s₂)) :=
      ⟨_, _, rfl, rfl, rfl⟩
    exact ⟨s₂, .next _ _ _ _ _ h₁ (.next _ _ _ _ _ h₂ (.ret _ _ _ h₃))⟩
  refine safeCallAt_of_wp (fun o => ?_) (fun o => ?_)
  · obtain ⟨s, h⟩ := hh o
    rw [SemM.wp_eq, ← Module.call, llvm_callBig_run_eq, TStep.run_of_halts _ h]
    trivial
  · obtain ⟨s, h⟩ := hh o
    exact noWillRetViol_of_halts h id

example (o : Orc) (rd : Excuse) : ¬ MPViol {} retMod o rd (.call (callOf 0) [], s0) :=
  noMPViol_of_wp_total (Q := fun _ _ _ _ => True) (EU := fun _ _ _ => True) (by
    obtain ⟨s₁, s₂, h₁, h₂, h₃⟩ : ∃ s₁ s₂,
        stepOf retMod o (.call (callOf 0) [], s0) =
          ([], .inl (.exec (.fn (frame 0 0 0)) [], s₁)) ∧
        stepOf retMod o (.exec (.fn (frame 0 0 0)) [], s₁) =
          ([], .inl (.ret (.ret .unit) [], s₂)) ∧
        stepOf retMod o (.ret (.ret .unit) [], s₂) = ([], .inr (.ok (.ret .unit), s₂)) :=
      ⟨_, _, rfl, rfl, rfl⟩
    rw [SemM.wp_eq, ← Module.call, llvm_callBig_run_eq,
      TStep.run_of_halts _ (.next _ _ _ _ _ h₁ (.next _ _ _ _ _ h₂ (.ret _ _ _ h₃)))]
    trivial)

/-- A violation under the transitive reading is one under the literal reading. -/
example (o : Orc) (σ : St) (hσ : σ.active = []) :
    MPViol {} (spin true) o .direct (.call (callOf 0) [], σ) :=
  MPViol.ofTransitive (spin_mp_viol o σ hσ .transitive)

/-! ## `willreturn`: ending the run while live -/

def abortDecl : Decl := { name := "abort", ty := voidTy }

/-- `call void @abort()`. -/
def callAbort : Inst := .call { callee := .external 0, fty := voidTy, args := [] }

/-- `define void @f() willreturn { call void @abort(); ret void }`. -/
def wrAbort : Module :=
  { decls := #[abortDecl], funcs := #[fnA "f" { willreturn := true } #[blk none [callAbort] (.ret none)]] }

/-- The environment frame of the call of `abort`: no effective attributes. -/
def abortFr : EnvFrame := { decl := 0, args := [] }

/-- The checks before `abort` runs pass, the live activations leaving inaccessible memory to it
(`kindExcluded?`). -/
theorem abort_prelude (o : Orc) (σ : St) (hK : σ.acts.all (·.kindsFree) = true) :
    (Libc.prelude .abort abortFr abortDecl).run o σ = .ret [] (.ok [], σ) := by
  have h := kindExcluded?_of_kindsFree hK Libc.Fn.abort.effects
  unfold Libc.prelude
  rw [SemM.run_bind, show (checkArgs "library call argument" Libc.builtinChecks
    abortDecl.paramAttrs abortFr.args : M (List Val)).run o σ = .ret [] (.ok [], σ) from rfl]
  simp only [T.ret_bind, T.prepend_nil, show Val.hasPoisonList [] = false from rfl,
    Bool.false_eq_true, ↓reduceIte, show abortFr.attrs = ({} : FnAttrs) from rfl,
    show (({} : FnAttrs).mem.coversWrites (Libc.Fn.abort.effectsOn []) &&
      (({} : FnAttrs).mem.readNoneExcluded? (Libc.Fn.abort.effectsOn [])).isNone) = true from rfl]
  rw [SemM.run_bind, show (get : M St).run o σ = .ret [] (.ok σ, σ) from rfl]
  simp only [T.ret_bind, T.prepend_nil, h]
  rfl

/-- **The `abort` step**: the built-in emits the death by `SIGABRT` (`signaled 6`) and traps (inside
its own limits, `withLimits`), the live activations leaving inaccessible memory to it. -/
theorem abort_step (o : Orc) (σ : St) (st : List CallFrame)
    (hK : σ.acts.all (·.kindsFree) = true) :
    ∃ σ', stepOf wrAbort o (.exec (.env abortFr) st, σ) = ([.signaled 6], .inr (.error .trap, σ')) := by
  have hr : (envStep {} wrAbort abortFr).run o σ =
      .ret [.signaled 6] (.error .trap, σ.setActs (({} : FnAttrs).envAct σ.mem.blocks.size :: σ.acts)) := by
    simp only [envStep, show abortFr.exit = none from rfl,
      show wrAbort.decl? abortFr.decl = (pure abortDecl : M Decl) from rfl, pure_bind,
      show abortDecl.builtin? = some .abort from rfl, show abortFr.started = false from rfl,
      Bool.false_eq_true, ↓reduceIte,
      show wrAbort.replaces? .abort = none from rfl]
    have hp : Libc.pending .abort abortFr abortDecl σ.acts wrAbort = none := by
      simp [Libc.pending, kindReadExcluded?_of_kindsFree hK, Libc.Fn.maySync,
        show ({} : FnAttrs).mem.readExcluded? (Libc.Fn.abort.effectsOn abortFr.args) = none from rfl,
        show abortFr.attrs = ({} : FnAttrs) from rfl]
    rw [SemM.run_bind, abort_prelude o σ hK]
    simp only [T.ret_bind, T.prepend_nil]
    rw [SemM.run_bind, show (get : M St).run o σ = .ret [] (.ok σ, σ) from rfl]
    simp only [T.ret_bind, T.prepend_nil, hp]
    rfl
  exact ⟨_, (SemT.machineStep_exec_eq (F := (sem {} wrAbort).at o) (fr := .env abortFr) hr).trans rfl⟩

/-- **A `willreturn` function that aborts violates `willreturn`** (LangRef: it must return
control to the call stack): the trap ends the run while `f`'s
activation, at depth 1, is live. Without `willreturn` the trap is a defined end. -/
theorem abort_wr (o : Orc) : WillRetViol {} wrAbort o (.call (callOf 0) [], s0) := by
  obtain ⟨s₁, x₂, st, s₃, h₀, h₁, h₂, hd₂, hst, hK'⟩ : ∃ s₁ x₂ st s₃,
      stepOf wrAbort o (.call (callOf 0) [], s0) = ([], .inl (.exec (.fn (frame 0 0 0)) [], s₁)) ∧
      stepOf wrAbort o (.exec (.fn (frame 0 0 0)) [], s₁) = ([], .inl x₂) ∧
      stepOf wrAbort o x₂ = ([], .inl (.exec (.env abortFr) st, s₃)) ∧ cfgDepth x₂ = 2 ∧
      st.length = 1 ∧ s₃.acts.all (·.kindsFree) = true :=
    ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s₄, h₃⟩ := abort_step o s₃ st hK'
  refine ⟨1, [], _, TStep.Star.single h₀, Nat.le_refl _, rfl, .inr ⟨[] ++ [], _, [.signaled 6], _, ?_, h₃, rfl⟩⟩
  refine .snoc _ _ _ _ _ (.snoc _ _ _ _ _ (.refl _) h₁ ?_) h₂ ?_
  · rw [hd₂]; decide
  · show 1 ≤ st.length + 1; omega

/-- ... so the call is not safe. -/
theorem abort_not_safe : ¬ SafeCallAt {} wrAbort (callOf 0) s0 :=
  fun h => (h Orc.zero).1 (.inr (.inr (.inr (.inl (abort_wr Orc.zero)))))

end LLVM2Lean.Tests.IR.Progress.Violation
