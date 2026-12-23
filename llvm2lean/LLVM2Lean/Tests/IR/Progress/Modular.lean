import LLVM2Lean.Tests.IR.Progress.Programs

/-!
# Tests for `LLVM2Lean.IR.Progress.Modular`: the per-activation rule on the LLVM machine

```llvm
define void @f() mustprogress { call void @h(); ret void }   ; `willreturn` in `waitMod true`
define void @h()              { entry: br %l  l: br %l }
```

`f` owes progress and waits forever on `h`, which is not `mustprogress` and spins silently. The
run diverges silently,
so the frame-blind rule flags it (`wait_frameBlind`) and no progress `wp` can prove it safe. The
frame-aware rule does not: `f`'s activation is OK by `llvm_activation_ok` (`f_ok`) at every state
of the run, its callee's included. Its only real obligation is the call's, discharged by the
carve-out (`llvm_callee_nonMP`) at every state of the callee; `f`'s one silent own step (its entry)
decreases the measure, and the call never returns, so the return obligations are vacuous.
`noMPViol_of_frameOK` glues it into `wait_ok`, under both readings.

With `f` marked `willreturn` instead of `mustprogress` (`waitMod true`), `f` still owes progress
and is still excused by the carve-out (`wait_ok true`), but it never returns: a `willreturn`
violation (`wr_viol`), so the call is not safe (`wr_not_safe`).

```llvm
define void @f() mustprogress { call void @g(); ret void }
define void @g() mustprogress { entry: br %l  l: call void @llvm.sideeffect()  br %l }
```

`g` never returns but is never silent: `f`'s call obligation is discharged by the callee's
progress contract (`callee_not_silentAbove`, from `MakesProgress`), not by the carve-out (`side_ok`).
-/

namespace LLVM2Lean.Tests.IR.Progress.Modular

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Progress

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- `f` is `mustprogress` (`wr = false`) or only `willreturn` (`wr = true`). -/
def waitMod (wr : Bool) : Module :=
  { funcs := #[fnA "f" { mustprogress := !wr, willreturn := wr } (callBody 1),
      fn "h" false spinBody] }

/-- `f` suspended in its call of `h`. -/
abbrev Fs : CallFrame := .fn (frame 0 0 0 (callSite 1))

abbrev D0 : MState CallTarget CallFrame Ret := .call (callOf 0) []
abbrev D1 : MState CallTarget CallFrame Ret := .exec (.fn (frame 0 0 0)) []
abbrev D2 : MState CallTarget CallFrame Ret := .call (callOf 1) [Fs]
abbrev D3 : MState CallTarget CallFrame Ret := .exec (.fn (frame 1 0 0)) [Fs]
abbrev D4 : MState CallTarget CallFrame Ret := .exec (.fn (frame 1 1 0)) [Fs]

/-- A state, with its active list made explicit (the call steps iterate over it). -/
theorem St.eta (σ : St) : σ = ⟨σ.mem, σ.ticks, σ.addrs, σ.active, σ.eh, σ.acts, σ.atexit, σ.nextAct, σ.tagged, σ.envHeld, σ.envKept, σ.deferWhy, σ.spawned, σ.os, σ.sig⟩ := rfl

section Steps
variable (wr : Bool) (o : Orc) (σ : St)

theorem step0 (h : σ.active = []) : ∃ σ', stepOf (waitMod wr) o (D0, σ) = ([], .inl (D1, σ')) ∧
    σ'.active = [0] := by
  rw [St.eta σ, h]; exact ⟨_, rfl, rfl⟩
theorem step1 : stepOf (waitMod wr) o (D1, σ) = ([], .inl (D2, σ)) := rfl
theorem step2 (h : σ.active = [0]) : ∃ σ', stepOf (waitMod wr) o (D2, σ) = ([], .inl (D3, σ')) ∧
    σ'.active = [1, 0] := by
  rw [St.eta σ, h]; exact ⟨_, rfl, rfl⟩
theorem step3 : stepOf (waitMod wr) o (D3, σ) = ([], .inl (D4, σ)) := rfl
theorem step4 : stepOf (waitMod wr) o (D4, σ) = ([], .inl (D4, σ)) := rfl

end Steps

/-- What the run reaches from `f`'s call. -/
def Reach (x : MCfg) : Prop :=
  (x.1 = D0 ∧ x.2.active = []) ∨ (x.1 = D1 ∧ x.2.active = [0]) ∨ (x.1 = D2 ∧ x.2.active = [0]) ∨
    x.1 = D3 ∨ x.1 = D4

theorem reach_step {wr : Bool} {o : Orc} (x x' : MCfg) (es : List Event) (hx : Reach x)
    (h : stepOf (waitMod wr) o x = (es, .inl x')) : Reach x' := by
  obtain ⟨s, σ⟩ := x
  rcases hx with ⟨hs, ha⟩ | ⟨hs, ha⟩ | ⟨hs, ha⟩ | hs | hs <;> simp only at hs <;> subst hs
  · obtain ⟨σ', h', ha'⟩ := step0 wr o σ ha; rw [h'] at h; cases h; exact .inr (.inl ⟨rfl, ha'⟩)
  · rw [step1] at h; cases h; exact .inr (.inr (.inl ⟨rfl, ha⟩))
  · obtain ⟨σ', h', -⟩ := step2 wr o σ ha; rw [h'] at h; cases h
    exact .inr (.inr (.inr (.inl rfl)))
  · rw [step3] at h; cases h; exact .inr (.inr (.inr (.inr rfl)))
  · rw [step4] at h; cases h; exact .inr (.inr (.inr (.inr rfl)))

theorem reach {wr : Bool} {o : Orc} {x y : MCfg} {t : List Event}
    (hs : (stepOf (waitMod wr) o).Star x t y) (hx : Reach x) : Reach y :=
  TStep.Star.inv reach_step hs hx

/-- Every reachable configuration has `f`'s activation at depth 1. -/
theorem reach_depth {x : MCfg} (hx : Reach x) : 1 ≤ cfgDepth x := by
  obtain ⟨s, σ⟩ := x
  rcases hx with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ | hs | hs <;> simp only at hs <;> subst hs <;>
    exact Nat.le_add_left _ _

/-- Only `f`, at depth 1, owes progress: `h` does not, and `f`'s call site carries nothing. -/
theorem owes_one {wr : Bool} {x : MCfg} (hx : Reach x) {k : Nat} (hk : k ≤ cfgDepth x)
    (h : mpAt (waitMod wr) k x = true) : k = 1 := by
  obtain ⟨s, σ⟩ := x
  rcases hx with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ | hs | hs <;> simp only at hs <;> subst hs <;>
    simp [cfgDepth] at hk <;> obtain _ | _ | _ | k := k <;>
    first | omega | rfl | exact (bool_ne rfl h).elim

/-- What the run reaches above `f`'s call of `h`. -/
def CalleeReach (x : MCfg) : Prop := (x.1 = D2 ∧ x.2.active = [0]) ∨ x.1 = D3 ∨ x.1 = D4

theorem callee_reach {wr : Bool} {o : Orc} {x y : MCfg} {t : List Event}
    (hs : (stepOf (waitMod wr) o).Star x t y) (hx : CalleeReach x) : CalleeReach y := by
  refine TStep.Star.inv ?_ hs hx
  rintro ⟨s, σ⟩ x' es (⟨hs, ha⟩ | hs | hs) h <;> simp only at hs <;> subst hs
  · obtain ⟨σ', h', -⟩ := step2 wr o σ ha; rw [h'] at h; cases h; exact .inr (.inl rfl)
  · rw [step3] at h; cases h; exact .inr (.inr rfl)
  · rw [step4] at h; cases h; exact .inr (.inr rfl)

/-- **`h` never returns**: every step above the call stays at depth 2. -/
theorem callee_stays {wr : Bool} {o : Orc} {y z z' : MCfg} {t es : List Event}
    (hy : CalleeReach y) (hs : (stepOf (waitMod wr) o).Star y t z)
    (hz : stepOf (waitMod wr) o z = (es, .inl z')) : cfgDepth z' = 2 := by
  obtain ⟨s, σ⟩ := z
  rcases callee_reach hs hy with ⟨h, ha⟩ | h | h <;> simp only at h <;> subst h
  · obtain ⟨σ', h', -⟩ := step2 wr o σ ha; rw [h'] at hz; cases hz; rfl
  · rw [step3] at hz; cases hz; rfl
  · rw [step4] at hz; cases hz; rfl

/-! ## `f`'s activation, by the per-activation rule -/

/-- `f`'s own states: its call and its running state. -/
def FInv (x : MCfg) : Prop := (x.1 = D0 ∧ x.2.active = []) ∨ (x.1 = D1 ∧ x.2.active = [0])

/-- `f`'s measure: its entry is its only silent own step. -/
def fμ (x : MCfg) : Nat := match x.1 with
  | .call _ [] => 1
  | _ => 0

/-- **`f`'s contract** (both readings): the measure decreases on the entry; the call never
returns; the call obligation is discharged by the carve-out at every state of `h`. -/
theorem f_contract (wr : Bool) (o : Orc) (rd : Excuse) :
    Contract {} (waitMod wr) o rd (· < ·) 1 FInv fμ where
  inv := by
    rintro ⟨s, σ⟩ x' es (⟨hx, ha⟩ | ⟨hx, ha⟩) - hst hd <;> simp only at hx ha <;> subst hx <;>
      change stepOf _ o _ = _ at hst
    · obtain ⟨σ', h', ha'⟩ := step0 wr o σ ha; rw [h'] at hst; cases hst; exact .inr ⟨rfl, ha'⟩
    · rw [step1] at hst; cases hst; exact absurd (show 2 = 1 from hd) (by decide)
  dec := by
    rintro ⟨s, σ⟩ x' (⟨hx, ha⟩ | ⟨hx, ha⟩) - hst hd <;> simp only at hx ha <;> subst hx <;>
      change stepOf _ o _ = _ at hst
    · obtain ⟨σ', h', -⟩ := step0 wr o σ ha; rw [h'] at hst; cases hst; exact Nat.zero_lt_one
    · rw [step1] at hst; cases hst; exact absurd (show 2 = 1 from hd) (by decide)
  call := by
    rintro ⟨s, σ⟩ y es t z (⟨hx, ha⟩ | ⟨hx, ha⟩) - hst hd hz hs <;> simp only at hx ha <;> subst hx <;>
      change stepOf _ o _ = _ at hst
    · obtain ⟨σ', h', -⟩ := step0 wr o σ ha; rw [h'] at hst; cases hst
      exact absurd (show 1 = 2 from hd) (by decide)
    · rw [step1] at hst; cases hst
      obtain ⟨s', σ'⟩ := z
      rcases callee_reach hz.star (.inl ⟨rfl, ha⟩) with ⟨h, -⟩ | h | h <;> simp only at h <;>
        subst h <;> exact llvm_callee_nonMP rfl (show 2 ≤ 2 by decide) hs
  invCall := by
    rintro ⟨s, σ⟩ y es t z es' z' (⟨hx, ha⟩ | ⟨hx, ha⟩) - hst hd hz hstz hdz <;>
      simp only at hx ha <;> subst hx <;> change stepOf _ o _ = _ at hst
    · obtain ⟨σ', h', -⟩ := step0 wr o σ ha; rw [h'] at hst; cases hst
      exact absurd (show 1 = 2 from hd) (by decide)
    · rw [step1] at hst; cases hst
      rw [callee_stays (.inl ⟨rfl, ha⟩) hz.star hstz] at hdz; exact absurd hdz (by decide)
  decCall := by
    rintro ⟨s, σ⟩ y z z' (⟨hx, ha⟩ | ⟨hx, ha⟩) - hst hd hz hstz hdz <;>
      simp only at hx ha <;> subst hx <;> change stepOf _ o _ = _ at hst
    · obtain ⟨σ', h', -⟩ := step0 wr o σ ha; rw [h'] at hst; cases hst
      exact absurd (show 1 = 2 from hd) (by decide)
    · rw [step1] at hst; cases hst
      rw [callee_stays (.inl ⟨rfl, ha⟩) hz.star hstz] at hdz; exact absurd hdz (by decide)

/-- **`f`'s activation is OK at every state of the run**, by the per-activation rule
(`llvm_activation_ok`), under both readings. -/
theorem f_ok (wr : Bool) (o : Orc) (rd : Excuse) (σ : St) (hσ : σ.active = []) :
    ∀ t u, (stepOf (waitMod wr) o).StarAbove cfgDepth 1 (D0, σ) t u →
      (stepOf (waitMod wr) o).FrameOK cfgDepth (mpAt (waitMod wr) · · = false) rd 1 u :=
  llvm_activation_ok Nat.lt_wfRel.wf (f_contract wr o rd) (.inl ⟨rfl, hσ⟩) rfl

/-- **No `mustprogress` violation** (both readings, `f` `mustprogress` or `willreturn`): the only
activation that owes progress is `f`'s, which is OK. -/
theorem wait_ok (wr : Bool) (o : Orc) (σ : St) (hσ : σ.active = []) (rd : Excuse) :
    ¬ MPViol {} (waitMod wr) o rd (D0, σ) := by
  refine noMPViol_of_frameOK fun t x k hs hk hm => ?_
  have hx : Reach (D0, σ) := .inl ⟨rfl, hσ⟩
  obtain rfl := owes_one (reach hs hx) hk hm
  exact f_ok wr o rd σ hσ t x (hs.starAbove reach_step (fun _ => reach_depth) hx)

/-- **... yet the run diverges silently**: the frame-blind rule rejects this program. -/
theorem wait_frameBlind (wr : Bool) (o : Orc) (σ : St) (hσ : σ.active = []) :
    (stepOf (waitMod wr) o).ReachesSilentDiv (D0, σ) := by
  rw [St.eta σ, hσ]
  obtain ⟨y, h₁, h₂⟩ : ∃ y, TStep.silentAbove? (stepOf (waitMod wr) o) cfgDepth 0 4
      (D0, ⟨σ.mem, σ.ticks, σ.addrs, [], σ.eh, σ.acts, σ.atexit, σ.nextAct, σ.tagged, σ.envHeld, σ.envKept, σ.deferWhy, σ.spawned, σ.os, σ.sig⟩) = some y ∧
      TStep.silentAbove? (stepOf (waitMod wr) o) cfgDepth 0 1 y = some y := ⟨_, rfl, rfl⟩
  exact ⟨[], y, TStep.star_of_silentAbove? h₁, TStep.silentForever_of_cycle Nat.one_pos h₂⟩

/-! ## `willreturn`: the carve-out does not excuse a function that must return -/

/-- From `f`'s running state the run never goes below depth 1. -/
theorem f_silent (wr : Bool) (o : Orc) (σ : St) (h : σ.active = [0]) :
    (stepOf (waitMod wr) o).SilentAbove cfgDepth 1 (D1, σ) := by
  rw [St.eta σ, h]
  obtain ⟨y, h₁, h₂⟩ : ∃ y, TStep.silentAbove? (stepOf (waitMod wr) o) cfgDepth 1 3
      (D1, ⟨σ.mem, σ.ticks, σ.addrs, [0], σ.eh, σ.acts, σ.atexit, σ.nextAct, σ.tagged, σ.envHeld, σ.envKept, σ.deferWhy, σ.spawned, σ.os, σ.sig⟩) = some y ∧
      TStep.silentAbove? (stepOf (waitMod wr) o) cfgDepth 1 1 y = some y := ⟨_, rfl, rfl⟩
  exact TStep.silentAbove_of_lasso h₁ Nat.one_pos h₂

#guard wrAt (waitMod true) 1 (D1, { mem := Mem.empty })
#guard mpAt (waitMod true) 1 (D1, { mem := Mem.empty })
#guard !wrAt (waitMod false) 1 (D1, { mem := Mem.empty })

/-- **A `willreturn` function waiting forever on a non-`mustprogress` callee violates
`willreturn`**: `f`'s activation never goes below depth 1. -/
theorem wr_viol (o : Orc) (σ : St) (hσ : σ.active = []) :
    WillRetViol {} (waitMod true) o (D0, σ) := by
  obtain ⟨σ₁, h₀, ha⟩ := step0 true o σ hσ
  exact ⟨1, [], (D1, σ₁), TStep.Star.single h₀, Nat.le_refl _, rfl,
    .inl (f_silent true o σ₁ ha).divAbove⟩

/-- **... so the call is not safe**, although it has no `mustprogress` violation
(`wait_ok true`). -/
theorem wr_not_safe (σ : St) (hσ : σ.active = []) : ¬ SafeCallAt {} (waitMod true) (callOf 0) σ :=
  fun h => (h Orc.zero).1 (.inr (.inr (.inr (.inl (wr_viol Orc.zero σ hσ)))))

/-! ## A callee's progress contract discharges the call -/

/-- `call void @llvm.sideeffect()`. -/
def sideeffect : Inst := .call { callee := .intrinsic .sideeffect, fty := voidTy, args := [] }

/-- `entry: br %l  l: call void @llvm.sideeffect()  br %l`: never returns, never silent. -/
def sideLoop : Array Block := #[blk none [] (br 1), blk (some 0) [sideeffect] (br 1)]

def sideMod : Module := { funcs := #[fn "f" true (callBody 1), fn "g" true sideLoop] }

abbrev E3 : MState CallTarget CallFrame Ret := .exec (.fn (frame 1 0 0)) [Fs]
abbrev E4 : MState CallTarget CallFrame Ret := .exec (.fn (frame 1 1 0)) [Fs]
abbrev E5 : MState CallTarget CallFrame Ret := .exec (.fn { frame 1 1 1 with env := #[.unit] }) [Fs]

section SideSteps
variable (o : Orc) (σ : St)

theorem side0 (h : σ.active = []) : ∃ σ', stepOf sideMod o (D0, σ) = ([], .inl (D1, σ')) ∧
    σ'.active = [0] := by
  rw [St.eta σ, h]; exact ⟨_, rfl, rfl⟩
theorem side1 : stepOf sideMod o (D1, σ) = ([], .inl (D2, σ)) := rfl
theorem side2 (h : σ.active = [0]) : ∃ σ', stepOf sideMod o (D2, σ) = ([], .inl (E3, σ')) ∧
    σ'.active = [1, 0] := by
  rw [St.eta σ, h]; exact ⟨_, rfl, rfl⟩
theorem side3 : stepOf sideMod o (E3, σ) = ([], .inl (E4, σ)) := rfl
theorem side4 : ∃ σ', stepOf sideMod o (E4, σ) = ([.sideeffect], .inl (E5, σ')) := ⟨_, rfl⟩
theorem side5 : stepOf sideMod o (E5, σ) = ([], .inl (E4, σ)) := rfl

end SideSteps

/-- What the run reaches above `f`'s call of `g`, from `f`'s call state `(D2, σ)`. -/
def SideCallee (σ : St) (z : MCfg) : Prop := z = (D2, σ) ∨ z.1 = E3 ∨ z.1 = E4 ∨ z.1 = E5

theorem side_callee {o : Orc} {σ : St} (h : σ.active = [0]) {z : MCfg} {t : List Event}
    (hz : (stepOf sideMod o).Star (D2, σ) t z) : SideCallee σ z := by
  refine TStep.Star.inv ?_ hz (.inl rfl)
  rintro z x' es (rfl | h' | h' | h') hs
  · obtain ⟨σ₃, hs', -⟩ := side2 o σ h; rw [hs'] at hs; cases hs; exact .inr (.inl rfl)
  all_goals (obtain ⟨s, σ'⟩ := z; simp only at h'; subst h')
  · rw [side3] at hs; cases hs; exact .inr (.inr (.inl rfl))
  · obtain ⟨σ₅, hs'⟩ := side4 o σ'; rw [hs'] at hs; cases hs; exact .inr (.inr (.inr rfl))
  · rw [side5] at hs; cases hs; exact .inr (.inr (.inl rfl))

/-- `g` never returns: every step above the call stays at depth 2. -/
theorem side_stays {o : Orc} {σ : St} (h : σ.active = [0]) {z z' : MCfg} {es : List Event}
    (hz : SideCallee σ z) (hs : stepOf sideMod o z = (es, .inl z')) : cfgDepth z' = 2 := by
  rcases hz with rfl | h' | h' | h'
  · obtain ⟨σ₃, hs', -⟩ := side2 o σ h; rw [hs'] at hs; cases hs; rfl
  all_goals (obtain ⟨s, σ'⟩ := z; simp only at h'; subst h')
  · rw [side3] at hs; cases hs; rfl
  · obtain ⟨σ₅, hs'⟩ := side4 o σ'; rw [hs'] at hs; cases hs; rfl
  · rw [side5] at hs; cases hs; rfl

/-- **`g` makes progress from each of its states** (`MakesProgress`): the loop emits at every
iteration. -/
theorem g_progress (o : Orc) (σ : St) (h : σ.active = [0]) (z : MCfg) (hz : SideCallee σ z) :
    ¬ (stepOf sideMod o).SilentAbove cfgDepth 2 z := by
  have h4 : ∀ σ', (stepOf sideMod o).MakesProgress cfgDepth 2 (E4, σ') := fun σ' => by
    obtain ⟨σ₅, hs⟩ := side4 o σ'
    exact .ev _ _ _ hs (List.cons_ne_nil _ _)
  have h3 : ∀ σ', (stepOf sideMod o).MakesProgress cfgDepth 2 (E3, σ') := fun σ' =>
    .silent (E3, σ') (E4, σ') (side3 o σ') (show 2 ≤ 2 by decide) (h4 σ')
  have h5 : ∀ σ', (stepOf sideMod o).MakesProgress cfgDepth 2 (E5, σ') := fun σ' =>
    .silent (E5, σ') (E4, σ') (side5 o σ') (show 2 ≤ 2 by decide) (h4 σ')
  apply TStep.MakesProgress.not_silentAbove
  rcases hz with rfl | h' | h' | h'
  · obtain ⟨σ₃, hs, -⟩ := side2 o σ h
    exact .silent (D2, σ) (E3, σ₃) hs (show 2 ≤ 2 by decide) (h3 σ₃)
  all_goals (obtain ⟨s, σ'⟩ := z; simp only at h'; subst h')
  · exact h3 σ'
  · exact h4 σ'
  · exact h5 σ'

/-- **`f`'s activation is OK, its call discharged by `g`'s progress contract**
(`callee_not_silentAbove`; `g` is `mustprogress`, so the carve-out is not available). -/
theorem side_ok (o : Orc) (rd : Excuse) (σ : St) (hσ : σ.active = []) :
    ∀ t u, (stepOf sideMod o).StarAbove cfgDepth 1 (D0, σ) t u →
      (stepOf sideMod o).FrameOK cfgDepth (mpAt sideMod · · = false) rd 1 u := by
  refine llvm_activation_ok (r := (· < ·)) (Inv := FInv) (μ := fμ) Nat.lt_wfRel.wf ?_
    (.inl ⟨rfl, hσ⟩) rfl
  refine { inv := ?_, dec := ?_, call := ?_, invCall := ?_, decCall := ?_ }
  · rintro ⟨s, σ⟩ x' es (⟨hx, ha⟩ | ⟨hx, ha⟩) - hst hd <;> simp only at hx ha <;> subst hx <;>
      change stepOf _ o _ = _ at hst
    · obtain ⟨σ', h', ha'⟩ := side0 o σ ha; rw [h'] at hst; cases hst; exact .inr ⟨rfl, ha'⟩
    · rw [side1] at hst; cases hst; exact absurd (show 2 = 1 from hd) (by decide)
  · rintro ⟨s, σ⟩ x' (⟨hx, ha⟩ | ⟨hx, ha⟩) - hst hd <;> simp only at hx ha <;> subst hx <;>
      change stepOf _ o _ = _ at hst
    · obtain ⟨σ', h', -⟩ := side0 o σ ha; rw [h'] at hst; cases hst; exact Nat.zero_lt_one
    · rw [side1] at hst; cases hst; exact absurd (show 2 = 1 from hd) (by decide)
  · rintro ⟨s, σ⟩ y es t z (⟨hx, ha⟩ | ⟨hx, ha⟩) - hst hd hz hs <;> simp only at hx ha <;>
      subst hx <;> change stepOf _ o _ = _ at hst
    · obtain ⟨σ', h', -⟩ := side0 o σ ha; rw [h'] at hst; cases hst
      exact absurd (show 1 = 2 from hd) (by decide)
    · rw [side1] at hst; cases hst
      exact TStep.callee_not_silentAbove (g_progress o σ ha z (side_callee ha hz.star)) hs
  · rintro ⟨s, σ⟩ y es t z es' z' (⟨hx, ha⟩ | ⟨hx, ha⟩) - hst hd hz hstz hdz <;>
      simp only at hx ha <;> subst hx <;> change stepOf _ o _ = _ at hst
    · obtain ⟨σ', h', -⟩ := side0 o σ ha; rw [h'] at hst; cases hst
      exact absurd (show 1 = 2 from hd) (by decide)
    · rw [side1] at hst; cases hst
      rw [side_stays ha (side_callee ha hz.star) hstz] at hdz; exact absurd hdz (by decide)
  · rintro ⟨s, σ⟩ y z z' (⟨hx, ha⟩ | ⟨hx, ha⟩) - hst hd hz hstz hdz <;>
      simp only at hx ha <;> subst hx <;> change stepOf _ o _ = _ at hst
    · obtain ⟨σ', h', -⟩ := side0 o σ ha; rw [h'] at hst; cases hst
      exact absurd (show 1 = 2 from hd) (by decide)
    · rw [side1] at hst; cases hst
      rw [side_stays ha (side_callee ha hz.star) hstz] at hdz; exact absurd hdz (by decide)

end LLVM2Lean.Tests.IR.Progress.Modular
