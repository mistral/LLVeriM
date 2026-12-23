import LLVM2Lean.Tests.IR.Progress.Programs

/-!
# The carve-out chain `mp → mp → non-mp spin` on the LLVM machine

(docs: readings of LangRef, "The two readings of the mustprogress carve-out")

```llvm
define void @f() mustprogress { call void @g(); ret void }
define void @g() mustprogress { call void @h(); ret void }
define void @h()              { entry: br %l  l: br %l }
```

On the real frames, at every oracle and from every state with no active function:

* **literal reading** (only the direct callee excuses): the program has
  `mustprogress` UB, and the activation to blame is exactly `f`'s, at depth 1
  (`chain_blame_literal`): `g` is excused by its direct callee `h`, `h` owes nothing;
* **transitive reading**: no activation is in violation (`chain_ok_trans`);
* the modular rule's call-site obligation for `f`'s call of `g` is false under the literal reading
  (`f_hcall_fails_literal`): `g`'s own guarantee (grade 2, "OK modulo the carve-out") does not
  compose;
* blame reads the activation at each depth, so `f` is blamed from every state of the run, also
  where it is suspended under `g` and `h` (`f_blamed_suspended`).
-/

namespace LLVM2Lean.Tests.IR.Progress.Chain

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Progress

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

def chain : Module :=
  { funcs := #[fn "f" true (callBody 1), fn "g" true (callBody 2), fn "h" false spinBody] }

/-- `f` suspended in its call of `g`, and `g` in its call of `h`. -/
abbrev Fs : CallFrame := .fn (frame 0 0 0 (callSite 1))
abbrev Gs : CallFrame := .fn (frame 1 0 0 (callSite 2))

abbrev C0 : MState CallTarget CallFrame Ret := .call (callOf 0) []
abbrev C1 : MState CallTarget CallFrame Ret := .exec (.fn (frame 0 0 0)) []
abbrev C2 : MState CallTarget CallFrame Ret := .call (callOf 1) [Fs]
abbrev C3 : MState CallTarget CallFrame Ret := .exec (.fn (frame 1 0 0)) [Fs]
abbrev C4 : MState CallTarget CallFrame Ret := .call (callOf 2) [Gs, Fs]
abbrev C5 : MState CallTarget CallFrame Ret := .exec (.fn (frame 2 0 0)) [Gs, Fs]
abbrev C6 : MState CallTarget CallFrame Ret := .exec (.fn (frame 2 1 0)) [Gs, Fs]

/-- The configurations the run reaches, with the active functions they imply. -/
def Shape (s : MState CallTarget CallFrame Ret) : Prop :=
  s = C0 ∨ s = C1 ∨ s = C2 ∨ s = C3 ∨ s = C4 ∨ s = C5 ∨ s = C6

/-- A reachable configuration: a shape, in a state whose active list is the shape's. -/
def Reach (x : MCfg) : Prop := Shape x.1 ∧ x.2.active = activeFns x.1

/-- A state, with its active list made explicit (the call steps iterate over it). -/
theorem St.eta (σ : St) : σ = ⟨σ.mem, σ.ticks, σ.addrs, σ.active, σ.eh, σ.acts, σ.atexit, σ.nextAct, σ.tagged, σ.envHeld, σ.envKept, σ.deferWhy, σ.spawned, σ.os, σ.sig⟩ := rfl

section Steps
variable (o : Orc) (σ : St)

/-- The three call steps need the active list; the others hold in every state. -/
theorem step0 (h : σ.active = []) : ∃ σ', stepOf chain o (C0, σ) =
    ([], .inl (C1, σ')) ∧ σ'.active = [0] := by
  rw [St.eta σ, h]; exact ⟨_, rfl, rfl⟩
theorem step1 : stepOf chain o (C1, σ) = ([], .inl (C2, σ)) := rfl
theorem step2 (h : σ.active = [0]) : ∃ σ', stepOf chain o (C2, σ) =
    ([], .inl (C3, σ')) ∧ σ'.active = [1, 0] := by
  rw [St.eta σ, h]; exact ⟨_, rfl, rfl⟩
theorem step3 : stepOf chain o (C3, σ) = ([], .inl (C4, σ)) := rfl
theorem step4 (h : σ.active = [1, 0]) : ∃ σ', stepOf chain o (C4, σ) =
    ([], .inl (C5, σ')) ∧ σ'.active = [2, 1, 0] := by
  rw [St.eta σ, h]; exact ⟨_, rfl, rfl⟩
theorem step5 : stepOf chain o (C5, σ) = ([], .inl (C6, σ)) := rfl
theorem step6 : stepOf chain o (C6, σ) = ([], .inl (C6, σ)) := rfl

end Steps

theorem reach {o : Orc} {x y : MCfg} {t : List Event} (hs : (stepOf chain o).Star x t y)
    (hx : Reach x) : Reach y := by
  refine TStep.Star.inv ?_ hs hx
  rintro ⟨s, σ⟩ x' es ⟨hsh, ha⟩ h
  simp only at hsh ha
  rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨σ', h', ha'⟩ := step0 o σ ha; rw [h'] at h; cases h; exact ⟨by simp [Shape], ha'⟩
  · rw [step1] at h; cases h; exact ⟨by simp [Shape], ha⟩
  · obtain ⟨σ', h', ha'⟩ := step2 o σ ha; rw [h'] at h; cases h; exact ⟨by simp [Shape], ha'⟩
  · rw [step3] at h; cases h; exact ⟨by simp [Shape], ha⟩
  · obtain ⟨σ', h', ha'⟩ := step4 o σ ha; rw [h'] at h; cases h; exact ⟨by simp [Shape], ha'⟩
  · rw [step5] at h; cases h; exact ⟨by simp [Shape], ha⟩
  · rw [step6] at h; cases h; exact ⟨by simp [Shape], ha⟩

/-- Only `f` (depth 1) and `g` (depth 2) owe progress. -/
theorem owes_shape {s : MState CallTarget CallFrame Ret} (σ : St) (hs : Shape s) {k : Nat}
    (hk : k ≤ s.depth) (h : mpAt chain k (s, σ) = true) : k = 1 ∨ k = 2 := by
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hk <;>
    obtain _ | _ | _ | _ | k := k <;> first | omega | exact .inl rfl | exact .inr rfl |
      exact (bool_ne rfl h).elim

/-- Only `h` (depth 3) excuses. -/
theorem nonMP_shape {s : MState CallTarget CallFrame Ret} (σ : St) (hs : Shape s) {d : Nat}
    (hd : d ≤ s.depth) (h1 : 1 ≤ d) (h : mpAt chain d (s, σ) = false) : d = 3 := by
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hd <;>
    obtain _ | _ | _ | _ | d := d <;> first | omega | rfl | exact (bool_ne h rfl).elim

/-! ## Lassos -/

/-- From `f`'s running state the run is silent forever, never below depth 1. -/
theorem f_silent (o : Orc) (σ : St) (h : σ.active = [0]) :
    (stepOf chain o).SilentAbove cfgDepth 1 (C1, σ) := by
  rw [St.eta σ, h]
  obtain ⟨y, h₁, h₂⟩ : ∃ y, TStep.silentAbove? (stepOf chain o) cfgDepth 1 5
      (C1, ⟨σ.mem, σ.ticks, σ.addrs, [0], σ.eh, σ.acts, σ.atexit, σ.nextAct, σ.tagged, σ.envHeld, σ.envKept, σ.deferWhy, σ.spawned, σ.os, σ.sig⟩) = some y ∧
      TStep.silentAbove? (stepOf chain o) cfgDepth 1 1 y = some y := ⟨_, rfl, rfl⟩
  exact TStep.silentAbove_of_lasso h₁ Nat.one_pos h₂

/-- `h`'s loop never returns. -/
theorem h_div (o : Orc) (σ : St) : (stepOf chain o).DivAbove cfgDepth 3 (C6, σ) :=
  TStep.DivAbove.coinduct _ _ 3 (fun x => x.1 = C6) (fun ⟨s, σ'⟩ h => by
    simp only at h; subst h; exact ⟨(C6, σ'), [], step6 o σ', Nat.le_refl _, rfl⟩) _ rfl

/-- Every reachable configuration reaches `h`'s loop, silently. -/
theorem reach_h (o : Orc) {x : MCfg} (hx : Reach x) : ∃ σ', (stepOf chain o).Star x [] (C6, σ') := by
  have from4 : ∀ σ : St, σ.active = [1, 0] → ∃ σ', (stepOf chain o).Star (C4, σ) [] (C6, σ') :=
    fun σ h => by
      obtain ⟨σ₅, h₄, -⟩ := step4 o σ h
      exact ⟨σ₅, (TStep.Star.single h₄).trans (TStep.Star.single (step5 o σ₅))⟩
  have from2 : ∀ σ : St, σ.active = [0] → ∃ σ', (stepOf chain o).Star (C2, σ) [] (C6, σ') :=
    fun σ h => by
      obtain ⟨σ₃, h₂, ha⟩ := step2 o σ h
      obtain ⟨σ', h'⟩ := from4 σ₃ ha
      exact ⟨σ', (TStep.Star.single h₂).trans ((TStep.Star.single (step3 o σ₃)).trans h')⟩
  obtain ⟨s, σ⟩ := x
  obtain ⟨hsh, ha⟩ := hx
  simp only at hsh ha
  rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨σ₁, h₀, ha₁⟩ := step0 o σ ha
    obtain ⟨σ', h'⟩ := from2 σ₁ ha₁
    exact ⟨σ', (TStep.Star.single h₀).trans ((TStep.Star.single (step1 o σ₁)).trans h')⟩
  · obtain ⟨σ', h'⟩ := from2 σ ha
    exact ⟨σ', (TStep.Star.single (step1 o σ)).trans h'⟩
  · exact from2 σ ha
  · obtain ⟨σ', h'⟩ := from4 σ ha
    exact ⟨σ', (TStep.Star.single (step3 o σ)).trans h'⟩
  · exact from4 σ ha
  · exact ⟨σ, TStep.Star.single (step5 o σ)⟩
  · exact ⟨σ, .refl _⟩

/-- **`h` excuses every activation below it under the transitive reading, and `g` under both**:
from any reachable configuration the run reaches `h`'s loop, at depth 3, which is not
`mustprogress` and never returns. -/
theorem blocked (o : Orc) {x : MCfg} (hx : Reach x) {rd : Excuse} {k : Nat}
    (hk : rd.Covers k 3) :
    (stepOf chain o).Excused cfgDepth (mpAt chain · · = false) rd k x := by
  obtain ⟨σ', h⟩ := reach_h o hx
  exact ⟨[], (C6, σ'), 3, h, hk, Nat.le_refl _, rfl, h_div o σ'⟩

/-- **`f` is not excused under the literal reading**: its direct callee `g` owes progress. -/
theorem f_not_blocked_literal (o : Orc) {x : MCfg} (hx : Reach x) :
    ¬ (stepOf chain o).Excused cfgDepth (mpAt chain · · = false) .direct 1 x := by
  rintro ⟨t, ⟨s, σ'⟩, d, hs, hd, hdy, hc, -⟩
  simp only [Excuse.covers_direct] at hd; subst hd
  exact absurd (nonMP_shape σ' (reach hs hx).1 hdy (by decide) hc) (by decide)

/-! ## Blame -/

/-- **Literal reading: UB, and exactly `f`'s activation is to blame** (`chain_blame_literal`). -/
theorem chain_blame_literal (o : Orc) (σ : St) (hσ : σ.active = []) :
    MPViol {} chain o .direct (C0, σ) ∧
      ∀ k, ActMPViol {} chain o .direct k (C0, σ) ↔ k = 1 := by
  obtain ⟨σ₁, h₀, ha⟩ := step0 o σ hσ
  have hr₁ : Reach (C1, σ₁) := ⟨.inr (.inl rfl), ha⟩
  have hf : ActMPViol {} chain o .direct 1 (C0, σ) :=
    ⟨[], (C1, σ₁), TStep.Star.single h₀, Nat.le_refl _, rfl,
      quietAbove_of_noProg rfl (f_silent o σ₁ ha), f_not_blocked_literal o hr₁⟩
  refine ⟨mpViol_iff_act.mpr ⟨1, hf⟩, fun k => ⟨?_, fun h => h ▸ hf⟩⟩
  rintro ⟨t, ⟨s, σ'⟩, hs, hk, hm, -, hb⟩
  have hr := reach hs ⟨.inl rfl, hσ⟩
  rcases owes_shape σ' hr.1 hk hm with rfl | rfl
  · rfl
  · exact absurd (blocked o hr (by simp)) hb

/-- **Blame also starts where `f` is suspended**: from `h`'s loop, `f`'s activation at depth 1 is
in violation (the events before do not matter: here there are none). -/
theorem f_blamed_suspended (o : Orc) (σ : St) (hσ : σ.active = []) :
    ∃ σ', (stepOf chain o).Star (C0, σ) [] (C6, σ') ∧
      (stepOf chain o).SilentAbove cfgDepth 1 (C6, σ') ∧
      ¬ (stepOf chain o).Excused cfgDepth (mpAt chain · · = false) .direct 1 (C6, σ') := by
  obtain ⟨σ', h⟩ := reach_h o (x := (C0, σ)) ⟨.inl rfl, hσ⟩
  have hr : Reach (C6, σ') := reach h ⟨.inl rfl, hσ⟩
  refine ⟨σ', h, ?_, f_not_blocked_literal o hr⟩
  exact TStep.SilentAbove.coinduct _ _ 1 (fun x => x.1 = C6) (fun ⟨s, σ''⟩ h => by
    simp only at h; subst h; exact ⟨(C6, σ''), step6 o σ'', (show 1 ≤ 3 by decide), rfl⟩) _ rfl

/-- **Transitive reading: no activation is in violation** (`chain_ok_trans`). -/
theorem chain_ok_trans (o : Orc) (σ : St) (hσ : σ.active = []) :
    ¬ MPViol {} chain o .transitive (C0, σ) := by
  refine noMPViol_of_frameOK fun t ⟨s, σ'⟩ k hs hk hm _ => ?_
  have hr := reach hs ⟨.inl rfl, hσ⟩
  rcases owes_shape σ' hr.1 hk hm with rfl | rfl <;> exact blocked o hr (by simp)

/-- ... and both readings agree that the run diverges silently (frame-blind). -/
theorem chain_frameBlind (o : Orc) (σ : St) (hσ : σ.active = []) :
    (stepOf chain o).ReachesSilentDiv (C0, σ) :=
  (chain_blame_literal o σ hσ).1.mpViolation

/-! ## The call-site obligation does not compose under the literal reading -/

/-- **`f`'s call of `g` defeats the modular rule's call obligation under the literal reading**
(`f_hcall_fails_literal`): `g` hangs silently above depth 2, yet the call is not
excused at depth 1. Under the transitive reading `g`'s own `FrameOK` discharges it
(`f_hcall_trans`). -/
theorem f_hcall_fails_literal (o : Orc) (σ : St) (h : σ.active = [0]) :
    (stepOf chain o).SilentAbove cfgDepth 2 (C2, σ) ∧
      ¬ (stepOf chain o).Excused cfgDepth (mpAt chain · · = false) .direct 1 (C2, σ) := by
  refine ⟨?_, f_not_blocked_literal o ⟨.inr (.inr (.inl rfl)), h⟩⟩
  rw [St.eta σ, h]
  obtain ⟨y, h₁, h₂⟩ : ∃ y, TStep.silentAbove? (stepOf chain o) cfgDepth 2 4
      (C2, ⟨σ.mem, σ.ticks, σ.addrs, [0], σ.eh, σ.acts, σ.atexit, σ.nextAct, σ.tagged, σ.envHeld, σ.envKept, σ.deferWhy, σ.spawned, σ.os, σ.sig⟩) = some y ∧
      TStep.silentAbove? (stepOf chain o) cfgDepth 2 1 y = some y := ⟨_, rfl, rfl⟩
  exact TStep.silentAbove_of_lasso h₁ Nat.one_pos h₂

theorem f_hcall_trans (o : Orc) (σ : St) (h : σ.active = [0])
    (hs : (stepOf chain o).SilentAbove cfgDepth 2 (C2, σ)) :
    (stepOf chain o).Excused cfgDepth (mpAt chain · · = false) .transitive 1 (C2, σ) :=
  TStep.callee_frameOK_transitive (fun _ => blocked o ⟨.inr (.inr (.inl rfl)), h⟩ (by simp)) hs

end LLVM2Lean.Tests.IR.Progress.Chain
