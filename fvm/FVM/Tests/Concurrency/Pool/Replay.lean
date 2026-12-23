import FVM.Libraries.Concurrency.Pool.Replay
import FVM.Tests.Concurrency.Pool.Support

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Replay`

`progT` reads its oracle at its thread's own counter (`Prog.TickLocal`, `tickLocal_T`) and draws a
choice from a part of the memory no event names; every move emits one event (`moveOkT_one`,
`moveFaultT_one`), and its run from `kT₀` ends at the main thread's fault (`faultRun_T`). Its run
re-ordered at a re-labelled oracle is tested in `FVM.Tests.Concurrency.Pool.Keyed`.

**Replaying.** From `kT₀` the main thread spawns a child and draws a bit. At `po1`, whose internal
answers are all `1`, the draw emits `(1, 1)`; the main thread then has read one answer,
the child none (`POrc.record`), and the run replays at those recorded answers, whatever the
scheduler's (`ReachMoves.replay`, `Reach.replay`). At `poT` (zeros), the run with the child's bump
too replays the same way, also by the form for admitted controls (`Reach.replay_on`), every control
admitted, and at `POrc.replay`, whose compiled form builds the oracle of each thread of the
configuration once (`POrc.replay_eq_once`: checked on the compiler's output, and by address on the
replay at `po1`); the forms of the three replay theorems stated at it apply directly
(`ReachMoves.at_replay`, `Reach.at_replay`, `Reach.at_replay_on`).

**A strict `ok`** (`progS`): `progT` with a setup instruction `draw 42` that reads its oracle at
index `5`, whatever its counter. The program fails `Prog.TickLocal` (`not_tickLocal_S`), but meets
it on the controls a run from `kT₀` has (`OkS`, `tickLocalOn_S`, `Prog.TickLocalOn`), which its
steps keep. From `kT₀` a run of `progS` replays at its recorded answers
(`Reach.replay_on`), where `Reach.replay` does not apply.
-/

namespace FVM.Tests.Concurrency.Pool.Replay

open FVM FVM.Memory FVM.Concurrency

/-! ## A choice drawn at the thread's own counter

`progT`: a thread's language state is the memory and its counter, the index of its next oracle
choice. `draw κ` emits key `κ` with a bit drawn from its oracle at the counter plus the memory's
count at key `99`, which the draw does not name, and advances the counter; `bump κ` emits key `κ`
with its count and increments it; `fail` emits key `5` and fails (undefined behaviour); a thread at
the end of its code emits key `9` and finishes. Every move emits one event (`moveOkT_one`,
`moveFaultT_one`). The program reads its oracle at its own counter (`tickLocal_T`).

From `kT₀` the main thread spawns `[0]`, which bumps key `99`; the main thread draws at key `1`,
then fails. At `poT` (zeros), the run that draws before the child's bump draws `0`
(`faultRun_T`). -/

/-- A memory: a counter per key. -/
abbrev KMem := Nat → Nat

/-- Instructions: draw a bit, bump a key's count, spawn, fail (undefined behaviour). -/
inductive TIns where
  /-- emit `κ` with a bit drawn from the oracle at the counter and the count at key `99` -/
  | draw (κ : Nat)
  /-- emit `κ` with its count, and increment it -/
  | bump (κ : Nat)
  /-- spawn a thread running `code` -/
  | spawn (code : List TIns)
  /-- emit `5` and fail: undefined behaviour -/
  | fail

/-- A thread's language state: the memory and its counter. -/
abbrev TSt := KMem × Nat

/-- The lens onto the memory component. -/
def lensT : Lens TSt KMem where
  get s := s.1
  set m s := (m, s.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- One instruction's events, end and state, the oracle answering `a` at the counter. -/
def tres (a : Nat) (s : TSt) :
    List TIns → List (Nat × Nat) × Except Bool (Next TSt KMem (List TIns) Nat) × TSt
  | [] => ([(9, 0)], .ok (.done 0), s)
  | .draw κ :: c => ([(κ, (a + s.1 99) % 2)], .ok (.cont c), (s.1, s.2 + 1))
  | .bump κ :: c =>
    ([(κ, s.1 κ)], .ok (.cont c), (fun x => if x = κ then s.1 κ + 1 else s.1 x, s.2))
  | .spawn code :: c => ([], .ok (.spawn code (s.1, 0) fun _ => c), s)
  | .fail :: _ => ([(5, 0)], .error true, s)

/-- The program: a step reads its thread's oracle at the counter. -/
def progT : Prog TSt KMem Bool (Nat × Nat) (List TIns) Nat Empty where
  L := lensT
  step _ c := fun o => ExceptT.mk fun s =>
    T.ret (tres (o.int s.2) s c).1 ((tres (o.int s.2) s c).2.1, (tres (o.int s.2) s c).2.2)
  kind e := if e then .ub else .trap

theorem run_stepT (i : Tid) (c : List TIns) (o : Orc) (s : TSt) :
    (progT.step i c).run o s =
      T.ret (tres (o.int s.2) s c).1 ((tres (o.int s.2) s c).2.1, (tres (o.int s.2) s c).2.2) :=
  rfl

theorem run_stepT' (i : Tid) (c : List TIns) (o : Orc) (m : KMem) (s : TSt) :
    (progT.step i c).run o (progT.L.set m s) =
      T.ret (tres (o.int s.2) (m, s.2) c).1
        ((tres (o.int s.2) (m, s.2) c).2.1, (tres (o.int s.2) (m, s.2) c).2.2) :=
  rfl

/-- **`progT` reads its oracle at its own counter**: a draw reads the oracle at the counter and
advances it; no other step reads the oracle. -/
theorem tickLocal_T : progT.TickLocal fun s => ⟨s.2, 0⟩ where
  set _ _ := rfl
  mono i c o s l r s₁ h kd := by
    rw [run_stepT] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    cases kd
    · rcases c with _ | ⟨_ | _ | _ | _, c⟩ <;> simp [tres]
    · exact Nat.le_refl _
  window i c o o' s l r s₁ h ho := by
    rw [run_stepT] at h ⊢
    rcases c with _ | ⟨κ | κ | code | _, c⟩
    · exact h
    · have e : o'.int s.2 = o.int s.2 := by
        simp only [T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        exact (ho .int s.2 (Nat.le_refl _) (by simp [tres])).symm
      rw [e]; exact h
    · exact h
    · exact h
    · exact h

/-! ### Every move emits one event -/

/-- `progT`'s configurations. -/
abbrev CfgT := Cfg TSt KMem (Nat × Nat) (List TIns) Nat

/-- No thread of `k` waits. -/
def NoWaitT (k : CfgT) : Prop := ∀ t th, k.get t = some th → ∀ w, th.status ≠ .blocked w

/-- A step that does not block leaves no thread waiting. -/
theorem noWait_after {k : CfgT} (hk : NoWaitT k) {i : Tid}
    {th : Thr TSt KMem (Nat × Nat) (List TIns) Nat}
    (hth : k.get i = some th) (l₁ : List (Nat × Nat)) (s' : TSt)
    (nx : Next TSt KMem (List TIns) Nat) (hnx : ∀ w, nx ≠ .block w) :
    NoWaitT (k.after progT i th l₁ s' nx) := by
  intro t th' h w hw
  rw [Cfg.get_after progT k hth] at h
  by_cases hti : t = i
  · rw [ite_eq_left hti] at h
    cases h
    cases nx with
    | block w' => exact hnx w' rfl
    | _ => cases hw
  · rw [ite_eq_right hti] at h
    cases hg : k.get t with
    | some u => rw [hg] at h; cases h; exact hk t _ hg w hw
    | none =>
      rw [hg] at h
      have hm := (Next.find?_child h).2
      cases nx with
      | spawn c₀ s₀ k => simp only [Next.child, List.mem_singleton] at hm; subst hm; cases hw
      | _ => simp [Next.child] at hm

/-- **A move without a fault emits one event, tagged with the moving thread**, and leaves no thread
waiting, from a configuration where none waits. -/
theorem moveOkT_one {po : POrc} {k k' : CfgT} {i : Tid} {l : List (Ev (Nat × Nat) Empty)}
    (hk : NoWaitT k) (h : MoveOk progT po k i l k') : NoWaitT k' ∧ ∃ x, l = [(i, x)] := by
  have hc := h.cases
  cases hc with
  | step hth hst hr hf =>
    rename_i th c l₁ nx s'
    rw [run_stepT] at hr
    simp only [T.ret.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, hnx, rfl⟩ := hr
    rcases c with _ | ⟨κ | κ | code | _, c⟩ <;>
      simp only [tres, Except.ok.injEq, reduceCtorEq] at hnx <;>
      subst hnx <;>
      exact ⟨noWait_after hk hth _ _ _ (fun w h => by cases h), _, rfl⟩
  | join hth hst => exact absurd hst (hk _ _ hth _)
  | wake hth hst => exact absurd hst (hk _ _ hth _)
  | bar hth hst => exact absurd hst (hk _ _ hth _)
  | detach hth hst => exact absurd hst (hk _ _ hth _)

/-- **A faulting move emits one event, tagged with the moving thread**, from a configuration where
no thread waits: the failing instruction's. -/
theorem moveFaultT_one {po : POrc} {k k' : CfgT} {i : Tid} {l : List (Ev (Nat × Nat) Empty)}
    {f : Fault Bool} (hk : NoWaitT k) (h : MoveFault progT po k i l f k') : ∃ x, l = [(i, x)] := by
  unfold MoveFault move at h
  cases hth : k.get i with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    dsimp only at h
    cases hst : th.status with
    | done r => rw [hst] at h; cases h
    | blocked w => exact absurd hst (hk i th hth w)
    | run c =>
      rw [hst] at h
      dsimp only at h
      rw [run_stepT] at h
      rcases c with _ | ⟨κ | κ | code | _, c⟩ <;>
        simp [tres, Cfg.answerT, Cfg.answer, Next.fault] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨_, rfl⟩

/-- The start: the main thread spawns `[0]` (which bumps key `99`), draws at key `1`, and fails. -/
def kT₀ : CfgT := Cfg.init (fun _ => 0) ((fun _ => 0), 0) [.spawn [.bump 99], .draw 1, .fail]

/-- **Along a run from `kT₀`, every move emits one event, tagged with its thread.** -/
theorem reachT_one {po : POrc} {ms : List (Tid × List (Ev (Nat × Nat) Empty))} {k : CfgT}
    (h : ReachMoves progT po kT₀ ms k) : NoWaitT k ∧ ∀ mv ∈ ms, ∃ x, mv.2 = [(mv.1, x)] := by
  induction h with
  | refl =>
    refine ⟨fun t th h w hw => ?_, fun _ h => by cases h⟩
    have hm := Cfg.get_mem h
    simp only [kT₀, Cfg.init, List.mem_singleton] at hm
    subst hm; cases hw
  | tail _ hs ih =>
    obtain ⟨hk, hms⟩ := ih
    obtain ⟨hk', x, rfl⟩ := moveOkT_one hk hs
    refine ⟨hk', fun mv hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact hms mv hm
    · rw [List.mem_singleton.mp hm]; exact ⟨x, rfl⟩

/-- Moves of one event each, tagged with their thread, are their log's events one by one. -/
theorem eq_single {ms : List (Tid × List (Ev (Nat × Nat) Empty))}
    (h : ∀ mv ∈ ms, ∃ x, mv.2 = [(mv.1, x)]) : ms = (logOf ms).map fun e => (e.1, [e]) := by
  induction ms with
  | nil => rfl
  | cons mv ms ih =>
    obtain ⟨x, hx⟩ := h mv (List.mem_cons_self ..)
    obtain ⟨t, l⟩ := mv
    simp only at hx
    subst hx
    simp only [logOf_cons, List.singleton_append, List.map_cons]
    rw [← ih fun mv' hm => h mv' (List.mem_cons_of_mem _ hm)]

/-! ### The run -/

/-- Thread `i`'s move from `k` at `po`: its events and how it ends. -/
def mvT (po : POrc) (k : CfgT) (i : Tid) :
    Option (List (Ev (Nat × Nat) Empty) × Option (Fault Bool)) :=
  match move progT po k i with
  | some (.ret l (.ok (), _)) => some (l, none)
  | some (.ret l (.error f, _)) => some (l, some f)
  | _ => none

/-- The configuration after thread `i`'s move from `k`. -/
def nxtT (po : POrc) (k : CfgT) (i : Tid) : CfgT :=
  match move progT po k i with
  | some (.ret _ (_, k')) => k'
  | _ => k

theorem moveOkT {po : POrc} {k : CfgT} {i : Tid} {l : List (Ev (Nat × Nat) Empty)}
    (h : mvT po k i = some (l, none)) : MoveOk progT po k i l (nxtT po k i) := by
  unfold mvT at h
  unfold MoveOk nxtT
  split at h
  · rename_i l' k' hm; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    rw [hm]
  · simp at h
  · cases h

theorem moveFaultT {po : POrc} {k : CfgT} {i : Tid} {l : List (Ev (Nat × Nat) Empty)}
    {f : Fault Bool}
    (h : mvT po k i = some (l, some f)) : MoveFault progT po k i l f (nxtT po k i) := by
  unfold mvT at h
  unfold MoveFault nxtT
  split at h
  · simp at h
  · rename_i l' f' k' hm; simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h; cases h; rw [hm]
  · cases h

/-- The oracle: zeros. -/
def poT : POrc := ⟨fun _ => Orc.zero, fun _ => 0⟩

/-- After the main thread's spawn. -/
def v1 := nxtT poT kT₀ .root
/-- After the main thread's draw. -/
def v2 := nxtT poT v1 .root
/-- After the child's bump. -/
def v3 := nxtT poT v2 [0]

/-- The moves before the fault: the spawn, the main thread's draw (`0`), the child's bump. -/
def msT : List (Tid × List (Ev (Nat × Nat) Empty)) :=
  [(.root, [([], .spawn [0])]), (.root, [([], .ev (1, 0))]), ([0], [([0], .ev (99, 0))])]

/-- The faulting move. -/
def mvF : Tid × List (Ev (Nat × Nat) Empty) := (.root, [([], .ev (5, 0))])

theorem runT : ReachMoves progT poT kT₀ msT v3 := by
  have h1 :=
    moveOkT (po := poT) (k := kT₀) (i := .root) (l := [([], .spawn [0])]) (by decide +kernel)
  have h2 := moveOkT (po := poT) (k := v1) (i := .root) (l := [([], .ev (1, 0))])
    (by decide +kernel)
  have h3 := moveOkT (po := poT) (k := v2) (i := [0]) (l := [([0], .ev (99, 0))])
    (by decide +kernel)
  exact ((ReachMoves.refl _ |>.tail h1).tail h2).tail h3

/-- **The run that draws before the bump ends at the main thread's failure.** -/
theorem faultRun_T : PostUB.FaultRun .stop progT poT kT₀ (logOf (msT ++ [mvF])) .root (.err true) :=
  ⟨_, v3, _, _, runT.reach, moveFaultT (l := [([], .ev (5, 0))]) (by decide +kernel), by simp [mvF]⟩

/-! ## Replaying the recorded answers -/

/-- Every internal answer `1`. -/
def po1 : POrc := ⟨fun _ => ⟨fun _ => 1, fun _ => 0⟩, fun _ => 0⟩

/-- After the main thread's spawn, at `po1`. -/
def w1 := nxtT po1 kT₀ .root
/-- After the main thread's draw, at `po1`. -/
def w2 := nxtT po1 w1 .root

/-- The spawn, then the draw, which reads `1`. -/
def ms1 : List (Tid × List (Ev (Nat × Nat) Empty)) :=
  [(.root, [([], .spawn [0])]), (.root, [([], .ev (1, 1))])]

theorem run1 : ReachMoves progT po1 kT₀ ms1 w2 := by
  have h1 :=
    moveOkT (po := po1) (k := kT₀) (i := .root) (l := [([], .spawn [0])]) (by decide +kernel)
  have h2 := moveOkT (po := po1) (k := w1) (i := .root) (l := [([], .ev (1, 1))])
    (by decide +kernel)
  exact ((ReachMoves.refl _).tail h1).tail h2

/-- The main thread read one internal answer, `1`; the child read none. -/
example : po1.record (fun s => ⟨s.2, 0⟩) w2 .root = ([1], []) ∧
    po1.record (fun s => ⟨s.2, 0⟩) w2 [0] = ([], []) := by decide +kernel

/-- **The run replays at the recorded answers**, with any scheduler's answers. -/
example : ReachMoves progT (POrc.ofList (po1.record (fun s => ⟨s.2, 0⟩) w2) [3, 1]) kT₀ ms1 w2 :=
  run1.replay tickLocal_T [3, 1]

/-- The replay answers the main thread's draw `1`, the recorded answer, and zero past it. -/
example : ((POrc.ofList (po1.record (fun s => ⟨s.2, 0⟩) w2) []).thr .root).int 0 = 1 ∧
    ((POrc.ofList (po1.record (fun s => ⟨s.2, 0⟩) w2) []).thr .root).int 1 = 0 := by
  decide +kernel

/-- **A run with two threads moving replays** at `poT`'s recorded answers (`Reach.replay`). -/
example : Reach progT (POrc.ofList (poT.record (fun s => ⟨s.2, 0⟩) v3) []) kT₀ (logOf msT) v3 :=
  runT.reach.replay tickLocal_T []

/-- **The replay from admitted controls** (`Reach.replay_on`), every control admitted: its
conditions come from those on every control (`Prog.TickLocal.tickLocalOn`, `Cfg.ctlOk_true`). -/
example : Reach progT (POrc.ofList (poT.record (fun s => ⟨s.2, 0⟩) v3) []) kT₀ (logOf msT) v3 :=
  runT.reach.replay_on tickLocal_T.tickLocalOn (Cfg.ctlOk_true _) []

/-! ### The replay in compiled code

`POrc.replay` is `POrc.ofList` of the recorded answers, so `Reach.replay` replays a run at it.
Compiled code builds the oracle of each thread of the configuration once (`POrc.replay_eq_once`,
`@[csimp]`): the compiled form of a definition that calls `POrc.replay` calls `POrc.replayOnce`
(`#guard_msgs` on the compiler's output), and two reads of the main thread's oracle in the replay
give the same object (`sameOrc` of `FVM.Tests.Concurrency.Pool.Support`, an address read in
`unsafe` code that only `#eval` runs), where
`POrc.ofList` of the same answers builds it again at each read. -/

/-- **The run with two threads moving replays at `POrc.replay`** of its recorded answers, by
`Reach.replay` (`POrc.replay` unfolds to its statement's form) and by `Reach.at_replay`. -/
example : Reach progT (poT.replay (fun s => ⟨s.2, 0⟩) v3 []) kT₀ (logOf msT) v3 :=
  runT.reach.replay tickLocal_T []

example : Reach progT (poT.replay (fun s => ⟨s.2, 0⟩) v3 []) kT₀ (logOf msT) v3 :=
  runT.reach.at_replay tickLocal_T []

/-- **Its moves replay at `POrc.replay`** (`ReachMoves.at_replay`), with any scheduler's answers. -/
example : ReachMoves progT (poT.replay (fun s => ⟨s.2, 0⟩) v3 [3, 1]) kT₀ msT v3 :=
  runT.at_replay tickLocal_T [3, 1]

/-- **And from admitted controls** (`Reach.at_replay_on`), every control admitted. -/
example : Reach progT (poT.replay (fun s => ⟨s.2, 0⟩) v3 []) kT₀ (logOf msT) v3 :=
  runT.reach.at_replay_on tickLocal_T.tickLocalOn (Cfg.ctlOk_true _) []

/-- The replay answers the main thread's draw `1`, the recorded answer, and zero past it. -/
example : ((po1.replay (fun s => ⟨s.2, 0⟩) w2 []).thr .root).int 0 = 1 ∧
    ((po1.replay (fun s => ⟨s.2, 0⟩) w2 []).thr .root).int 1 = 0 := by
  decide +kernel

/-- FVM.Concurrency.POrc.replayOnce -/
#guard_msgs (substring := true) in
set_option trace.compiler.ir.result true in
/-- The replay of `po1`'s answers read up to `w2`. -/
def replay1 (sched : List Nat) : POrc := po1.replay (fun s => ⟨s.2, 0⟩) w2 sched

#guard (List.range 3).map ((replay1 []).thr .root).int == [1, 0, 0]

/-- info: "POrc.replay: true, POrc.ofList: false" -/
#guard_msgs in
#eval s!"POrc.replay: {sameOrc (replay1 []) .root}, \
  POrc.ofList: {sameOrc (POrc.ofList (po1.record (fun s => ⟨s.2, 0⟩) w2) []) .root}"

/-! ## A strict `ok`: a setup that reads its oracle anywhere -/

/-- The controls of the threads of a run of `progS` from `kT₀`: the main thread's code and its
suffixes, and the child's. None holds the setup. -/
def OkS (c : List TIns) : Prop :=
  c = [.spawn [.bump 99], .draw 1, .fail] ∨ c = [.draw 1, .fail] ∨ c = [.fail] ∨ c = [.bump 99] ∨
    c = []

/-- `progT` with a setup: a step at the setup instruction `draw 42` reads its oracle at index `5`,
whatever its counter, emits key `42` with that bit, and does not advance the counter. Every other
control steps as `progT`'s. -/
def progS : Prog TSt KMem Bool (Nat × Nat) (List TIns) Nat Empty where
  L := lensT
  step _ c := fun o => ExceptT.mk fun s =>
    match c with
    | .draw 42 :: c' => T.ret [(42, o.int 5 % 2)] (.ok (.cont c'), s)
    | c => T.ret (tres (o.int s.2) s c).1 ((tres (o.int s.2) s c).2.1, (tres (o.int s.2) s c).2.2)
  kind e := if e then .ub else .trap

/-- From an admitted control, `progS` steps as `progT`. -/
theorem run_stepS {c : List TIns} (hc : OkS c) (i : Tid) : progS.step i c = progT.step i c := by
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **`progS` does not read its oracle at its own counter everywhere**: the setup's step does not
move the counter, so any two oracles agree on its window, yet under two of them it emits two
different bits. -/
theorem not_tickLocal_S : ¬ progS.TickLocal fun s => ⟨s.2, 0⟩ := by
  intro h
  have := h.window .root [.draw 42] Orc.zero ⟨fun _ => 1, fun _ => 0⟩ ((fun _ => 0), 0)
    [(42, 0)] (.ok (.cont [])) ((fun _ => 0), 0) (by rfl)
    (fun kd n h₁ h₂ => absurd (Nat.lt_of_le_of_lt h₁ h₂) (by cases kd <;> decide))
  cases this

/-- **On the admitted controls, `progS` reads its oracle at its own counter**, as `progT` does
(`tickLocal_T`), and its steps end at admitted controls. -/
theorem tickLocalOn_S : progS.TickLocalOn (fun s => ⟨s.2, 0⟩) OkS where
  set _ _ := rfl
  mono i c o s l r s₁ hc h := tickLocal_T.mono i c o s l r s₁ (by rw [← run_stepS hc]; exact h)
  window i c o o' s l r s₁ hc h ho := by
    rw [run_stepS hc] at h ⊢
    exact tickLocal_T.window i c o o' s l r s₁ h ho
  close i c o s l nx s₁ hc h := by
    rw [run_stepS hc, run_stepT] at h
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      simp only [tres, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq, reduceCtorEq, and_false,
        false_and] at h <;>
      obtain ⟨-, rfl, -⟩ := h <;>
      simp [Next.CtlOk, OkS]

/-- Thread `i`'s move of `progS` from `k` at `po`: its events and how it ends. -/
def mvS (po : POrc) (k : CfgT) (i : Tid) :
    Option (List (Ev (Nat × Nat) Empty) × Option (Fault Bool)) :=
  match move progS po k i with
  | some (.ret l (.ok (), _)) => some (l, none)
  | some (.ret l (.error f, _)) => some (l, some f)
  | _ => none

/-- The configuration after thread `i`'s move of `progS` from `k`. -/
def nxtS (po : POrc) (k : CfgT) (i : Tid) : CfgT :=
  match move progS po k i with
  | some (.ret _ (_, k')) => k'
  | _ => k

theorem moveOkS {po : POrc} {k : CfgT} {i : Tid} {l : List (Ev (Nat × Nat) Empty)}
    (h : mvS po k i = some (l, none)) : MoveOk progS po k i l (nxtS po k i) := by
  unfold mvS at h
  unfold MoveOk nxtS
  split at h
  · rename_i l' k' hm; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    rw [hm]
  · simp at h
  · cases h

/-- After the main thread's spawn, at `poT`. -/
def u1 := nxtS poT kT₀ .root
/-- After the main thread's draw, at `poT`. -/
def u2 := nxtS poT u1 .root

/-- The spawn, then the draw, which reads `0`. -/
theorem runS : Reach progS poT kT₀ [([], .spawn [0]), ([], .ev (1, 0))] u2 := by
  have h1 :=
    moveOkS (po := poT) (k := kT₀) (i := .root) (l := [([], .spawn [0])]) (by decide +kernel)
  have h2 := moveOkS (po := poT) (k := u1) (i := .root) (l := [([], .ev (1, 0))])
    (by decide +kernel)
  exact ((Reach.refl _).tail h1).tail h2

/-- **The replay from admitted controls** (`Reach.replay_on`) with a strict `ok`: `progS` fails
`Prog.TickLocal` (`not_tickLocal_S`), so `Reach.replay` does not apply, but its start's control is
admitted (`Cfg.init_ctlOk`), so its runs replay at their recorded answers. -/
example : Reach progS (POrc.ofList (poT.record (fun s => ⟨s.2, 0⟩) u2) [])
    kT₀ [([], .spawn [0]), ([], .ev (1, 0))] u2 :=
  runS.replay_on tickLocalOn_S (Cfg.init_ctlOk _ _ (.inl rfl)) []

end FVM.Tests.Concurrency.Pool.Replay
