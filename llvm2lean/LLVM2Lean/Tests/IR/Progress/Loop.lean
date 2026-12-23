import LLVM2Lean.Tests.IR.Progress.Programs
import LLVM2Lean.Frontend.Elab

/-!
# Tests for the per-loop `mustprogress` reading (`IR/Syntax/Loop.lean`, `IR/Progress/Loop.lean`,
`LoopMPViol`)

* **The loops of the IR**: a flagged self-loop owes progress; a flag on a branch that ends no back
  edge makes nothing owe (`stale`); the front end records the flagged latches under their new
  labels and no longer marks the function `mustprogress`; a loop with two latches owes when both
  carry the flagged `!llvm.loop` node, and its body is the natural loop of both back edges; when
  only one carries it, or the node does not refer to itself, LLVM finds no loop identifier and the
  front end records the header as open (`Module.mpOpen`): the loop owes progress under the reading
  with more UB only (`loopAtR`), and a run it blames is one the readings do not decide.
* **The violation** on the real machine, at every oracle and from every state with no active
  function: `while (n) {}` with its latch flagged, in a function that is not `mustprogress`, is a
  loop violation (`flagged_viol`, both readings), so `main` is not `SafeCallAt`; the stale flag
  gives none (`stale_ok`).
* **The measure rule** on a toy step: a terminating region beside a silent spin outside it is no
  silent run inside the region (`toy_noSilentIn`), though the run diverges silently
  (`toy_silentAbove`); with a call in every iteration, the call rule
  (`blocked_of_silentIn_measure`) gives the same (`toyC_noSilentIn`).
* **Dominance on the edges**: a claimed dominator tree that is sound but shallower than the real
  one hides no flagged loop (`flat`, `nested`; `flat_viol`).

The interpreter's verdicts on the same shapes (`ub` for a flagged spin, `timeout` for a terminating
flagged loop beside an unflagged spin) are in `LLVM2Lean/Tests/IR/Progress/Detect.lean`.
-/

namespace LLVM2Lean.Tests.IR.Progress.Loop

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Progress

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## The loops of the IR -/

/-- `entry: br %h  h: br %h` in a function that is not `mustprogress`, the self-loop's branch
flagged `llvm.loop.mustprogress`. -/
def flagged : Module := { funcs := #[fn "main" false spinBody], mpLatches := [(0, 1)] }

/-- The same, with the flag on the entry block's branch, which ends no back edge. -/
def stale : Module := { funcs := #[fn "main" false spinBody], mpLatches := [(0, 0)] }

#guard flagged.mpHeaders 0 == [1]
#guard flagged.mpLoop 0 1 == [1]
#guard flagged.owesLoopProgress
#guard !flagged.inMpLoop 0 1 0
#guard stale.mpHeaders 0 == []
#guard !stale.owesLoopProgress

theorem stale_noLoops : stale.owesLoopProgress = false := by decide

/-! ### Dominance on the function's own edges

`Func.wf` checks that a claimed dominator tree is sound, not that it is exact: a tree shallower than
the real one passes. Back edges are decided on the edges, so such a tree hides no flagged loop. -/

/-- `entry: br %h  h: br %l  l: br %h`, the latch `%l` flagged, and `%l`'s claimed immediate
dominator the entry instead of `%h` (a flat tree). -/
def flat : Module :=
  { funcs := #[fn "main" false
      #[blk none [] (br 1), blk (some 0) [] (br 2), blk (some 0) [] (br 1)]],
    mpLatches := [(0, 2)] }

#guard flat.wf matches .ok _
#guard !flat.funcs[0]!.dom 1 2
#guard flat.funcs[0]!.backEdge 2 1
#guard flat.mpHeaders 0 == [1]
#guard flat.mpLoop 0 1 == [2, 1]

theorem flat_owes : flat.owesLoopProgress = true := by decide

/-- Nested loops: `0 → 1 → 2 → 3`, `3 → 1` (taken) and `3 → 2`, the latch `3` flagged. The claimed
immediate dominators of `1`, `2`, `3` are `0`, `0`, `2`: a sound tree in which each claimed
immediate dominator is the nearest common ancestor of the block's predecessors, yet `1`'s dominance
of `3` is lost. Both back edges leave `3`, so both headers owe. -/
def nested : Module :=
  { funcs := #[fn "main" false #[blk none [] (br 1), blk (some 0) [] (br 2), blk (some 0) [] (br 3),
      blk (some 2) [] (.condBr (.const (.int 1 1)) ⟨1, []⟩ ⟨2, []⟩)]],
    mpLatches := [(0, 3)] }

#guard nested.wf matches .ok _
#guard !nested.funcs[0]!.dom 1 3
#guard nested.funcs[0]!.backEdge 3 1 && nested.funcs[0]!.backEdge 3 2
#guard nested.mpHeaders 0 == [1, 2]
#guard (nested.mpLoop 0 1).length == 3
#guard nested.inMpLoop 0 1 1 && nested.inMpLoop 0 1 2 && nested.inMpLoop 0 1 3

theorem nested_outer_owes : (nested.mpHeaders 0).contains 1 = true := by decide

/-- Elaborate `.ll` text (the tests' sources state no target). -/
def elabSrc (src : String) : Module :=
  (Frontend.elaborateText src).toOption.getD {}

/-- A C11 `for` loop: its latch's branch flagged. -/
def c11Src : String := "
define void @f(i32 %n) {
entry:
  br label %l
l:
  %i = phi i32 [0, %entry], [%j, %l]
  %j = add i32 %i, 1
  %c = icmp slt i32 %j, %n
  br i1 %c, label %l, label %e, !llvm.loop !0
e:
  ret void
}
!0 = distinct !{!0, !1}
!1 = !{!\"llvm.loop.mustprogress\"}"

-- The function is not made `mustprogress`; its latch (label 1, after the entry) is recorded.
#guard !(elabSrc c11Src).funcs[0]!.attrs.mustprogress
#guard (elabSrc c11Src).mpLatches == [(0, 1)]
#guard (elabSrc c11Src).mpLoop 0 1 == [1]

/-- A loop with two latches, both carrying the flagged loop identifier `!0`. -/
def twoLatchSrc : String := "
define void @f(i32 %x) {
entry:
  br label %h
h:
  %c = icmp eq i32 %x, 0
  br i1 %c, label %a, label %b
a:
  br label %h, !llvm.loop !0
b:
  %d = icmp eq i32 %x, 1
  br i1 %d, label %h, label %e, !llvm.loop !0
e:
  ret void
}
!0 = distinct !{!0, !1}
!1 = !{!\"llvm.loop.mustprogress\"}"

/-- `%a` carries the flagged node and `%b` none, or another node: LLVM's `Loop::getLoopID` finds no
loop identifier; LangRef does not say. -/
def oneLatchSrc : String := twoLatchSrc.replace "br i1 %d, label %h, label %e, !llvm.loop !0"
  "br i1 %d, label %h, label %e"
def otherLatchSrc : String := twoLatchSrc.replace "br i1 %d, label %h, label %e, !llvm.loop !0"
  "br i1 %d, label %h, label %e, !llvm.loop !2" ++ "\n!2 = distinct !{!2, !1}"
-- The module elaborates; the header (label 1) is open: no decided loop, an open one.
#guard (elabSrc oneLatchSrc).mpOpen == [(0, 1)]
#guard (elabSrc oneLatchSrc).mpHeaders 0 == []
#guard (elabSrc oneLatchSrc).openHeaders 0 == [1]
#guard (elabSrc oneLatchSrc).openLoop 0 1 == (elabSrc twoLatchSrc).mpLoop 0 1
#guard (elabSrc otherLatchSrc).mpOpen == [(0, 1)]
#guard (elabSrc otherLatchSrc).mpHeaders 0 == []
#guard (elabSrc twoLatchSrc).mpOpen == []
-- A flagged node whose first operand is not itself: LangRef says it must be, and LLVM's
-- `Loop::getLoopID` finds no loop identifier.
def notSelfSrc : String := (twoLatchSrc.replace "!0 = distinct !{!0, !1}" "!0 = distinct !{!2, !1}") ++
  "\n!2 = !{}"
#guard (elabSrc notSelfSrc).mpOpen == [(0, 1)]
#guard (elabSrc notSelfSrc).mpHeaders 0 == []
-- In a `mustprogress` function every loop owes progress: no identifier is needed, nothing is open.
#guard (elabSrc (oneLatchSrc.replace "define void @f(i32 %x) {"
  "define void @f(i32 %x) mustprogress {")).mpOpen == []

/-- The label of the first `ret` block of the first definition (the elaborator numbers blocks in
reverse post-order, so a diamond's labels are not the source order). -/
def retLabel (m : Module) : Nat :=
  (m.funcs[0]!.blocks.findIdx? fun b => b.term matches .ret _).getD 0

-- The flagged identifier on both latches makes the loop of `%h` owe; its body is `%h` and both
-- latches, not the entry or the exit.
#guard (elabSrc twoLatchSrc).mpHeaders 0 == [1, 1]
#guard (elabSrc twoLatchSrc).mpLatches.length == 2
#guard ((elabSrc twoLatchSrc).mpLoop 0 1).length == 3
#guard !(elabSrc twoLatchSrc).inMpLoop 0 1 0
#guard !(elabSrc twoLatchSrc).inMpLoop 0 1 (retLabel (elabSrc twoLatchSrc))

/-! ## The violation -/

/-- Two silent steps enter the loop; the loop state recurs after one silent step at its depth,
in the loop. -/
theorem flagged_lasso (o : Orc) (σ : St) (hσ : σ.active = []) :
    ∃ y, TStep.silentAbove? (stepOf flagged o) cfgDepth 0 2 (.call (callOf 0) [], σ) = some y ∧
      y.1 = .exec (.fn (frame 0 1 0)) [] ∧
      silentWhile? (stepOf flagged o) cfgDepth (loopAt flagged 1 1) 1 1 y = some y := by
  obtain ⟨M, tk, A, L, eh, acts, ae, na, tg, hd⟩ := σ
  simp only at hσ; subst hσ
  exact ⟨_, rfl, rfl, rfl⟩

/-- **`while (n) {}` with a flagged latch, in a function that is not `mustprogress`, is a loop
violation**, under both readings. -/
theorem flagged_viol (o : Orc) (σ : St) (hσ : σ.active = []) (rd : Excuse) :
    LoopMPViol {} flagged o rd (.call (callOf 0) [], σ) := by
  obtain ⟨⟨s, σ'⟩, h₁, rfl, h₃⟩ := flagged_lasso o σ hσ
  have hb := not_blocked_of_cycle (st := stepOf flagged o) (dep := cfgDepth)
    (exempt := (mpAt flagged · · = false)) (rd := rd) (y := (.exec (.fn (frame 0 1 0)) [], σ'))
    Nat.one_pos (silentWhile?_spec h₃).1
  exact ⟨1, 1, [], _, TStep.star_of_silentAbove? h₁, Nat.le_refl _,
    (silentIn_of_cycle Nat.one_pos h₃).mono fun z hz =>
      ⟨loopAtR_of_loopAt hz, progAt_eq_false rfl z⟩, hb⟩

/-- ... so `main` is not `SafeCallAt`. -/
theorem flagged_not_safe (σ : St) (hσ : σ.active = []) : ¬ SafeCallAt {} flagged (callOf 0) σ :=
  fun h => (h Orc.zero).1 (.inr (.inr (.inl (flagged_viol Orc.zero σ hσ .direct))))

/-- The flat tree's spin: two silent steps enter the loop; the loop state recurs after two silent
steps at its depth, in the loop of `h`. -/
theorem flat_lasso (o : Orc) (σ : St) (hσ : σ.active = []) :
    ∃ y, TStep.silentAbove? (stepOf flat o) cfgDepth 0 2 (.call (callOf 0) [], σ) = some y ∧
      y.1 = .exec (.fn (frame 0 1 0)) [] ∧
      silentWhile? (stepOf flat o) cfgDepth (loopAt flat 1 1) 1 2 y = some y := by
  obtain ⟨M, tk, A, L, eh, acts, ae, na, tg, hd⟩ := σ
  simp only at hσ; subst hσ
  exact ⟨_, rfl, rfl, rfl⟩

/-- **The flat tree's flagged spin is a loop violation**: the spin `h → l → h` stays in the loop of
`h`, whose back edge the flat tree does not show. -/
theorem flat_viol (o : Orc) (σ : St) (hσ : σ.active = []) (rd : Excuse) :
    LoopMPViol {} flat o rd (.call (callOf 0) [], σ) := by
  obtain ⟨⟨s, σ'⟩, h₁, rfl, h₃⟩ := flat_lasso o σ hσ
  have hb := not_blocked_of_cycle (st := stepOf flat o) (dep := cfgDepth)
    (exempt := (mpAt flat · · = false)) (rd := rd) (y := (.exec (.fn (frame 0 1 0)) [], σ'))
    (by decide : 0 < 2) (silentWhile?_spec h₃).1
  exact ⟨1, 1, [], _, TStep.star_of_silentAbove? h₁, Nat.le_refl _,
    (silentIn_of_cycle (by decide : 0 < 2) h₃).mono fun z hz =>
      ⟨loopAtR_of_loopAt hz, progAt_eq_false rfl z⟩, hb⟩

/-- **A flag on a branch that ends no back edge makes nothing owe.** -/
theorem stale_ok (o : Orc) (x : MCfg) (rd : Excuse) : ¬ LoopMPViol {} stale o rd x :=
  noLoopMPViol_of_noLoops stale_noLoops

/-! ## The measure rule, on a toy step

States are counters at depth `1`. From `n + 1` the step goes to `n`; `0` spins on itself. The
region is the positive counters: a loop that ends, beside a silent spin outside it. -/

/-- The toy step. -/
def toy : TStep Unit Nat Unit := fun n => ([], .inl (n - 1))

/-- **No silent run inside the region**, by the measure `n`. -/
theorem toy_noSilentIn (n : Nat) : ¬ SilentIn toy (fun _ => 1) 1 (0 < ·) n :=
  noSilentIn_of_measure (fun _ => True) id (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => rfl)
    (fun x x' _ _ hP hs _ => by
      have hx : 0 < x := hP
      simp [toy] at hs
      subst hs
      show x - 1 < x
      omega) n trivial (Nat.le_refl _)

/-- ... though the run diverges silently. -/
theorem toy_silentAbove (n : Nat) : TStep.SilentAbove toy (fun _ => 1) 1 n :=
  TStep.SilentAbove.coinduct toy (fun _ => 1) 1 (fun _ => True)
    (fun x _ => ⟨x - 1, rfl, Nat.le_refl _, trivial⟩) n trivial

/-! ## The measure rule with calls, on a toy step

States `(n, c)`, at depth `1` when `c = 0` (the loop's own frame) and `2` otherwise (a callee). From
`(n + 1, 0)` the loop calls; the callee returns to `(n, 0)`; `(0, c)` spins outside the region.
The region is the positive counters: every iteration is a call, and the measure decreases across
it (`blocked_of_silentIn_measure`'s `hret`). -/

/-- The toy step with calls. -/
def toyC : TStep Unit (Nat × Nat) Unit
  | (n + 1, 0) => ([], .inl (n + 1, 1))
  | (n + 1, _ + 1) => ([], .inl (n, 0))
  | (0, c) => ([], .inl (0, c))

/-- Its depths. -/
def toyDep (x : Nat × Nat) : Nat := if x.2 = 0 then 1 else 2

theorem toyDep_pos (x : Nat × Nat) : 1 ≤ toyDep x := by unfold toyDep; split <;> omega

theorem toyC_upByOne : TStep.UpByOne toyC toyDep := fun x x' _ _ => by
  have h₁ : toyDep x' ≤ 2 := by unfold toyDep; split <;> omega
  have h₂ := toyDep_pos x
  omega

/-- Inside the callee, the run returns at once: a stretch above depth `2` stays at its start. -/
theorem toyC_starAbove {n : Nat} {y z : Nat × Nat} {t : List Unit}
    (h : TStep.StarAbove toyC toyDep 2 y t z) (hy : y = (n + 1, 1)) : z = (n + 1, 1) := by
  revert hy
  induction h with
  | refl => exact id
  | snoc y' z t es _ hs hk ih =>
    intro hy
    have := ih hy
    subst this
    rw [show toyC (n + 1, 1) = ([], .inl (n, 0)) from rfl] at hs
    cases hs
    simp [toyDep] at hk

/-- **No silent run inside the region**, though every iteration calls, by the measure `n`. -/
theorem toyC_noSilentIn (x : Nat × Nat) : ¬ SilentIn toyC toyDep 1 (fun y => 0 < y.1) x := by
  intro hsil
  obtain ⟨_, _, _, _, _, _, hn, _⟩ :=
    blocked_of_silentIn_measure (exempt := fun _ _ => False) (rd := .direct) toyC_upByOne
      (fun _ => True) (·.1) (fun _ _ _ _ _ => trivial)
      (fun x x' _ hd hp hs hd' _ => by
        obtain ⟨n, c⟩ := x
        cases n with
        | zero => simp at hp
        | succ n =>
          cases c with
          | zero =>
            rw [show toyC (n + 1, 0) = ([], .inl (n + 1, 1)) from rfl] at hs
            cases hs
            simp [toyDep] at hd'
          | succ c => simp [toyDep] at hd)
      (fun x _ hd hp hst => by
        obtain ⟨x', hs, hk, -⟩ := hst.step
        obtain ⟨n, c⟩ := x
        cases n with
        | zero => simp at hp
        | succ n =>
          cases c with
          | zero => simp [toyDep] at hd
          | succ c =>
            rw [show toyC (n + 1, c + 1) = ([], .inl (n, 0)) from rfl] at hs
            cases hs
            simp [toyDep] at hk)
      (fun x y z z' _ hd hp hs _ _ hz hs' _ _ => by
        obtain ⟨n, c⟩ := x
        cases n with
        | zero => simp at hp
        | succ n =>
          cases c with
          | zero =>
            rw [show toyC (n + 1, 0) = ([], .inl (n + 1, 1)) from rfl] at hs
            cases hs
            have := toyC_starAbove hz rfl
            subst this
            rw [show toyC (n + 1, 1) = ([], .inl (n, 0)) from rfl] at hs'
            cases hs'
            show n < n + 1
            omega
          | succ c => simp [toyDep] at hd)
      x trivial (toyDep_pos x) hsil
  exact hn

end LLVM2Lean.Tests.IR.Progress.Loop
