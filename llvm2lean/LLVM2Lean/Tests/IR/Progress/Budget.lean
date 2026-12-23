import LLVM2Lean.Tests.IR.Progress.Programs
import LLVM2Lean.IR.Progress.Budget
import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Sem.Exec

/-!
# Tests for `LLVM2Lean.IR.Progress.Budget`

* **The interpreter** (`#guard`s on `.ll` text, IR costs: an `alloca` is charged its size): a
  recursion of depth 4 with a 16-byte `alloca` per frame needs 64 bytes; it returns under a budget
  of 64 and without one, and overflows under 63. An unbounded recursion overflows any budget, and
  without one it runs on. A recursion passing a 64-byte struct by value is charged its copies
  (`byvalDown`): it fits in 320 bytes, no longer in the 64 its `alloca` alone needs. An `alloca`
  too large to place overflows a budget it exceeds, since its charge comes before its placement,
  and ends in `oom` without a budget or under one with room for it (`huge`); a small `alloca`
  under a budget is placed (`small`). A call's two copies are charged together, before either is
  placed: the call that overflows has made no copy (`twoCopies`, `blocksAtEnd`); a call gives its
  copies' bytes back when it returns (`twoCalls`), an external callee's included (`extCopies`).
* **The theorems** (on IR syntax, kernel-checked at every oracle; frames cost 16 bytes,
  `FrameCost.x86`, and nothing else is charged, so no step reads an oracle):
  - `dn`: `f(true)` calls `f(false)`, which returns: peak 32. It is `SafeCallAt` without a budget
    (`dn_safe`) and fits in 32 bytes (`dn_bound`), so it is `SafeCallWithinAt` 32 by the lifting
    (`dn_within`), and `SafeCallAt` again by the converse. Under 16 bytes it overflows, so it is not
    `SafeCallWithinAt` 16 (`dn_not_within`).
  - `recMod`: `f` calls itself forever. Under a budget of 40 its run ends in `stackOverflow` at
    every oracle, which `SafeCallAt` allows (`rec_safe_budgeted`) and
    `SafeCallWithinAt` does not (`rec_not_within`).
* **Without a budget no run ends in `stackOverflow`** (`not_haltsOverflow`), even the endless
  recursion's (`rec_unbounded`).
-/

namespace LLVM2Lean.Tests.IR.Progress.Budget

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Progress
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## The interpreter -/

/-- The outcome of `@main` after at most `fuel` machine steps under `cfg` at the zero oracle;
`none` if the fuel runs out. -/
def runMain (cfg : SemCfg) (src : String) (fuel : Nat := 100000) :
    Except String (Option (Except Outcome Ret)) := do
  let m ← Frontend.elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
  match (Exec.run cfg m (Exec.callSetup m f []) Orc.zero (fun () _ _ => ()) fuel ()).1 with
  | .done _ (r, _) => return some r
  | .outOfFuel .. => return none
  | .stuck _ => throw "stuck"

/-- Whether the run returned. -/
def returns : Except String (Option (Except Outcome Ret)) → Bool
  | .ok (some (.ok _)) => true
  | _ => false

/-- Whether the run ended in a stack overflow. -/
def overflows : Except String (Option (Except Outcome Ret)) → Bool
  | .ok (some (.error .stackOverflow)) => true
  | _ => false

/-- Whether the run ran out of memory (no admissible address). -/
def ooms : Except String (Option (Except Outcome Ret)) → Bool
  | .ok (some (.error .oom)) => true
  | _ => false

/-- Whether the run was still going when the fuel ran out. -/
def runsOn : Except String (Option (Except Outcome Ret)) → Bool
  | .ok none => true
  | _ => false

/-- `f(3)`: four frames of a 16-byte `alloca` each. -/
def down : String := "
define void @f(i32 %n) {
entry:
  %p = alloca [16 x i8], align 16
  %c = icmp eq i32 %n, 0
  br i1 %c, label %done, label %rec
rec:
  %m = sub i32 %n, 1
  call void @f(i32 %m)
  br label %done
done:
  ret void
}
define i32 @main() {
  call void @f(i32 3)
  ret i32 0
}"

#guard returns (runMain {} down)
#guard returns (runMain { budget := some 64 } down)
#guard overflows (runMain { budget := some 63 } down)

/-- `f()` calls itself forever, with a 16-byte `alloca` per frame. -/
def forever : String := "
define void @f() {
  %p = alloca [16 x i8], align 16
  call void @f()
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}"

#guard overflows (runMain { budget := some 1024 } forever)
-- Without a budget it never overflows: after 10000 steps it still runs.
#guard runsOn (runMain {} forever 10000)

/-- An `alloca` of `2 ^ 48` bytes, which no address below the target's bound (`2 ^ 47`) holds.
Its charge comes before its placement (`allocaStep`), so under an 8 MiB budget its run ends in
`stackOverflow`, which `SafeCallWithinAt` rules out. Without a budget, or under one with room for it,
the placement fails: `oom`. -/
def huge : String := "
define i32 @main() {
  %p = alloca [281474976710656 x i8], align 16
  ret i32 0
}"

#guard overflows (runMain { budget := some 8388608 } huge)
#guard ooms (runMain {} huge)
#guard ooms (runMain { budget := some (2 ^ 49) } huge)

/-- One 16-byte `alloca`. -/
def small : String := "
define i32 @main() {
  %p = alloca [16 x i8], align 16
  ret i32 0
}"

-- Under a budget it fits in, the charge passes and the block is placed.
#guard returns (runMain { budget := some 16 } small)

/-- `f(3)` passes a 64-byte struct by value down four frames: each call's `byval` copy is charged
by the call before the callee is entered (`chargeCopies`), 4 × 64 bytes, on top of `main`'s 64-byte
`alloca`: 320 bytes. Uncharged copies would need only the `alloca`'s 64. -/
def byvalDown : String := "
define void @f(ptr byval([64 x i8]) align 8 %s, i32 %n) {
entry:
  %c = icmp eq i32 %n, 0
  br i1 %c, label %done, label %rec
rec:
  %m = sub i32 %n, 1
  call void @f(ptr byval([64 x i8]) align 8 %s, i32 %m)
  br label %done
done:
  ret void
}
define i32 @main() {
  %a = alloca [64 x i8], align 8
  call void @f(ptr byval([64 x i8]) align 8 %a, i32 3)
  ret i32 0
}"

#guard returns (runMain {} byvalDown)
#guard returns (runMain { budget := some 320 } byvalDown)
#guard overflows (runMain { budget := some 319 } byvalDown)
-- The budget the uncharged copies fitted in now overflows.
#guard overflows (runMain { budget := some 64 } byvalDown)
-- A backend cost model charges no copy (`byvalBytes` is 0 under `FrameCost.x86`): its `sf`/`extra`
-- must include them. With both 0, as here, the copies count nowhere: only the five 8-byte return
-- addresses (`main`'s and four of `f`'s) are charged.
#guard returns (runMain { budget := some 40, cost := FrameCost.x86 (fun _ => 0) (fun _ => 0) }
  byvalDown)
#guard overflows (runMain { budget := some 39, cost := FrameCost.x86 (fun _ => 0) (fun _ => 0) }
  byvalDown)

/-- `g` takes two 64-byte structs by value: with `main`'s 64-byte `alloca`, 192 bytes. Both copies
are charged to the call (192 returns, 191 overflows). -/
def twoCopies : String := "
define void @g(ptr byval([64 x i8]) align 8 %x, ptr byval([64 x i8]) align 8 %y) {
  ret void
}
define i32 @main() {
  %a = alloca [64 x i8], align 8
  call void @g(ptr byval([64 x i8]) align 8 %a, ptr byval([64 x i8]) align 8 %a)
  ret i32 0
}"

#guard returns (runMain { budget := some 192 } twoCopies)
#guard overflows (runMain { budget := some 191 } twoCopies)
#guard overflows (runMain { budget := some 128 } twoCopies)

/-- The number of blocks the memory holds at the end of `@main`'s run under `cfg` at the zero
oracle (the block array only grows: a freed block keeps its id). -/
def blocksAtEnd (cfg : SemCfg) (src : String) (fuel : Nat := 100000) : Except String Nat := do
  let m ← Frontend.elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
  match (Exec.run cfg m (Exec.callSetup m f []) Orc.zero (fun () _ _ => ()) fuel ()).1 with
  | .done _ (_, s) => return s.mem.blocks.size
  | .outOfFuel .. => throw "out of fuel"
  | .stuck _ => throw "stuck"

/-- `twoCopies` without its call. -/
def twoCopiesNoCall : String := "
define void @g(ptr byval([64 x i8]) align 8 %x, ptr byval([64 x i8]) align 8 %y) {
  ret void
}
define i32 @main() {
  %a = alloca [64 x i8], align 8
  ret i32 0
}"

-- **The charge comes before any copy is placed**: under 128 bytes each copy fits beside the
-- `alloca`, not both, and the call that overflows has made no block beyond the `alloca`'s; the call
-- that returns made its two copies.
#guard (blocksAtEnd { budget := some 128 } twoCopiesNoCall).toOption.isSome &&
  (blocksAtEnd { budget := some 128 } twoCopies).toOption ==
    (blocksAtEnd { budget := some 128 } twoCopiesNoCall).toOption
#guard (blocksAtEnd { budget := some 192 } twoCopiesNoCall).toOption.isSome &&
  (blocksAtEnd { budget := some 192 } twoCopies).toOption ==
    ((blocksAtEnd { budget := some 192 } twoCopiesNoCall).toOption.map (· + 2))

/-- Two calls in a row, each with a 64-byte copy: the first call gives its copy's bytes back when
it returns (`releaseCopies`), so the second fits in the same 128 bytes. -/
def twoCalls : String := "
define void @g(ptr byval([64 x i8]) align 8 %x) {
  ret void
}
define i32 @main() {
  %a = alloca [64 x i8], align 8
  call void @g(ptr byval([64 x i8]) align 8 %a)
  call void @g(ptr byval([64 x i8]) align 8 %a)
  ret i32 0
}"

#guard returns (runMain { budget := some 128 } twoCalls)
#guard overflows (runMain { budget := some 127 } twoCalls)

/-- A copy passed to a declaration is charged too, and given back when the call returns. -/
def extCopies : String := "
declare void @ext(ptr byval([64 x i8]) align 8)
define i32 @main() {
  %a = alloca [64 x i8], align 8
  call void @ext(ptr byval([64 x i8]) align 8 %a)
  call void @ext(ptr byval([64 x i8]) align 8 %a)
  ret i32 0
}"

#guard returns (runMain { budget := some 128 } extCopies)
#guard overflows (runMain { budget := some 127 } extCopies)

/-! ## The theorems on small modules -/

/-- Frames cost 16 bytes (8 of frame, 8 of return address); `alloca`s are not charged. -/
def cfgX : SemCfg := { cost := FrameCost.x86 (fun _ => 8) (fun _ => 0) }

/-- The step sequence under budget `B`. -/
abbrev stepB (m : Module) (b : Nat) (o : Orc) : TStep Event MCfg MEnd :=
  SemM.machineStep (sem (cfgX.withBudget (some b)) m) o

/-- The step sequence without a budget. -/
abbrev stepU (m : Module) (o : Orc) : TStep Event MCfg MEnd := SemM.machineStep (sem cfgX m) o

def s0 : St := { mem := Mem.empty }

/-! ### Peeling a run -/

section Peel
variable {E S R : Type} {st : TStep E S R} {x x₁ y : S} {es t : List E} {r r' : R}

theorem star_step (h : st x = (es, .inl x₁)) (hs : TStep.Star st x t y) :
    y = x ∨ ∃ t', TStep.Star st x₁ t' y := by
  cases hs with
  | refl => exact .inl rfl
  | next _ x' _ es' t' hst hs' => rw [h] at hst; cases hst; exact .inr ⟨_, hs'⟩

theorem star_last (h : st x = (es, .inr r)) (hs : TStep.Star st x t y) : y = x := by
  cases hs with
  | refl => rfl
  | next _ _ _ _ _ hst _ => rw [h] at hst; cases hst

theorem halts_step (h : st x = (es, .inl x₁)) (hh : TStep.Halts st x t r) :
    ∃ t', TStep.Halts st x₁ t' r :=
  TStep.Halts.of_star (TStep.Star.single h) hh

end Peel

/-! ### A recursion that fits: `f(true)` calls `f(false)` -/

def i1 : Ty := .int 1
def fTy : FnTy := ⟨[i1], .void, false⟩

/-- `call void @f(i1 b)`. -/
def callF (b : Bool) : Call :=
  { callee := .defined 0, fty := fTy, args := [⟨i1, .const (.int 1 (if b then 1#1 else 0#1)), {}⟩] }

/-- `define void @f(i1 %c) { br i1 %c, label %rec, label %done
rec: call void @f(i1 false); br label %done  done: ret void }`. -/
def fDown : Func :=
  { name := "f", ty := fTy, blocks := #[
    { idom := none, inherit := 0, params := [i1], insts := [],
      term := .condBr (.loc 0) ⟨1, []⟩ ⟨2, []⟩ },
    { idom := some 0, inherit := 1, params := [], insts := [.call (callF false)],
      term := .br ⟨2, []⟩ },
    { idom := some 0, inherit := 1, params := [], insts := [], term := .ret none }] }

def dn : Module := { funcs := #[fDown] }

/-- The call `f(true)`. -/
def dnCall : CallTarget := { code := .fn 0, args := [.int 1 (.val 1#1)] }

/-- **The run of `f(true)` without a budget**, at every oracle: ten silent steps, a return, peak
32 bytes throughout. -/
theorem dn_run (o : Orc) : ∃ (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ : MCfg) (s : St),
    stepU dn o (.call dnCall [], s0) = ([], .inl x₁) ∧ stepU dn o x₁ = ([], .inl x₂) ∧
    stepU dn o x₂ = ([], .inl x₃) ∧ stepU dn o x₃ = ([], .inl x₄) ∧
    stepU dn o x₄ = ([], .inl x₅) ∧ stepU dn o x₅ = ([], .inl x₆) ∧
    stepU dn o x₆ = ([], .inl x₇) ∧ stepU dn o x₇ = ([], .inl x₈) ∧
    stepU dn o x₈ = ([], .inl x₉) ∧ stepU dn o x₉ = ([], .inr (.ok (.ret .unit), s)) ∧
    x₁.2.mem.peak ≤ 32 ∧ x₂.2.mem.peak ≤ 32 ∧ x₃.2.mem.peak ≤ 32 ∧ x₄.2.mem.peak ≤ 32 ∧
    x₅.2.mem.peak ≤ 32 ∧ x₆.2.mem.peak ≤ 32 ∧ x₇.2.mem.peak ≤ 32 ∧ x₈.2.mem.peak ≤ 32 ∧
    x₉.2.mem.peak ≤ 32 ∧ s.mem.peak ≤ 32 :=
  ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

theorem dn_halts (o : Orc) :
    ∃ s, (stepU dn o).Halts (.call dnCall [], s0) [] (.ok (.ret .unit), s) := by
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, s, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, -⟩ :=
    dn_run o
  exact ⟨s, .next _ _ _ _ _ h₀ <| .next _ _ _ _ _ h₁ <| .next _ _ _ _ _ h₂ <|
    .next _ _ _ _ _ h₃ <| .next _ _ _ _ _ h₄ <| .next _ _ _ _ _ h₅ <| .next _ _ _ _ _ h₆ <|
    .next _ _ _ _ _ h₇ <| .next _ _ _ _ _ h₈ <| .ret _ _ _ h₉⟩

/-- `f(true)` is safe without a budget (total correctness: it returns at every oracle). -/
theorem dn_safe : SafeCallAt cfgX dn dnCall s0 := by
  apply safeCallAt_of_wp_total
  intro o
  obtain ⟨s, hh⟩ := dn_halts o
  rw [SemM.wp_eq, ← Module.call, llvm_callBig_run_eq, TStep.run_of_halts _ hh]
  trivial

/-- **`f(true)` fits in 32 bytes**: every configuration of its run and its end. -/
theorem dn_bound : StackBound cfgX dn 32 (.call dnCall [], s0) where
  reach o t x hs := by
    obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, s, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉,
      p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, -⟩ := dn_run o
    rcases star_step h₀ hs with rfl | ⟨_, hs⟩; · decide
    rcases star_step h₁ hs with rfl | ⟨_, hs⟩; · exact p₁
    rcases star_step h₂ hs with rfl | ⟨_, hs⟩; · exact p₂
    rcases star_step h₃ hs with rfl | ⟨_, hs⟩; · exact p₃
    rcases star_step h₄ hs with rfl | ⟨_, hs⟩; · exact p₄
    rcases star_step h₅ hs with rfl | ⟨_, hs⟩; · exact p₅
    rcases star_step h₆ hs with rfl | ⟨_, hs⟩; · exact p₆
    rcases star_step h₇ hs with rfl | ⟨_, hs⟩; · exact p₇
    rcases star_step h₈ hs with rfl | ⟨_, hs⟩; · exact p₈
    rw [star_last h₉ hs]; exact p₉
  halts o t r hh := by
    obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, s, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉,
      -, -, -, -, -, -, -, -, -, ps⟩ := dn_run o
    obtain ⟨_, hh⟩ := halts_step h₀ hh
    obtain ⟨_, hh⟩ := halts_step h₁ hh
    obtain ⟨_, hh⟩ := halts_step h₂ hh
    obtain ⟨_, hh⟩ := halts_step h₃ hh
    obtain ⟨_, hh⟩ := halts_step h₄ hh
    obtain ⟨_, hh⟩ := halts_step h₅ hh
    obtain ⟨_, hh⟩ := halts_step h₆ hh
    obtain ⟨_, hh⟩ := halts_step h₇ hh
    obtain ⟨_, hh⟩ := halts_step h₈ hh
    rw [TStep.Halts.eq_of_step hh h₉]
    exact ps

/-- **Lifting**: `f(true)` is safe within 32 bytes. -/
theorem dn_within : SafeCallWithinAt cfgX 32 dn dnCall s0 :=
  safeCallWithinAt_of_safeCallAt rfl dn_safe dn_bound

/-- ... and the converse gives back the unbounded claim. -/
example : SafeCallAt cfgX dn dnCall s0 := dn_within.safeCallAt rfl

/-- **Under 16 bytes `f(true)` overflows** at its call of `f(false)` (at the zero oracle), so it
is not safe within 16 bytes. -/
theorem dn_not_within : ¬ SafeCallWithinAt cfgX 16 dn dnCall s0 := fun h =>
  h.2 Orc.zero ⟨_, _, .next _ _ _ _ _ rfl <| .next _ _ _ _ _ rfl <| .next _ _ _ _ _ rfl <|
    .ret _ _ _ rfl⟩

/-! ### A recursion that overflows every budget -/

/-- `define void @f() { call void @f(); ret void }`. -/
def recMod : Module := { funcs := #[fn "f" false (callBody 0)] }

/-- Under a budget of 40 bytes, at every oracle, the third frame's push overflows. -/
theorem rec_halts (o : Orc) :
    ∃ t s, (stepB recMod 40 o).Halts (.call (callOf 0) [], s0) t (.error .stackOverflow, s) :=
  ⟨_, _, .next _ _ _ _ _ rfl <| .next _ _ _ _ _ rfl <| .next _ _ _ _ _ rfl <|
    .next _ _ _ _ _ rfl <| .ret _ _ _ rfl⟩

/-- **`SafeCallAt` allows the overflow, budget or not** (docs: termination and progress, "The stack
never runs out"): the budgeted run ends in `stackOverflow`, which is not a bad outcome. -/
theorem rec_safe_budgeted : SafeCallAt (cfgX.withBudget (some 40)) recMod (callOf 0) s0 := by
  apply safeCallAt_of_wp_total
  intro o
  obtain ⟨t, s, hh⟩ := rec_halts o
  rw [SemM.wp_eq, ← Module.call, llvm_callBig_run_eq, TStep.run_of_halts _ hh]
  exact ⟨rfl, rfl⟩

/-- **`SafeCallWithinAt` does not.** -/
theorem rec_not_within : ¬ SafeCallWithinAt cfgX 40 recMod (callOf 0) s0 := fun h =>
  let ⟨t, s, hh⟩ := rec_halts Orc.zero
  h.2 Orc.zero ⟨t, s, hh⟩

/-- **Without a budget the endless recursion never overflows** (`not_haltsOverflow`): the
budget, not the semantics, is what ends it. -/
theorem rec_unbounded (o : Orc) : ¬ HaltsOverflow cfgX recMod o (.call (callOf 0) [], s0) :=
  not_haltsOverflow rfl _ _ _

end LLVM2Lean.Tests.IR.Progress.Budget
