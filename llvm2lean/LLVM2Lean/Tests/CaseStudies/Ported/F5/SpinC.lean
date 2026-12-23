import LLVM2Lean.Tests.CaseStudies.F5.SpinC
import LLVM2Lean.Tests.CaseStudies.Kit.Progress.Common
import LLVM2Lean.ProofKit.Eval.Diag

/-! # Ported F5 `spin_c`: the lasso by `kernel_rfl`

`spin_c_diverges` and `spin_c_no_mp_viol` hold from every state of the six-block shape, with the
memory contents, the internal oracle and every other field of the state free. The original
computed the run's lasso (`spin_lasso`) by the elaborator's `rfl` at 4000000 heartbeats; here each
of its eight facts is one `kernel_rfl` (`LLVM2Lean/ProofKit/Eval/Diag.lean`), which only the kernel checks:
the run never reads the free variables. The configurations are named by the computation that
reaches them (`after`, `next`). The divergence and the absence of a violation follow from the
lasso as in the original (the kit in `Kit/Progress`). -/

open LLVM2Lean FVM LLVM2Lean.IR CaseStudies.Kit.Progress

namespace CaseStudies.Ported.F5.SpinC

open CaseStudies.F5.SpinC (spinMod)

/-- The runs are the main thread's. -/
local instance : Who := Who.main

/-- The machine at oracles `o`. -/
abbrev step (o : Orc) : TStep Event MCfg MEnd := SemM.machineStep (sem {} spinMod) o

/-- The start configuration: the call of `main(1, argv)` from a state of the six-block shape. -/
abbrev x0 (b0 b1 b2 b3 b4 b5 : BlockMeta) (C : Mem.Contents)
    (F : List Frame) (u pk mk : Nat) (tk : Ticks) (A : Addrs) (eh : List Ptr) (ae : ExitState)
    (na : Nat) (tg : Bool) (hd : List (BlockId × List Root)) (off : BitVec 64) : MCfg :=
  (.call (mainCall 1 off) [], stAt (memAt b0 b1 b2 b3 b4 b5 C F u pk mk) tk A eh ae na tg hd)

/-- No activation of `x` owes progress (its depth is at most 4). -/
def owesNone (x : MCfg) : Bool :=
  decide (cfgDepth x ≤ 4) && (List.range 5).all fun k => mpAt spinMod k x == false

theorem owesNone_spec {x : MCfg} {k : Nat} (h : owesNone x = true) (hk : k ≤ cfgDepth x) :
    mpAt spinMod k x = false := by
  simp only [owesNone, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at h
  simpa using h.2 k (by omega)

/-- The configuration `n` silent steps from `x` (`x` if the run leaves the silent prefix). -/
abbrev after (o : Orc) (n : Nat) (x : MCfg) : MCfg :=
  (TStep.silentAbove? (step o) cfgDepth 0 n x).getD x

/-- The configuration one step from `x` (`x` if the run ends there). -/
abbrev next (o : Orc) (x : MCfg) : MCfg :=
  match step o x with
  | (_, .inl x') => x'
  | _ => x

section
variable (oi : Oracle) (b0 b1 b2 b3 b4 b5 : BlockMeta) (C : Mem.Contents)
  (F : List Frame) (u pk mk : Nat) (tk : Ticks) (A : Addrs) (eh : List Ptr) (ae : ExitState)
  (na : Nat) (tg : Bool) (hd : List (BlockId × List Root)) (off : BitVec 64)

/-- **The run of `main(1, argv)`**: six silent steps to the `putchar` frame `x6`, its step to
`x7`, two silent steps to the loop block `y`, which steps silently to itself; no activation owes
progress along the way. -/
theorem spin_lasso : ∃ x6 es x7 y,
    TStep.silentAbove? (step (orc0 oi)) cfgDepth 0 6
      (x0 b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off) = some x6 ∧
    step (orc0 oi) x6 = (es, .inl x7) ∧
    TStep.silentAbove? (step (orc0 oi)) cfgDepth 0 2 x7 = some y ∧
    step (orc0 oi) y = ([], .inl y) ∧
    allAlong (step (orc0 oi)) owesNone 6 (x0 b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off)
      = true ∧ owesNone x6 = true ∧ allAlong (step (orc0 oi)) owesNone 2 x7 = true ∧
    owesNone y = true := by
  let x6 := after (orc0 oi) 6 (x0 b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off)
  let x7 := next (orc0 oi) x6
  refine ⟨x6, (step (orc0 oi) x6).1, x7, after (orc0 oi) 2 x7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    <;> kernel_rfl

/-- **`spin_c_diverges`: the run of `main(1, argv)` diverges** (an infinite step sequence), at
every oracle whose environment answers are `0`, from every state of the six-block shape. -/
theorem spin_c_diverges :
    TStep.Diverges (step (orc0 oi)) (x0 b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off) := by
  obtain ⟨x6, es, x7, y, h₁, h₂, h₃, h₄, -⟩ :=
    spin_lasso oi b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off
  have hsil : TStep.SilentForever (step (orc0 oi)) y :=
    TStep.silentForever_of_cycle (dep := cfgDepth) (n := 1) Nat.one_pos
      (TStep.silentAbove?_succ.mpr ⟨y, h₄, Nat.zero_le _, rfl⟩)
  exact Kit.Progress.TStep.Star.diverges ((TStep.star_of_silentAbove? h₁).trans
    (TStep.Star.next _ _ _ _ _ h₂ (TStep.star_of_silentAbove? h₃)))
    (Kit.Progress.TStep.SilentForever.diverges hsil)

/-- **`spin_c_no_mp_viol`: the run has no `mustprogress` violation**, of a function or of a loop,
under both carve-out readings: every configuration it reaches is on the lasso, where no activation
owes progress, and no loop owes progress (no latch carries `llvm.loop.mustprogress`). -/
theorem spin_c_no_mp_viol (rd : Excuse) :
    ¬ MPViol {} spinMod (orc0 oi) rd (x0 b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off) ∧
      ¬ LoopMPViol {} spinMod (orc0 oi) rd (x0 b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off) := by
  refine ⟨?_, noLoopMPViol_of_noLoops (Module.owesLoopProgress_of_nil rfl)⟩
  obtain ⟨x6, es, x7, y, h₁, h₂, h₃, h₄, a₁, a₂, a₃, a₄⟩ :=
    spin_lasso oi b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off
  refine noMPViol_of_not_mp fun t x k hs hk => owesNone_spec ?_ hk
  rcases TStep.star_cases_silent h₁ hs with ⟨i, hi, hx⟩ | ⟨t₁, hs₁⟩
  · exact allAlong_spec a₁ hi hx
  rcases TStep.star_cases_step h₂ hs₁ with rfl | ⟨t₂, hs₂⟩
  · exact a₂
  rcases TStep.star_cases_silent h₃ hs₂ with ⟨i, hi, hx⟩ | ⟨t₃, hs₃⟩
  · exact allAlong_spec a₃ hi hx
  rw [TStep.star_self_loop h₄ hs₃]; exact a₄

/-- The frame-blind rule flags the same run: the loop is a silent divergence. -/
theorem spin_c_frameBlind :
    TStep.ReachesSilentDiv (step (orc0 oi)) (x0 b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off) := by
  obtain ⟨x6, es, x7, y, h₁, h₂, h₃, h₄, -⟩ :=
    spin_lasso oi b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off
  exact ⟨_, y, (TStep.star_of_silentAbove? h₁).trans
      (TStep.Star.next _ _ _ _ _ h₂ (TStep.star_of_silentAbove? h₃)),
    TStep.silentForever_of_cycle (dep := cfgDepth) (n := 1) Nat.one_pos
      (TStep.silentAbove?_succ.mpr ⟨y, h₄, Nat.zero_le _, rfl⟩)⟩

end

section PortCheck
example : type_of% @CaseStudies.F5.SpinC.spin_lasso = type_of% @spin_lasso := rfl
example : type_of% @CaseStudies.F5.SpinC.spin_c_diverges = type_of% @spin_c_diverges := rfl
example : type_of% @CaseStudies.F5.SpinC.spin_c_no_mp_viol = type_of% @spin_c_no_mp_viol := rfl
example : type_of% @CaseStudies.F5.SpinC.spin_c_frameBlind = type_of% @spin_c_frameBlind := rfl
end PortCheck

end CaseStudies.Ported.F5.SpinC
