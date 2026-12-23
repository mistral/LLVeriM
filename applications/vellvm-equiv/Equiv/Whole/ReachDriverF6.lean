import Equiv.Whole.RelF6Lock
import Equiv.Whole.WalkStepF6
import Equiv.Whole.F6Mutations

/-!
# Carrying `R_F6 … wild` along a straight-line prefix to a reached position

**Gap**. `R_F6` at a position in the middle of a block is
produced only inside the lock (`RelF6Lock.blockLockF6_of_steps`, `walk_ok6W`), starting from an entry
(`GlueF6Step.R_F6_main_entry0`). No lemma carried `R_F6 … wild` along a concrete prefix of a block's code
to a given `Reach6` position. So a rule-6 instance of a clause of `R_F6 … true` at a reached
mid-block state (a g7*/g8* probe after its `inttoptr`, `store`, `memcpy`, …) could not be stated.

**The driver.**
* `reach_driver6`: from `R_F6R … wild` at `x` and a prefix `pre` of `x`'s code with no user call,
  the class step `WalkStep6 … wild` and `RunHypF6 p` give a position `x'` after the prefix with
  `R_F6R … wild` at `x'`, unless LLVM2Lean's rest of the block is UB. `RunHypF6` refutes
  `blk_walk6`'s excused alternative (`runHypF6_not_bad6`), and Vellvm's UB alternative is
  weakened to its LLVM2Lean half, which a concrete run refutes by evaluation.
* `reach_driver6_at`: the same conclusion at a given position `y`, when `y` is the only position after
  the prefix (`hpin`). On a concrete program `hpin` follows from F6's determinism (`F6.vstep6_det`)
  once no path from `x` reaches another position with code `rest` and the same callers. In the
  g7*/g8* entry blocks this holds for any nonempty `rest`, because they end in a `br` to `ret`-only
  blocks. `rest = []` does not work this way, because the `ret` blocks' code is `[]` too.
* `reach_driver6_entry`: the same, starting from an F6a entry `R_F6 … false` (`R_F6_main_entry0`).

The step premise is `WalkStep6 … wild`. At `wild := true` it is `WalkStepF6.walk_step6` from the
class rows of `GlueF6Full.StepParts6F` (its `op`…`otherIntr` fields), so a reached instance through
the driver is conditional on those rows until they are proved.

**Per head**. `reach_driver6_pre`,
`reach_driver6_pre_at` and `reach_driver6_pre_entry` are the three drivers with the step premise
`PreSteps6 … wild pre`: every head of `pre` is not a user call and lies in some class `P` whose
`WalkStepF6.WalkStep6On P wild` is given. So a reached instance needs only the class steps its
prefix meets (for `g7_roundtrip.ll` up to its `load`: `AllocaStep6`, `PtrOpStep6`, `StoreStep6`,
`LoadStep6`; `ReachDriverF6PerHeadExamples`), not the whole `WalkStep6`. They go through
`walkSteps6_R` (`WalkStep6On` iterated over the prefix). The three drivers
above keep their statements and are corollaries: `preSteps6_of_walkStep6` turns `WalkStep6 … wild`
and `nUCalls pre = 0` into `PreSteps6 … wild pre` (at the trivial class, `walkStep6On_true`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 RunHypF6)
open Equiv.Whole.GlueF6Step (R_F6R ExcusedV6)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.WalkStepF6 (WalkStep6On)
open Equiv.Whole.RelF6Lock (Mid6 WalkStep6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.ReachDriverF6

section Driver
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **Every head of `pre` has a class step**: it is not a user call, and some class `P` holds of it
whose `WalkStep6On P wild` is given. -/
def PreSteps6 (wild : Bool) (pre : code dtyp) : Prop :=
  ∀ i ∈ pre, Equiv.Whole.RelF4.isUCall i = false ∧
    ∃ P : Equiv.Whole.RunHypF3.VInstrT → Prop, WalkStep6On p ws m F genv o P wild ∧ P i

/-- **The walk over a straight-line prefix**: `WalkStep6On` iterated over
the heads of `pre`. The ok outcome is `WalkStep6On`'s at the end of `pre`, plus `Reach6` there. -/
theorem walkSteps6 {wild : Bool} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl)
    (hLib : LibTable (Equiv.Corr.lower p) F genv) :
    ∀ (pre c : code dtyp) {μ : MemMap} {x : VPos}, PreSteps6 p ws m F genv o wild pre →
    SegAt F cv x → GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
    GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem →
    Reach6 p F x → Mid6 p m F genv o μ x w d cv cl wild → x.top.code = pre ++ c →
    (∃ μ' x', μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      Reach6 p F x' ∧ Mid6 p m F genv o μ' x' w d cv cl wild) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r →
        IntrUbLaw r → ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    ExcusedV6 (Equiv.Corr.lower p) F x cv := by
  intro pre
  induction pre with
  | nil =>
    intro c μ x _ hS _ _ hR hM hc
    exact .inl ⟨μ, x, MemMap.Le.refl μ, .refl x, rfl, Equiv.Whole.RunHypF3.LogExt.refl _, hc, hS, hR, hM⟩
  | cons i pre ih =>
    intro c μ x hPre hS hG hGL hR hM hc
    obtain ⟨hnc, P, hW, hP⟩ := hPre i (List.mem_cons_self ..)
    rcases hW hH hS hG hGL hLib hR hM i (pre ++ c) hc hnc hP with
      ⟨μ1, x1, hle, hst, hcal, hlog, hc1, hS1, hM1⟩ | hub | hex
    · have hR1 := Equiv.Whole.F6Mutations.Reach6.steps hR hst
      rcases ih c (fun j hj => hPre j (List.mem_cons_of_mem _ hj)) hS1
          (Equiv.Whole.RelF4.globalsInv_mono hle hG) (GlueF4.globalsLogInv_mono hle hGL) hR1 hM1 hc1 with
        ⟨μ2, x2, hle2, hst2, hcal2, hlog2, hc2, hS2, hR2, hM2⟩ | hub | ⟨y, hy, hSy, hBy⟩
      · exact .inl ⟨μ2, x2, hle.trans hle2, Equiv.Whole.F6Mutations.vsteps6_trans hst hst2, hcal2.trans hcal,
          hlog.trans hlog2, hc2, hS2, hR2, hM2⟩
      · exact .inr (.inl hub)
      · exact .inr (.inr ⟨y, Equiv.Whole.F6Mutations.vsteps6_trans hst hy, hSy, hBy⟩)
    · exact .inr (.inl hub)
    · exact .inr (.inr hex)

/-- **The walk on `R_F6R`**: from an `R_F6R … wild` position whose code is
`pre ++ c`, with a class step for every head of `pre`, the walk reaches an `R_F6R … wild` position at
code `c` by `VSteps6`, or the segment is UB, or excused from `x`. A block entry (`AtBlockF6`) is first
moved to its middle by `RelF6Lock.atBlock_mid6`. -/
theorem walkSteps6_R {wild : Bool} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : GlueF6Step.R_F6R p ws m F genv o μ x cv cl wild) (pre c : code dtyp)
    (hPre : PreSteps6 p ws m F genv o wild pre) (hc : x.top.code = pre ++ c) :
    (∃ μ' x', μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧
      GlueF6Step.R_F6R p ws m F genv o μ' x' cv cl wild) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r →
        IntrUbLaw r → ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    ExcusedV6 (Equiv.Corr.lower p) F x cv := by
  obtain ⟨⟨hS, d, w, hH, hG, hGL, hLib, hA⟩, hR⟩ := h
  have hM : Mid6 p m F genv o μ x w d cv cl wild := by
    rcases hA with hA | hM
    · exact Equiv.Whole.RelF6Lock.atBlock_mid6Os _ ws m F genv o hH hA
    · exact hM
  rcases walkSteps6 p ws m F genv o hH hLib pre c hPre hS hG hGL hR hM hc with
    ⟨μ', x', hle, hst, hcal, hlog, hc', hS', hR', hM'⟩ | hub | hex
  · exact .inl ⟨μ', x', hle, hst, hcal, hlog, hc',
      ⟨⟨hS', d, w, hH, Equiv.Whole.RelF4.globalsInv_mono hle hG, GlueF4.globalsLogInv_mono hle hGL, hLib,
        .inr hM'⟩, hR'⟩⟩
  · exact .inr (.inl hub)
  · exact .inr (.inr hex)

/-- **`WalkStep6` gives a class step for every head of a call-free prefix**: at the trivial class
(`walkStep6On_true`), and `nUCalls pre = 0` says no head is a user call. -/
theorem preSteps6_of_walkStep6 {wild : Bool} (hW : WalkStep6 p ws m F genv o wild) {pre : code dtyp}
    (hnc : Equiv.Whole.RelF4.nUCalls pre = 0) : PreSteps6 p ws m F genv o wild pre := by
  intro i hi
  refine ⟨?_, fun _ => True, (Equiv.Whole.WalkStepF6.walkStep6On_true p ws m F genv o).2 hW, trivial⟩
  unfold Equiv.Whole.RelF4.nUCalls at hnc
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hnc
  simpa using hnc i hi

/-- **The per-head driver**: `R_F6R … wild` at `x` is carried over a prefix `pre` of `x`'s code to a
position `x'` of F6's machine whose code is `rest`, at some `μ' ≥ μ`, given a class step for every head
of `pre` (`PreSteps6`). The alternative is that LLVM2Lean's rest of the block is UB. `RunHypF6 p`
refutes `walkSteps6_R`'s excused alternative, and Vellvm's UB alternative is weakened to its LLVM2Lean
half. -/
theorem reach_driver6_pre {wild : Bool} (hrun : RunHypF6 p)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (hR : R_F6R p ws m F genv o μ x cv cl wild)
    (pre rest : code dtyp) (hcode : x.top.code = pre ++ rest)
    (hPre : PreSteps6 p ws m F genv o wild pre) :
    (∃ μ' x', μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      x'.top.code = rest ∧ R_F6R p ws m F genv o μ' x' cv cl wild) ∨
    (∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) := by
  rcases walkSteps6_R p ws m F genv o hR pre rest hPre hcode with
    ⟨μ', x', hμ, hxx, hcx, -, hcode', hR'⟩ | ⟨-, msg', s', -, hL⟩ | ⟨y, hy, -, hb⟩
  · exact .inl ⟨μ', x', hμ, hxx, hcx, hcode', hR'⟩
  · exact .inr ⟨msg', s', hL⟩
  · exact absurd hb (Equiv.Whole.GlueF6Step.runHypF6_not_bad6 hrun
      (Equiv.Whole.F6Mutations.Reach6.steps hR.2 hy))

/-- **The per-head driver at a given position** `y` (`reach_driver6_at` with `PreSteps6`). -/
theorem reach_driver6_pre_at {wild : Bool} (hrun : RunHypF6 p)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (hR : R_F6R p ws m F genv o μ x cv cl wild)
    (pre rest : code dtyp) (hcode : x.top.code = pre ++ rest)
    (hPre : PreSteps6 p ws m F genv o wild pre) (y : VPos)
    (hpin : ∀ x', VSteps6 (Equiv.Corr.lower p) F x x' → x'.callers = x.callers →
      x'.top.code = rest → x' = y) :
    (∃ μ', μ.Le μ' ∧ R_F6R p ws m F genv o μ' y cv cl wild) ∨
    (∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) := by
  rcases reach_driver6_pre p ws m F genv o hrun hR pre rest hcode hPre with
    ⟨μ', x', hμ, hxx, hcx, hcode', hR'⟩ | hub
  · obtain rfl := hpin x' hxx hcx hcode'
    exact .inl ⟨μ', hμ, hR'⟩
  · exact .inr hub

/-- **The per-head driver from an F6a entry** (`reach_driver6_entry` with `PreSteps6`). -/
theorem reach_driver6_pre_entry {wild : Bool} (hrun : RunHypF6 p)
    {μ0 : MemMap} {x0 : VPos} {cv : SegV} {cl : SegL}
    (hE : Equiv.Whole.RelF6.R_F6 (Equiv.Corr.lower p) ws m F genv o μ0 x0 cv cl)
    (hx0 : Reach6 p F x0)
    (pre rest : code dtyp) (hcode : x0.top.code = pre ++ rest)
    (hPre : PreSteps6 p ws m F genv o wild pre) (y : VPos)
    (hpin : ∀ x', VSteps6 (Equiv.Corr.lower p) F x0 x' → x'.callers = x0.callers →
      x'.top.code = rest → x' = y) :
    (∃ μ', μ0.Le μ' ∧ R_F6R p ws m F genv o μ' y cv cl wild) ∨
    (∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) :=
  reach_driver6_pre_at p ws m F genv o hrun ⟨hE.toWild wild, hx0⟩ pre rest hcode hPre y hpin

/-- **The driver**: `R_F6R … wild` at `x` is carried over a prefix `pre` of `x`'s code with no user
call, to a position `x'` of F6's machine whose code is `rest`, at some `μ' ≥ μ`. The alternative is
that LLVM2Lean's rest of the block is UB. `RunHypF6 p` refutes `blk_walk6`'s excused alternative,
and Vellvm's UB alternative is weakened to its LLVM2Lean half. -/
theorem reach_driver6 {wild : Bool} (hrun : RunHypF6 p) (hW : WalkStep6 p ws m F genv o wild)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (hR : R_F6R p ws m F genv o μ x cv cl wild)
    (pre rest : code dtyp) (hcode : x.top.code = pre ++ rest)
    (hnc : Equiv.Whole.RelF4.nUCalls pre = 0) :
    (∃ μ' x', μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      x'.top.code = rest ∧ R_F6R p ws m F genv o μ' x' cv cl wild) ∨
    (∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) :=
  reach_driver6_pre p ws m F genv o hrun hR pre rest hcode (preSteps6_of_walkStep6 p ws m F genv o hW hnc)

/-- **The driver at a given position** `y`: `reach_driver6` when `y` is the only position of F6's
machine after `x` with code `rest` and `x`'s callers (`hpin`). On a concrete program, `hpin` follows
from `F6.vstep6_det` together with the absence of a path from `x` back to a block suffix `rest`. -/
theorem reach_driver6_at {wild : Bool} (hrun : RunHypF6 p) (hW : WalkStep6 p ws m F genv o wild)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (hR : R_F6R p ws m F genv o μ x cv cl wild)
    (pre rest : code dtyp) (hcode : x.top.code = pre ++ rest)
    (hnc : Equiv.Whole.RelF4.nUCalls pre = 0) (y : VPos)
    (hpin : ∀ x', VSteps6 (Equiv.Corr.lower p) F x x' → x'.callers = x.callers →
      x'.top.code = rest → x' = y) :
    (∃ μ', μ.Le μ' ∧ R_F6R p ws m F genv o μ' y cv cl wild) ∨
    (∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) :=
  reach_driver6_pre_at p ws m F genv o hrun hR pre rest hcode
    (preSteps6_of_walkStep6 p ws m F genv o hW hnc) y hpin

/-- **The driver from an F6a entry**: `R_F6 … false` at a reached entry `x0`, which is what
`GlueF6Step.R_F6_main_entry0`/`R_F6_entry_argc` give at `@main`'s entry (with `Reach6` at
`mainPos0`/`mainPosArgc`, as in `GlueF6`), is lifted to `wild` (`R_F6.toWild`) and carried to `y`.
The LLVM2Lean side is paired through `R_F6`'s `MidBlockF6` at `y`, whose state runs the rest of `cl`. -/
theorem reach_driver6_entry {wild : Bool} (hrun : RunHypF6 p) (hW : WalkStep6 p ws m F genv o wild)
    {μ0 : MemMap} {x0 : VPos} {cv : SegV} {cl : SegL}
    (hE : Equiv.Whole.RelF6.R_F6 (Equiv.Corr.lower p) ws m F genv o μ0 x0 cv cl)
    (hx0 : Reach6 p F x0)
    (pre rest : code dtyp) (hcode : x0.top.code = pre ++ rest)
    (hnc : Equiv.Whole.RelF4.nUCalls pre = 0) (y : VPos)
    (hpin : ∀ x', VSteps6 (Equiv.Corr.lower p) F x0 x' → x'.callers = x0.callers →
      x'.top.code = rest → x' = y) :
    (∃ μ', μ0.Le μ' ∧ R_F6R p ws m F genv o μ' y cv cl wild) ∨
    (∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) :=
  reach_driver6_pre_entry p ws m F genv o hrun hE hx0 pre rest hcode
    (preSteps6_of_walkStep6 p ws m F genv o hW hnc) y hpin

end Driver

end Equiv.Whole.ReachDriverF6
