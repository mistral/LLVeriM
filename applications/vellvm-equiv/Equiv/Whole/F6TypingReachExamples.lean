import Equiv.Whole.F6TypingProof
import Equiv.Examples.P3dF3
import Equiv.Whole.ExamplesRunF1
import Equiv.Whole.F6TypingExamples

/-!
# Rule 6 for the reachability step lemmas

Each hypothesis of `reachIds_closed`, `jump_succ`, `reachIds_jump` and `liveD_callee`
(`F6TypingProof.lean`, section `Reach`) is met by a corpus program:

* `loop_sum.ll` (`data/p3d-programs/F3/loop_sum.ll`, F3, `CorrP` by `corrP_F3_loop_sum`): `%entry`
  ends in `br label %loop` and `%loop` in `br i1 %c, label %loop, label %done`.
  `loop_done_reach`: `%entry` is reachable (`reachIds_init`), its terminator is F5 (`termOkD5`,
  from `lower_F5`) and runs to `.inl %loop` (`VRun_term_br1`), so `%loop` is reachable
  (`reachIds_jump`, so `jump_succ`); `%loop` finds its block and `%done` is one of its successors, so
  `%done` is reachable (`reachIds_closed`).
* `callchain.ll` (F1, `CorrP` by `corrP_callchain`): `liveD_callee` at `@f`'s `call i32 @g`, in
  `@f`'s entry block (`liveD_g`).

Mutation: `dead_illtyped.ll`'s `%dead` has no predecessor, and it is not in `reachIds`
(`dead_not_reach`): the closure does not add ids that no reachable terminator names.
-/

namespace Equiv.Whole.F6TypingReachExamples

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Whole.F6Typing
open Equiv.Examples.P3dF3 (F3_loop_sumP F3_loop_sumV)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

abbrev entryId : block_id := Name (string% "entry")
abbrev loopId : block_id := Name (string% "loop")
abbrev doneId : block_id := Name (string% "done")

/-- The shape of `loop_sum.ll`'s `@main`, as a check on block ids: its entry is `%entry`, which ends
in `br label %loop`, and `%loop` names `%done`. -/
def loopShape (d : definition dtyp (cfg dtyp)) : Bool :=
  init (df_instrs d) == entryId &&
  (match Equiv.Corr.findBlock entryId (blks (df_instrs d)) with
    | some b => (match b.blk_term.1.2 with | TERM_Br_1 l => l == loopId | _ => false)
    | none => false) &&
  (match Equiv.Corr.findBlock loopId (blks (df_instrs d)) with
    | some b => (Equiv.Corr.termSuccs b.blk_term.1.2).contains doneId
    | none => false)

set_option maxRecDepth 100000 in
theorem loop_shape : F3_loop_sumV.m_definitions.length = 1 ∧
    F3_loop_sumV.m_definitions.all loopShape = true := by
  decide +kernel

theorem inF5_loop_sum : Equiv.Fragment.InF5 F3_loop_sumP :=
  Equiv.Fragment.InF4.inF5 (Equiv.Fragment.InF3.inF4 Equiv.Examples.P3dF3.inF3_F3_loop_sum)

/-- **Instance of `reachIds_jump`** (and so of `jump_succ` and `reachIds_closed`): from the
reachable `%entry` of `loop_sum.ll`'s `@main`, `br label %loop` runs to `%loop` in any state, so
`%loop` is reachable. `termOkD5` comes from the program (`lower_F5`). Then
**`reachIds_closed`**: `%done`, a successor of the reachable `%loop`, is reachable. -/
theorem loop_done_reach (F : Equiv.Whole.RunHypF3.FTab) (s : FusedS) :
    ∀ d ∈ F3_loop_sumV.m_definitions,
      loopId ∈ reachIds (blks (df_instrs d)) (init (df_instrs d)) ∧
      doneId ∈ reachIds (blks (df_instrs d)) (init (df_instrs d)) := by
  intro d hd
  have hsh := List.all_eq_true.1 loop_shape.2 d hd
  simp only [loopShape, Bool.and_eq_true, beq_iff_eq] at hsh
  obtain ⟨⟨hi, he⟩, hl⟩ := hsh
  have hD := Equiv.Corr.lower_F5 F3_loop_sumP inF5_loop_sum
  rw [Equiv.Examples.P3dF3.lower_F3_loop_sum] at hD
  split at he
  · rename_i eb heb
    split at he
    · rename_i l htm
      simp only [beq_iff_eq] at he; subst he
      have hok := termOkD5_of_f5frD hD hd (findBlock_spec heb).1
      have hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_terminator eb.blk_term) s (.inl loopId) s := by
        intro T O r _ k
        generalize hT : eb.blk_term = T
        rw [hT] at htm
        obtain ⟨⟨iid, tm⟩, md⟩ := T
        simp only at htm; subst htm
        exact .of_eq (Equiv.Sim.VInstr.VRun_term_br1 r iid _ md k s)
      have h0 : entryId ∈ reachIds (blks (df_instrs d)) (init (df_instrs d)) :=
        hi ▸ reachIds_init _ _
      have hloop := reachIds_jump h0 heb hok hrun
      refine ⟨hloop, ?_⟩
      split at hl
      · rename_i lb hlb
        exact reachIds_closed hloop hlb (List.contains_iff_mem.1 hl)
      · cases hl
    · cases he
  · cases he

set_option maxRecDepth 100000 in
/-- **Mutation**: `dead_illtyped.ll`'s `%dead`, which no terminator names, is not reachable. -/
theorem dead_not_reach :
    (F6TypingExamples.deadV.m_definitions.all fun d =>
      !(reachIds (blks (df_instrs d)) (init (df_instrs d))).contains (Name (string% "dead"))) =
      true := by
  decide +kernel

/-! ## `liveD_callee` on `callchain.ll` -/

/-- A definition whose entry block calls `@g` directly. -/
def callsG (d : definition dtyp (cfg dtyp)) : Bool :=
  match Equiv.Corr.findBlock (init (df_instrs d)) (blks (df_instrs d)) with
  | some b => b.blk_code.any fun ((_, i), _) => match i with
    | INSTR_Call (_, EXP_Ident (ID_Global g)) _ _ _ => g == Name (string% "g")
    | _ => false
  | none => false

set_option maxRecDepth 100000 in
theorem callchain_shape :
    ExamplesRunF1.callchainV.m_definitions.any callsG = true ∧
    ExamplesRunF1.callchainV.m_definitions.any (fun d =>
      dc_name (df_prototype d) == Name (string% "g") &&
        !Equiv.Fragment.isMain (dc_name (df_prototype d))) = true := by
  decide +kernel

/-- **Instance of `liveD_callee`**: `@g` of `callchain.ll` is live because `@f`'s reachable entry
block calls it; `@g` is not `@main`, so `liveD_main` does not give it. -/
theorem liveD_g : ∃ dg ∈ (Equiv.Corr.lower ExamplesRunF1.callchainP).m_definitions,
    Equiv.Fragment.isMain (dc_name (df_prototype dg)) = false ∧
      liveD (Equiv.Corr.lower ExamplesRunF1.callchainP) dg = true := by
  rw [ExamplesRunF1.lower_callchain]
  obtain ⟨hf, hg⟩ := callchain_shape
  obtain ⟨df, hdf, hcf⟩ := List.any_eq_true.1 hf
  obtain ⟨dg, hdg, hng⟩ := List.any_eq_true.1 hg
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hng
  refine ⟨dg, hdg, hng.2, ?_⟩
  unfold callsG at hcf
  split at hcf
  · rename_i b hb
    obtain ⟨⟨⟨id, i⟩, md⟩, hx, hix⟩ := List.any_eq_true.1 hcf
    simp only at hix
    split at hix
    all_goals first
      | cases hix
      | (simp only [beq_iff_eq] at hix; subst hix
         exact liveD_callee hdf (mem_reachB (reachIds_init _ _) hb) hx hng.1)
  · cases hcf

/-- **Instance of `liveD_main`**: `callchain.ll`'s `@main` is live. -/
theorem liveD_mainCallchain : ∃ dm ∈ (Equiv.Corr.lower ExamplesRunF1.callchainP).m_definitions,
    Equiv.Fragment.isMain (dc_name (df_prototype dm)) = true ∧
      liveD (Equiv.Corr.lower ExamplesRunF1.callchainP) dm = true := by
  rw [ExamplesRunF1.lower_callchain]
  have h : ExamplesRunF1.callchainV.m_definitions.any
      (fun d => Equiv.Fragment.isMain (dc_name (df_prototype d))) = true := by decide +kernel
  obtain ⟨dm, hdm, hm⟩ := List.any_eq_true.1 h
  exact ⟨dm, hdm, hm, liveD_main _ hm⟩

end Equiv.Whole.F6TypingReachExamples
