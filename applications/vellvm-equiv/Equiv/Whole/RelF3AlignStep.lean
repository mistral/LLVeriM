import Equiv.Whole.RelF3Walk
import Equiv.Corr.AlignF3

/-!
# `AlignInv` across one non-call instruction

`alignInv_step3`: `R_F3`'s `AlignInv` (`RelF3.lean`) is kept by one
non-call instruction step of `walk_step3`. Each conjunct:
* `LogAligned`: `RunHypF3.logAfter_aligned`;
* `LogAlignPos`: `RunHypF3.logAfter_cases`. A non-`alloca` keeps the log; an `alloca`'s new entry
  has alignment `declAlign t anns`, positive by `Corr.alignOk_pos` under `allocaAnnD` (`instrOkD3`);
* `StackAlignPos`: a block mapped before keeps its record (`MemRel.mapped`, `MetaKept`), and a block
  mapped by the step is `AllocaNew`'s, with `0 < k.align`.
-/

namespace Equiv.Whole.RelF3

open Equiv.Bridge (MemMap)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RunHypF3 (VPos RunsTo logAfter isCall)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`AlignInv` after one non-call instruction.**
* `hann`: the instruction's `alloca` annotations are F3's (`allocaAnnD`, from `instrOkD3`);
* `hMF`, `hle`, `hmeta`: the memory before, `μ ≤ μ'` and `MetaKept`, as in `logMatch_step3`;
* `hnew`: `InstrF3.AllocaNew` for the step, which carries `0 < k.align`. -/
theorem alignInv_step3 (F : Equiv.Whole.RunHypF3.FTab) (μ μ' : MemMap) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (mem mem' : Mem)
    (hle : μ.Le μ')
    (hrun : RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : logAfter F i x.st st' x.log log')
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem)
    (hann : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) → anns.all Equiv.Corr.allocaAnnD = true)
    (hnew : Equiv.Sim.InstrF3.AllocaNew μ μ' mem' [i] (locals st'))
    (hmeta : MetaKept mem mem')
    (hAI : AlignInv μ x mem) :
    AlignInv μ' (nextPos x c st' log') mem' := by
  obtain ⟨hSA, hLP, hLA⟩ := hAI
  refine ⟨?_, ?_, Equiv.Whole.RunHypF3.logAfter_aligned F i x.top.va x.st st' x.log log' hrun hlog hLA⟩
  · intro aid b base k hb hk hkind
    cases h0 : μ.ι.blockOf aid with
    | none =>
      obtain ⟨-, -, -, -, k', -, -, hk', -, -, -, -, -, -, -, hpos⟩ := hnew aid b base h0 hb
      rw [hk] at hk'; cases hk'; exact hpos
    | some e =>
      have he := hle.ι _ _ h0; rw [hb] at he; cases he
      obtain ⟨k0, hk0⟩ := hMF.inv.rel.mapped aid b base h0
      have := hmeta.1 _ _ hk0; rw [hk] at this; cases this
      exact hSA aid b base k h0 hk0 hkind
  · rcases Equiv.Whole.RunHypF3.logAfter_cases F i x.top.va x.st st' x.log log' hrun hlog with
      ⟨-, rfl⟩ | ⟨y, t, anns, n, base0, aidN, -, hiy, -, -, rfl⟩
    · exact hLP
    · intro a le h
      simp only [nextPos] at h
      by_cases ha : a = aidN
      · simp only [ha, ite_true, Option.some.injEq] at h
        subst h
        exact Equiv.Corr.alignOk_pos t (hann y t anns hiy)
      · simp only [ha, ite_false] at h
        exact hLP a le h

end Equiv.Whole.RelF3
