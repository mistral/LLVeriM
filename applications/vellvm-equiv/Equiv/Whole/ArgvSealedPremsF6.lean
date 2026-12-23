import Equiv.Whole.AidsDeep
import Equiv.Whole.F6
import Equiv.Whole.ProvGe2Defs

/-!
# The named premises of `argvSealed_step` (statements)

`argvSealed_step` (`ArgvSealedF6`) is assembled from the byte split
(`F6MemTyping.memStep_bytes`) and from per-head facts. Two of those facts are stated here:

* `OpDeepAids p`: every deep allocation id (`AidsDeep.dvAidsDeep`)
  of an `op`'s result, at a reached head of an F6 program, is a deep id of one of the op's operands
  (`Corr.opOpdsD`). This is `WalkLeafF5.opAids5` at `dvAidsDeep` (it also counts the payload ids of
  `DVALUE_B` leaves), over every F6 operation, the conversion events (`inttoptr` gives the wildcard
  provenance, so no id; `ptrtoint` gives an integer) included.
* `ProvGe2 p F`: Vellvm's provenance counter is at least `2` at
  every `Reach6` position. It is not defined here: the one definition is
  `ProvGe2Defs.ProvGe2` (`Equiv/Whole/ProvGe2Defs.lean`, a standalone blob shared with
  `OtherIntrF6`). Its discharge is
  `ProvGe2F6.provGe2_reach6 : ∀ p F, ProvGe2 p F`, with no premises (`ProvMonoRunF6.lean`).

Both are explicit premises of `argvSealed_step` and `argvSealed_reach6` (and so of the corollaries
`argvSealed_opd`, `argvSealed_opd_ptr`, `argvSealed_notArgvVal`): `ProvGe2` over reached states
only, `OpDeepAids` a fact about the program.

Statements only. The definitions are premises, not axioms: no lemma here assumes them.
-/

namespace Equiv.Whole.ArgvSealedF6

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation
open Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Whole.RunHypF3 (FTab VPos EvalTo RunsTo)
open Equiv.Whole.F6 (Reach6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **An `op`'s deep ids are its operands' deep ids** (the
`dvAidsDeep` form of `WalkLeafF5.opAids5` over F6's operations). At a reached head
`%id = op` of an F6 program, every deep allocation id of `op`'s value is a deep id of the value
of one of its operands (`Corr.opOpdsD`) in the same state. -/
def OpDeepAids (p : Equiv.Fragment.Prog) : Prop :=
  ∀ (F : FTab) (x : VPos) (id : raw_id) (op : exp dtyp) (md : List (metadata dtyp)) (c : code dtyp)
    (s' : Vellvm.Semantics.InterpretationStack.FusedS) (v : dvalue),
    Equiv.Fragment.InF6 p → Reach6 p F x →
    x.top.code = ((IId id, INSTR_Op op), md) :: c →
    RunsTo F (denote_exp' none op) x.st v s' →
    ∀ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep v,
      ∃ o ∈ Equiv.Corr.opOpdsD op, ∃ w, EvalTo F (some o.1) o.2 x.st w ∧
        k ∈ Equiv.Whole.AidsDeep.dvAidsDeep w

end Equiv.Whole.ArgvSealedF6
