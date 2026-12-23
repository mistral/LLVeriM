import Equiv.Whole.F6FullAAMReaders
import Equiv.Whole.F6FullAAMExamples

/-!
# Rule 6 for `F6FullAAMReaders`

* **Instance (`M ≠ RA`)**: `loadFragHead_alloca8_mis16` / `putsScanOk_alloca8_mis16`. On
  `alloca8_mis16.ll`, `NoRelocObs` fails
  (`not_noRelocObs_alloca8_mis16`: the align-8 `alloca` `%b` is a `RelocAid` whose `ptrtoint` is
  reached) and `NoRelocObsM` holds (`noRelocObsM_alloca8_mis16`). The `NoRelocObs` forms
  (`RelF6.ReadersAALift.loadFragHead_R`, `PutsScanAA.putsScanOk_R`) cannot be applied there; the
  `_RM_F0` forms meet all their hypotheses (`InF6`, `NoRelocObsM`) and give the readers' premises at
  the glue's `R := relocR a8P (F0 a8P)`, `F := F0 a8P`. The program has no `malloc`, so that `R` is
  empty: the instance shows the hypotheses are met by a program the `NoRelocObs` route rejects, not
  that a relocated byte is read.
* **Mutations**: `not_noRelocObsM_heap_gap` (`F6FullAAMExamples`): on `heap_gap.ll` the relocated
  `malloc` block's address is read, and `NoRelocObsM` rejects the program, so the readers' `hNR` is
  not trivially true. `not_mallocLinkHead_plain` (`F6FullAAMRelocExamples`): at a 16-aligned block
  the link into `MallocAid` fails. `badAA_loadByte_of` / `badAA_putsByte_of` below: a reached load or
  `puts` reading a pointer byte of an `S` id is the sink over `S`, so `notIn_loadByte` /
  `notIn_putsByte_mbAids` use `hB` at exactly the arm they project.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Equiv Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.AASink
open Equiv.Whole.F6FullAA (RelocAid BadAddrObsAA NoRelocObs)
open Equiv.Whole.RelocTestAA (relocR F0)
open Equiv.Whole.F6FullAAMExamples (a8P inF6_a8 noRelocObsM_alloca8_mis16 not_noRelocObs_alloca8_mis16)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.F6FullAAMReadersExamples
open Equiv.Whole.F6FullAAM

/-! ## Instance: `alloca8_mis16.ll` -/

/-- **`load` at `NoRelocObsM` on a program `NoRelocObs` rejects.** -/
theorem loadFragHead_alloca8_mis16 :
    ¬ NoRelocObs a8P ∧
      Equiv.Sim.InstrF6LoadArgv.LoadFragHead (relocR a8P (F0 a8P)) a8P (F0 a8P) :=
  ⟨not_noRelocObs_alloca8_mis16, loadFragHead_RM_F0 inF6_a8 noRelocObsM_alloca8_mis16⟩

/-- **`puts` at `NoRelocObsM` on a program `NoRelocObs` rejects.** -/
theorem putsScanOk_alloca8_mis16 :
    ¬ NoRelocObs a8P ∧ PutsStrF6.PutsScanOk (relocR a8P (F0 a8P)) a8P (F0 a8P) :=
  ⟨not_noRelocObs_alloca8_mis16, putsScanOk_RM_F0 inF6_a8 noRelocObsM_alloca8_mis16⟩

/-! ## The converses: `hB` is used at exactly the projected arm -/

/-- **A non-`ptr` `load` of a pointer byte of an `S` id is the sink over `S`.** -/
theorem badAA_loadByte_of {S : N → Prop} {F : FTab} {x : VPos}
    {id : raw_id} {t du : dtyp} {e : exp dtyp}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)} {cc : code dtyp}
    (hc : x.top.code = ((IId id, INSTR_Load t (du, e) anns), md) :: cc)
    (ht : t ≠ DTYPE_Base DTYPE_Pointer) {b : ptr}
    (hv : EvalTo F (some du) e x.st (DVALUE_Base (DVALUE_Pointer b)))
    {j : Nat} (hj : j < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat)
    {pp : ptr} {idx : N} {aid' : Option N}
    (hrd : read_byte_raw_mem (vmem x.st.1) (Z.ofInt (b.1.toInt + j)) = some (BYTE_Pointer pp idx, aid'))
    {aid : N} (hpa : pp.2 = some [aid]) (hs : S aid) : BadAddrObsAA S F x :=
  Classical.byContradiction fun hB => notIn_loadByte hB hc ht hv hj hrd hpa hs

/-- **`puts` scanning a pointer byte of an `S` id is the sink over `S`.** -/
theorem badAA_putsByte_of {S : N → Prop} {F : FTab} {x : VPos}
    {iid : instr_id} {dt : dtyp} {f : exp dtyp} {t : dtyp}
    {e : exp dtyp} {pa : List param_attr} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : List (metadata dtyp)} {cc : code dtyp}
    (hc : x.top.code = ((iid, INSTR_Call (dt, f) [((t, e), pa)] anns obs), md) :: cc)
    {fv : dvalue} (hf : EvalTo F none f x.st fv)
    (hput : lookup_defn fv F = some Vellvm.Semantics.Libraries.puts_denotation)
    {sp : ptr} (he : EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer sp))) {k : Nat}
    (hpre : ∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
      RunsTo F (GlueF4.strByteLoad sp (Z.of_nat j)) x.st (DVALUE_Base (DVALUE_I 8 b)) x.st ∧
      Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false)
    {pp : ptr} {idx : N} {aid' : Option N}
    (hrd : read_byte_raw_mem (vmem x.st.1) (Z.ofInt (sp.1.toInt + k)) = some (BYTE_Pointer pp idx, aid'))
    {a : N} (ha : a ∈ GlueF4.mbAids (BYTE_Pointer pp idx)) (hs : S a) : BadAddrObsAA S F x :=
  Classical.byContradiction fun hB => notIn_putsByte_mbAids hB hc hf hput he hpre hrd a ha hs

end Equiv.Whole.F6FullAAMReadersExamples
