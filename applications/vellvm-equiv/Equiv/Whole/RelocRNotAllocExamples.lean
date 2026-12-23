import Equiv.Whole.RelocRNotAlloc
import Equiv.Whole.F6Mutations
import Equiv.Whole.F6TypingLocalsFitRetExamples

/-!
# Rule 6 for `relocR_not_alloca` / `relocR_not_call`

* **Instance (`alloca`)**: `sir_store_ok_notalloc`: on `sir_store_ok.ll`, `main`'s entry position
  (head `%x = alloca i32, align 4`) is reached, and its `alloca` id `np x` is not in `relocR`
  (`relocR_not_alloca inF6_sir_store_ok`).
* **Instance (call)**: `callchain_notcall`: on `callchain.ll` (an F6 program), `main`'s entry position
  (head `%r = call i32 @f(i32 4)`, a call of a defined function) is reached, and the id that the call
  takes for its varargs block is not in `relocR` (`relocR_not_call`, with `isCall`, `libIntr? = none`
  and `libIO? = false` checked at the head).
* **Mutations**: `hnR` is a property of the set `R`, not of every set: at
  `R := (· = np x)` (the reached head's own id) both `hnR`'s `alloca` form (`mut_hnR_alloca`, at the
  `sir_store_ok.ll` head) and its call form (`mut_hnR_call`, at the `callchain.ll` head) fail. So a
  set that contains a non-`malloc` allocation's id is refuted by a reached head, as `relocR`'s
  `malloc`-head conjunct is meant to ensure.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.F6 (Reach6)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelocTestAA.NotAllocExamples

open Equiv.Whole.F6Corpus (sir_store_okP sir_store_okV sir_store_okM inF6_sir_store_ok lower_sir_store_ok)
open Equiv.Whole.F6Mutations (so_facts soDf soB0 modF4_so reach6_main0_entry)
open Equiv.Whole.RunHypF3Reach (xId i32 al4)
open Equiv.Whole.ExamplesRunF1 (callchainP)
open Equiv.Whole.F6TypingLocalsFitRetExamples (reach6_mainPos cc_facts mainPos rId args4 md1 cm)

/-- The reached `alloca` head on `sir_store_ok.ll`: `main`'s entry position. -/
theorem so_alloca_head : ∃ F x md c, Reach6 sir_store_okP F x ∧
    x.top.code = ((IId xId, INSTR_Alloca i32 [al4]), md) :: c := by
  obtain ⟨hdf, hgl, hfind, hargs, mdA, mdS, mdA2, mdS2, c, hcode⟩ := so_facts
  obtain ⟨F, x, hR, hx, -⟩ := reach6_main0_entry sir_store_okP sir_store_okM soDf soB0
    modF4_so (by rw [lower_sir_store_ok]; decide +kernel) (by rw [lower_sir_store_ok]; decide +kernel)
    (by rw [lower_sir_store_ok, hgl]; decide) (by rw [lower_sir_store_ok, hgl]; decide)
    (by rw [lower_sir_store_ok, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold soDf sir_store_okV; rfl) hargs hfind
  exact ⟨F, x, mdA, _, hR, by rw [hx, hcode]; rfl⟩

/-- **Instance (`alloca`)**: at `sir_store_ok.ll`'s reached `alloca` head, the `alloca`'s id is not
in `relocR`. -/
theorem sir_store_ok_notalloc : ∃ F x md c, Reach6 sir_store_okP F x ∧
    x.top.code = ((IId xId, INSTR_Alloca i32 [al4]), md) :: c ∧
    ¬ relocR sir_store_okP F
      (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) := by
  obtain ⟨F, x, md, c, hR, hc⟩ := so_alloca_head
  exact ⟨F, x, md, c, hR, hc, relocR_not_alloca inF6_sir_store_ok x _ _ _ _ _ hR hc⟩

/-- **Mutation (`alloca`)**: `hnR`'s `alloca` form fails at `R := (· = np x)`, the reached `alloca`
head's own id, on `sir_store_ok.ll`. -/
theorem mut_hnR_alloca : ∃ (F : FTab) (x : VPos), ¬ ∀ (y : VPos) (id : raw_id) (dt : dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp),
    Reach6 sir_store_okP F y → y.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c →
    ¬ (fun aid => aid = Vellvm.Semantics.Interfaces.Provenance.next_provenance
        x.st.1.state_provenance)
      (Vellvm.Semantics.Interfaces.Provenance.next_provenance y.st.1.state_provenance) := by
  obtain ⟨F, x, md, c, hR, hc⟩ := so_alloca_head
  exact ⟨F, x, fun h => h x _ _ _ _ _ hR hc rfl⟩

theorem inF6_callchain : Equiv.Fragment.InF6 callchainP := by decide +kernel

/-- `main`'s head on `callchain.ll`, `%r = call i32 @f(i32 4)`. -/
abbrev callF : Equiv.Whole.RunHypF3.VInstrT :=
  ((IId rId, INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string% "f")))) args4 [] []), md1)

set_option maxRecDepth 100000 in
/-- The reached call head on `callchain.ll`: `main`'s entry position, a call of the defined `@f`
(a call, not an intrinsic, not `puts`/`putchar`). -/
theorem cc_call_head : ∃ (F : FTab) (x : VPos), Reach6 callchainP F x ∧ x.top.code = callF :: cm ∧
    Equiv.Whole.RunHypF3.isCall callF = true ∧ Equiv.Whole.GlueF4.libIntr? callF = none ∧
    Equiv.Whole.GlueF4.libIO? (Equiv.Corr.lower callchainP) callF = false := by
  obtain ⟨F, s, va, -, -, hR, -⟩ := reach6_mainPos
  obtain ⟨hfM, -, -, -, -, -, -, -, -, hmc, -⟩ := cc_facts
  refine ⟨F, mainPos s va, hR, hmc, rfl, by decide +kernel, ?_⟩
  rw [Equiv.Whole.ExamplesRunF1.lower_callchain]; decide +kernel

/-- **Instance (call)**: at `callchain.ll`'s reached call of `@f`, the varargs block's id is not in
`relocR`. -/
theorem callchain_notcall : ∃ (F : FTab) (x : VPos), Reach6 callchainP F x ∧ x.top.code = callF :: cm ∧
    ¬ relocR callchainP F
      (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) := by
  obtain ⟨F, x, hR, hc, hcall, hnl, hio⟩ := cc_call_head
  exact ⟨F, x, hR, hc, relocR_not_call inF6_callchain x _ _ hR hc hcall hnl hio⟩

/-- **Mutation (call)**: `relocR_not_call`'s conclusion fails at `R := (· = np x)`, the reached call
head's own id, on `callchain.ll`. -/
theorem mut_hnR_call : ∃ (F : FTab) (x : VPos), ¬ ∀ (y : VPos) (i : Equiv.Whole.RunHypF3.VInstrT)
    (c : code dtyp), Reach6 callchainP F y → y.top.code = i :: c →
    Equiv.Whole.RunHypF3.isCall i = true → Equiv.Whole.GlueF4.libIntr? i = none →
    Equiv.Whole.GlueF4.libIO? (Equiv.Corr.lower callchainP) i = false →
    ¬ (fun aid => aid = Vellvm.Semantics.Interfaces.Provenance.next_provenance
        x.st.1.state_provenance)
      (Vellvm.Semantics.Interfaces.Provenance.next_provenance y.st.1.state_provenance) := by
  obtain ⟨F, x, hR, hc, hcall, hnl, hio⟩ := cc_call_head
  exact ⟨F, x, fun h => h x _ _ hR hc hcall hnl hio rfl⟩

end Equiv.Whole.RelocTestAA.NotAllocExamples
