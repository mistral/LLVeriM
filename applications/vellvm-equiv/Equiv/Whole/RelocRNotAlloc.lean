import Equiv.Whole.RelocTestAA
import Equiv.Whole.F6Heads

/-!
# No reached `alloca` or call allocates a `relocR` id

`AllocaF6AA.allocaStep6W_AA`'s open premise `hnR` (H5) asks that no reached `alloca` head allocates
an id in the relocated set `R`. At `R := RelocTestAA.relocR p F` (the run-global set;
the glue's `R p` is `relocR p (F0 p)`, a per-table set), this file proves it,
and the same fact for the varargs block that a call of a defined function allocates (`callSt`'s
`allocaSt`).

The argument (one run from the unique entry position, `RelocTestAA.reach6_cmp`):
* `not_relocR_of_next`: if a reached position `x` is not a `malloc` head and every step out of it
  sets Vellvm's counter to `next_provenance` of the counter at `x`, then `np x` is not in
  `relocR p F`. A `malloc` head `x'` with `np x' = np x` is either before `x`
  (`RelocTestAA.malloc_np_ne`) or after it, and then the step out of `x` has already raised the
  counter to `np x`, which no later position goes below (`ProvGe2F6.vsteps6_mono`), while the
  `malloc` at `x'` needs a counter strictly below `np x' = np x`.
* `vstep6_alloca_prov`: an `alloca` step takes the next id (`RunHypF3.alloca_run_ret_aid`; an F6
  `alloca` has no element count, `FactsF6.allocaMalloc_ok`).
* `vstep6_call_prov`: a call of a defined function takes the next id for its varargs block
  (`CallPin`, `callSt`).

Statements:
* `relocR_not_alloca (hp : InF6 p) : ∀ x id dt anns md c, Reach6 p F x →
  x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c → ¬ relocR p F (np x)`: the
  shape. At `F := F0 p` it is `allocaStep6W_AA`'s `hnR` at `R := relocR p (F0 p)` for the per-table
  parts (`GlueF6FullPartsAA.stepParts6F_AA_at` at `F := F0 p`, H5). `hnR_relocR` only restates it with
  `F` explicit, at the `F`-indexed set `relocR p F`; it is **not** `allocaStep6W_AA_field`'s `hnR`
  (that one fixes one `R` outside `∀ F`, i.e. the cross-table form below, which is not proved).
* `relocR_not_call`: the same at a reached head `i :: c` with `isCall i`, `libIntr? i = none` and
  `libIO? i = false` (a call of a defined function; `NoLibHead`'s two conditions). The library calls
  are excluded on purpose: a `puts` step does not consume the next id, so a later `malloc` may take it.

Not proved here: the cross-table form at `R := fun aid => ∃ F, relocR p F aid` (it would need
reached runs at different tables to agree on their `malloc` ids).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelocTestAA

/-- **A reached non-`malloc` position whose steps take the next id does not allocate a `relocR`
id.** -/
theorem not_relocR_of_next {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {F : FTab}
    {x : VPos} (hR : Reach6 p F x) (hnm : ¬ (Equiv.Whole.GlueF4.headMalloc x).isSome = true)
    (hst : ∀ y, VStep6 (Equiv.Corr.lower p) F x y →
      y.st.1.state_provenance =
        Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) :
    ¬ relocR p F (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) := by
  rintro ⟨x', hx', hm', he, -⟩
  rcases reach6_cmp hp hx' hR with h | h
  · cases h with
    | refl => exact hnm hm'
    | step hxy hyz => exact malloc_np_ne hp hx' hm' hxy hyz he
  · cases h with
    | refl => exact hnm hm'
    | step hxy hyz =>
      have h1 : Equiv.Whole.ProvGe2F6.pv _ ≤ Equiv.Whole.ProvGe2F6.pv x'.st :=
        Equiv.Whole.ProvGe2F6.vsteps6_mono (Equiv.Whole.ProvMonoF6.runProvMono F) hyz
      have h2 := hst _ hxy
      have h3 := Equiv.Ops.next_provenance_toNat_gt x'.st.1.state_provenance
      unfold Equiv.Whole.ProvGe2F6.pv at h1
      rw [h2, ← he] at h1
      omega

/-- **An `alloca` step takes the next id**: at a reached `alloca` head of an F6 program, the step
sets Vellvm's counter to `next_provenance` of the counter before it. -/
theorem vstep6_alloca_prov {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {F : FTab}
    {x y : VPos} (hR : Reach6 p F x) {id : raw_id} {dt : dtyp} {anns : List (annotation dtyp)}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c)
    (h : VStep6 (Equiv.Corr.lower p) F x y) :
    y.st.1.state_provenance =
      Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance := by
  obtain ⟨d, hd, b, hb, hi⟩ :=
    Equiv.Whole.CallPremState.Reach4.head_mem (Equiv.Whole.F6.reach4_of_reach6 hR) hc
  have hf := ((Equiv.Corr.FactsF6.allocaMalloc_ok hp hd hb hi).1 dt anns rfl).2
  obtain ⟨⟨hS, -, -⟩ | ⟨-, hok⟩, -⟩ := h
  · cases hS with
    | instr fr i c' cs s s' log log' hc' hnc hr hl =>
      rw [hc] at hc'; cases hc'
      have h0 := hr (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
      simp only [VRunner, VRun_ret] at h0
      simp only [denote_instr, hf, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l] at h0
      obtain ⟨a, -, hpv⟩ := Equiv.Whole.RunHypF3.alloca_run_ret_aid _ id dt 1 _ s s' h0
      exact hpv
    | call fr i c' cs s s1 log dt' cc fv args kV dfg b0 hc' hcall =>
      rw [hc] at hc'; cases hc'
      simp [Equiv.Whole.RunHypF3.isCall] at hcall
    | jump fr cs s s' s'' log tgt b hc' => rw [hc] at hc'; cases hc'
    | ret fr cl cs s s2 s3 log v fm hc' => rw [hc] at hc'; cases hc'
  · have := hok _ _ hc rfl
    simp [Equiv.Whole.GlueF4.libIO?] at this

/-- **A call of a defined function takes the next id** (its varargs block, `callSt`'s `allocaSt`):
at a head `i :: c` with `isCall i`, not one of Vellvm's intrinsics and not a `puts`/`putchar`
library call, the step is `VStep.call`, pinned by `CallPin`. -/
theorem vstep6_call_prov {q : Vellvm.Syntax.CFG.mcfg dtyp} {F : FTab} {x y : VPos}
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} (hc : x.top.code = i :: c)
    (hcall : Equiv.Whole.RunHypF3.isCall i = true)
    (hnl : Equiv.Whole.GlueF4.libIntr? i = none) (hio : Equiv.Whole.GlueF4.libIO? q i = false)
    (h : VStep6 q F x y) :
    y.st.1.state_provenance =
      Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance := by
  obtain ⟨⟨-, -, hP⟩ | ⟨-, hok⟩, -⟩ := h
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hP i c hc hcall
    rfl
  · have := hok i c hc hnl
    rw [hio] at this
    cases this

/-- **No reached `alloca` allocates a `relocR` id** (H5 `hnR`). -/
theorem relocR_not_alloca {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {F : FTab} :
    ∀ (x : VPos) (id : raw_id) (dt : dtyp) (anns : List (annotation dtyp))
      (md : List (metadata dtyp)) (c : code dtyp),
      Reach6 p F x → x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c →
      ¬ relocR p F (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) := by
  intro x id dt anns md c hR hc
  refine not_relocR_of_next hp hR (fun hm => ?_) (fun y h => vstep6_alloca_prov hp hR hc h)
  obtain ⟨i, c', hc', hli⟩ := libIntr_of_headMalloc hm
  rw [hc] at hc'; cases hc'
  simp [Equiv.Whole.GlueF4.libIntr?] at hli

/-- `relocR_not_alloca` restated with the table explicit, at the `F`-indexed set `relocR p F`. This is
not `allocaStep6W_AA_field`'s `hnR`: that premise fixes one `R` outside `∀ F`, and at
`R := relocR p (F0 p)` it would be the cross-table fact, which is not proved. H5 is discharged at
the per-table parts (`stepParts6F_AA_at`, `F := F0 p`) by `relocR_not_alloca` itself. -/
theorem hnR_relocR {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) :
    ∀ (F : FTab) (x : VPos) (id : raw_id) (dt : dtyp) (anns : List (annotation dtyp))
      (md : List (metadata dtyp)) (c : code dtyp),
      Reach6 p F x → x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c →
      ¬ relocR p F (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) :=
  fun _ => relocR_not_alloca hp

/-- **No reached call of a defined function allocates a `relocR` id** (its varargs block: the
counter of `callSt` is `next_provenance` of the counter at the call). -/
theorem relocR_not_call {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {F : FTab} :
    ∀ (x : VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp),
      Reach6 p F x → x.top.code = i :: c → Equiv.Whole.RunHypF3.isCall i = true →
      Equiv.Whole.GlueF4.libIntr? i = none →
      Equiv.Whole.GlueF4.libIO? (Equiv.Corr.lower p) i = false →
      ¬ relocR p F (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) := by
  intro x i c hR hc hcall hnl hio
  refine not_relocR_of_next hp hR (fun hm => ?_)
    (fun y h => vstep6_call_prov hc hcall hnl hio h)
  obtain ⟨i', c', hc', hli⟩ := libIntr_of_headMalloc hm
  rw [hc] at hc'; cases hc'
  rw [hnl] at hli; cases hli

end Equiv.Whole.RelocTestAA
