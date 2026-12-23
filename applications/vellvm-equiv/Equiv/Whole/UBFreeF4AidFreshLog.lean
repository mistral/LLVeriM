import Equiv.Whole.UBFreeF4AidFresh
import Equiv.Whole.RunHypF3NoMem
import Equiv.Whole.WalkLibF4

/-!
# A `VStep4` logs only `next_provenance`

`vstep4_log_change`: a `VStep4` from `x` changes the log at most at
`next_provenance x.st.1.state_provenance`.

* `VStep.instr`: `RunHypF3.logAfter_cases`, either the log is kept or an `alloca` logs `next_provenance`.
* `VStep.call`/`jump`/`ret`, `LibCallStep.io`: the log is kept by definition.
* `LibCallStep.intr`: `logAfterLib` keeps the log except at a `malloc`, whose result's aid is
  `next_provenance` (`WalkLibF4.libIntr_run_inv`, `malloc_intr_aid`). Both need the instruction to be
  in a definition of an F4 module, from `VPOCtx` (`FramesDef`, `CodeSuffix`, `InF4D`).
-/

namespace Equiv.Whole.UBFreeF4AidFresh

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VStep)
open Equiv.Whole.UBFreeF4VecPadOnly (frames)

set_option autoImplicit false

/-- A `VStep4` from `x` changes the log at most at `next_provenance` of `x`'s
counter. -/
theorem vstep4_log_change {q : mcfg dtyp} {F : FTab} {x y : VPos}
    (hctx : Equiv.Whole.UBFreeF4VecPadOnly.VPOCtx q x) (h : GlueF4.VStep4 q F x y) :
    ∀ aid, y.log aid ≠ x.log aid →
      aid = Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance := by
  intro aid hne
  rcases h.1 with ⟨hv, -⟩ | ⟨hl, -⟩
  · cases hv with
    | instr fr i c cs s s' log log' hc hcall hrun hlog =>
      rcases Equiv.Whole.RunHypF3.logAfter_cases F i fr.va s s' log log' hrun hlog with
        ⟨-, rfl⟩ | ⟨yy, t, anns, n, base, aidN, rfl, -, -, -, rfl⟩
      · exact absurd rfl hne
      · simp only at hne ⊢
        exact Classical.byContradiction fun hc' => hne (by simp [hc'])
    | call => exact absurd rfl hne
    | jump => exact absurd rfl hne
    | ret => exact absurd rfl hne
  · cases hl with
    | io => exact absurd rfl hne
    | intr fr i c cs s s' log log' n hc hli hrun hlog =>
      obtain ⟨b, pre, hfind, hbc⟩ := hctx.suffix.1
      obtain ⟨d, hd, hbm⟩ := hctx.defs (fr.bmap, s) (by simp [frames])
      simp only at hbm hfind
      rw [hbm] at hfind
      have hb := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hfind
      have hi : i ∈ b.blk_code := by rw [hbc, hc]; simp
      have hD : Equiv.Corr.f4frD? false q = true := hctx.f4
      obtain ⟨id, dt, args, anns, md, dvs, σ', v, rfl, -, -, hσ, rfl⟩ :=
        Equiv.Whole.RelF4.libIntr_run_inv (q := q) F _ fr.va s _ n hli hD ⟨d, b, hd, hb, hi⟩ hrun
      simp only at hne ⊢
      revert hne
      unfold GlueF4.logAfterLib at hlog
      split at hlog
      · rename_i yy dt' f t e pa anns' obs heq
        simp only [Prod.mk.injEq, instr.INSTR_Call.injEq] at heq
        obtain ⟨rfl, ⟨-, rfl⟩, rfl, -, -⟩ := heq
        split at hlog
        · rename_i hm
          obtain ⟨-, -, w, base, aidN, -, -, hw, hp, rfl⟩ := hlog
          have hn : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc := by
            have hf : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
                (EXP_Ident (ID_Global (Name n)) : exp dtyp) = some n := by
              simpa [GlueF4.libIntr?] using hli
            simp only [GlueF4.isMallocExp, hf] at hm
            rw [Equiv.Whole.RelF4.string_eqb_true' hm]; exact Equiv.Sim.MallocSim4.lookup_malloc
          obtain ⟨addr, rfl⟩ := Equiv.Whole.RelF4.malloc_intr_aid _ _ _ _ _ _ _ hn hσ
          simp only [Equiv.Sim.Call.callWrite, locals_withLocals, Equiv.Sim.RMLaw.lookup_add_eq] at hw
          cases hw
          simp only [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨-, rfl⟩ := hp
          intro hne
          exact Classical.byContradiction fun hc' => hne (by simp [hc'])
        · subst hlog; intro hne; exact absurd rfl hne
      · subst hlog; intro hne; exact absurd rfl hne

end Equiv.Whole.UBFreeF4AidFresh
