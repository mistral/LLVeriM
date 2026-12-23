import Equiv.Whole.WalkLibTransferF5

/-!
# A library call keeps `LocalsInLogG`/`MemInLogG` at F5 (statements)

`WalkLibF4.localsInLogG_lib4`: a `malloc`, `free` or `llvm.mem*` step keeps
`LocalsInLogG` and `MemInLogG`. F4's proof reads the frame only through `libIntr_run_inv` (here
`LibIntrInvF5.libIntr_run_inv5`), `memIntrCallOk_walk4` (here `InF5Facts.memIntrCallOk_walk5`) and
`callOkD4`'s `tatomD4` arguments in `srcPtr_logged` (here `tatomD5`). The callees
(`malloc`/`transfer`/`libFresh` twins) are in `WalkLibTransferF5`; the proof is F4's dispatcher with
those twins in place of F4's.

**Status:** proved.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.RelF3 (nextPos)
open Equiv.Whole.RelF4 (LocalsInLogG)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.WalkLibLocalsF5
open Equiv.Whole.RelF4 Equiv.Whole.RelF3 Equiv.Sim.InstrF2

open Equiv.Whole.RelF3 in

/-- **`WalkLibF4.localsInLogG_lib4` at F5** (`hD : f5frD? fr q = true`; the premises and the
conclusion are otherwise F4's, word for word). -/
theorem localsInLogG_lib5 {q : mcfg dtyp} {ex : Option local_id} {μ : Equiv.Bridge.MemMap} {mem : Mem}
    (F : Equiv.Whole.RunHypF3.FTab)
    (x : VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (n : string)
    (hli : Equiv.Whole.GlueF4.libIntr? i = some n)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : Equiv.Whole.GlueF4.logAfterLib F i x.st st' x.log log')
    (hLG : LocalsInLogG q x ex) (hMLG : Equiv.Whole.GlueF4.MemInLogG q x)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y i.1.2 = false) {fr : Bool}
    (hD : Equiv.Corr.f5frD? fr q = true)
    (hi : ∃ d vb, d ∈ q.m_definitions ∧ vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code)
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem)
    (hLv : ∀ j v, Maps.lookup j (locals x.st) = some v → ∀ p ∈ Equiv.Whole.RelF3.dvPtrs v,
      (∃ aid, p.2 = some [aid]) ∨ p.2 = some [])
    (hgp : ∀ g ∈ Equiv.Corr.globNamesD q, ∃ p aid,
      Maps.lookup g (globals x.st) = some (DVALUE_Base (DVALUE_Pointer p)) ∧ p.2 = some [aid])
    (hext : Equiv.Whole.RunHypF3.LogExt x.log log') :
    LocalsInLogG q (nextPos x c st' log') ex ∧ Equiv.Whole.GlueF4.MemInLogG q (nextPos x c st' log') := by
  by_cases hmal : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc
  · exact WalkLibTransferF5.localsInLogG_lib5_malloc F x i c st' log' n hli hrun hlog hext hLG hMLG hD hi hMF hmal
  by_cases htr : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memcpy ∨
      Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memmove
  · exact WalkLibTransferF5.localsInLogG_lib5_transfer F x i c st' log' n hli hrun hlog hLG hMLG hxa hD hi hMF hLv hgp htr
  -- `free`, `memset`: no new aid in a local or a byte
  have hnm : n ≠ string.ofString "malloc" := fun h => hmal (h ▸ Equiv.Sim.MallocSim4.lookup_malloc)
  have hlog' := RelF4.logAfterLib_not_malloc_eq F i x.st st' x.log log' n hli hnm hlog
  subst hlog'
  obtain ⟨id, dt, args, anns, md, dvs, σ', v, -, -, -, hr, rfl⟩ :=
    Equiv.Whole.LibIntrInvF5.libIntr_run_inv5 F i x.top.va x.st st' n hli hD hi hrun
  have hcp : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n ≠ some .Intr_memcpy :=
    fun h => htr (.inl h)
  have hmv : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n ≠ some .Intr_memmove :=
    fun h => htr (.inr h)
  obtain ⟨hbf, rfl⟩ := LibInv.intr_from _ _ _ _ _ _ _ hcp hmv hmal hr
  refine RelF4.localsInLogG_libGen x c _ x.log ?_ (Equiv.Whole.RunHypF3.LogExt.refl _) (fun _ h => .inl h)
    ?_ ?_ hLG hMLG
  · cases id <;> rfl
  · intro j u hu hj aid ha
    left
    cases id with
    | IId y =>
      simp only [Equiv.Sim.Call.callWrite, locals_withLocals, Equiv.Sim.RMLaw.lookup_add] at hu
      split at hu
      · cases hu; simp [RelF3.dvAids, Vellvm.Semantics.Implementations.Memory.NONE] at ha
      · exact ⟨j, u, hu, hj, ha⟩
    | IVoid _ => exact ⟨j, u, hu, hj, ha⟩
  · intro a mb aid0 hb
    have hb' : read_byte_raw_mem (Equiv.Ops.memV σ') a = some (mb, some aid0) := by
      cases id <;> exact hb
    rcases hbf a mb (some aid0) hb' with h | h
    · exact .inl h
    · right; right
      intro aid ha
      rcases h with ⟨v, rfl⟩ | rfl
      · simp [GlueF4.mbAids] at ha
      · simp [GlueF4.mbAids, Vellvm.Semantics.MemoryBytes.poison_memory_byte, GlueF4.mbitAids] at ha

end Equiv.Whole.WalkLibLocalsF5
