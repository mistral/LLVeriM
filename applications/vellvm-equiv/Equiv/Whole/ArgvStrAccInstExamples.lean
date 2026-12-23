import Equiv.Whole.ArgvStrAccInst
import Equiv.Whole.AAWitnessRetTplKB
import Equiv.Whole.LogClosedAtF0
import Equiv.Whole.MemF6InitF6Ext6
import Equiv.Whole.F6EntryF0
import Equiv.Whole.RelocFreshEntryAAExamples
import Equiv.Whole.AALinksF0FreeMutWitRetReach

/-!
# Rule 6 for F3.inst per position

A reached instance and a mutation for `ArgvStrAccInst`'s core `accOffP_of_valRel`, on corpus
`witness_ret.ll` (in F6, two `malloc(8)`s then `store i32 40, ptr %p`).

* `wr_store_at`: from any main entry, the `store` head (index 2) is reached with the access
  operand `%p` (`headAccessOps`) bound to a pointer `(a, some [aid])`.
* `accOffP_witness_ret_store_at`: at that head `aid` is not `argv`'s (`accessAid_notArgv`), and for
  every injective `ι` with `argv`'s ids at `sb`/`sb + 1` and `aid` at `(b, base)`, the FVM pointer
  `%p` is related to is `AccOffP sb` (`accOffP_of_valRel`, all premises discharged by producers:
  `corrP_witness_ret`, `inF6_witness_ret`, `entrySealedP_of_inF6`, `witness_ret_aa`'s NoWildAccess).
* `accOffP_witness_ret_store_F0`: the same at `F6EntryF0.F0 witness_retP`, with the concrete
  injective map `ιW aid 8` (`argv` at blocks 5 and 6), so the premises are jointly satisfiable.
* **Mutation** `not_accOffP_witness_ret_store_nonInj`: at the same reached head, `ιW aid 5` puts
  `%p`'s id onto `argv`'s string block 5. It keeps `h2` and `h1` but is not injective, relates `%p`
  to a pointer into block 5, and that pointer is not `AccOffP 5`. So `hI` is needed.

The instance goes through the core `accOffP_of_valRel`, not through `strAcc_inst_of_mid`: a reached
`MidBlockF6At` position needs the chain's (ChainF6) reached instance.
-/

namespace Equiv.Whole.ArgvStrAccInstExamples
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations
open Equiv.Whole.AARelocWitnessF6More Equiv.Whole.AAWitnessRetNoObs
open Equiv.Bridge (PtrMap PtrRel ValRel)
open Equiv.Whole.ArgvStrEq (AccOffP AccOff argvBlks accOffP_of_valRel)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

open Equiv.Whole.AASinkExamples (mallocPos vstep6_malloc8 lookup_malloc8 lookup_malloc8_ne) in
open Equiv.Whole.LogClosedAtExamples (reach6_of_entry entry_abE_at) in
set_option maxRecDepth 100000 in
theorem wr_store_at {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 witness_retP e) :
    ∃ (x : VPos) (a : Z) (aid : N), Reach6 witness_retP e.1 x ∧
      headAccessOps x = [(ptrT, EXP_Ident (ID_Local pId))] ∧
      Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) := by
  obtain ⟨hdf, hfind, hargs, -⟩ := witness_ret_facts
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, hcode⟩ := wr_code
  obtain ⟨hx, -, -, -⟩ := entry_abE_at witness_retP witness_retM witness_retDf witness_retB0
    modF4_witness_ret (by rw [lower_witness_ret]; decide +kernel) (by rw [lower_witness_ret]; decide +kernel)
    (by rw [lower_witness_ret]; decide +kernel) (by rw [lower_witness_ret]; decide +kernel)
    (F6.nodup_of_inF6 inF6_witness_ret)
    (by rw [lower_witness_ret, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold witness_retDf witness_retV; rfl) hargs hfind he
  have hR0 := reach6_of_entry he
  have hmd : ∀ i ∈ witness_retB0.blk_code, metadata_range i.2 = none := AAWitnessRetTplLib.wr_md
  rw [hcode] at hmd
  have hm1 : metadata_range m1 = none := hmd (mallocI8 pId m1) (by simp)
  have hm2 : metadata_range m2 = none := hmd (mallocI8 qId m2) (by simp)
  let x0 := e.2.2.2.2
  have hxc : x0.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: storeI 0 c40 pId m3 :: storeI 1 c2 qId m4 ::
      loadI aId pId m5 :: loadI bId qId m6 :: addI m7 :: freeI 2 qId m8 :: [freeI 3 pId m9] := by rw [hx, hcode]
  have st1 := vstep6_malloc8 (lower witness_retP) e.1 x0 pId m1 hm1 _ hxc
  let x1 := mallocPos x0 pId (mallocI8 qId m2 :: storeI 0 c40 pId m3 :: storeI 1 c2 qId m4 ::
      loadI aId pId m5 :: loadI bId qId m6 :: addI m7 :: freeI 2 qId m8 :: [freeI 3 pId m9])
  have st2 := vstep6_malloc8 (lower witness_retP) e.1 x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (storeI 0 c40 pId m3 :: storeI 1 c2 qId m4 ::
      loadI aId pId m5 :: loadI bId qId m6 :: addI m7 :: freeI 2 qId m8 :: [freeI 3 pId m9])
  have hR2 : Reach6 witness_retP e.1 x2 := Reach6.steps hR0 (.step st1 (.step st2 (.refl _)))
  have hp2 : Maps.lookup pId (locals x2.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x0.st, some [np8 x0.st]))) := by
    show Maps.lookup pId (locals (malloc8St x1.st qId)) = _
    rw [lookup_malloc8_ne _ _ _ AAWitnessRetTplLib.qId_ne_pId]; exact lookup_malloc8 _ _
  have hO : headAccessOps x2 = [(ptrT, EXP_Ident (ID_Local pId))] := by
    unfold headAccessOps headAccess GlueF4.headMemIntr; rfl
  exact ⟨x2, _, _, hR2, hO, hp2⟩

/-- `ι` with `argv`'s ids at `5` (aid 2) and `6` (aid 1) and `aid` at `b`. -/
def ιW (aid : N) (b : LLVM2Lean.IR.BlockId) : PtrMap :=
  ⟨fun a => if a = N.ofNat 1 then some (6, 0) else if a = N.ofNat 2 then some (5, 0)
    else if a = aid then some (b, 0) else none⟩

theorem ιW_h2 (aid : N) (b : LLVM2Lean.IR.BlockId) : (ιW aid b).blockOf (N.ofNat 2) = some (5, 0) := by
  simp [ιW]; decide

theorem ιW_h1 (aid : N) (b : LLVM2Lean.IR.BlockId) : (ιW aid b).blockOf (N.ofNat 1) = some (5 + 1, 0) := by
  simp [ιW]

theorem ιW_aid {aid : N} (h1 : aid ≠ N.ofNat 1) (h2 : aid ≠ N.ofNat 2) (b : LLVM2Lean.IR.BlockId) :
    (ιW aid b).blockOf aid = some (b, 0) := by
  simp [ιW, h1, h2]

theorem ιW_injective (aid : N) : (ιW aid 8).Injective := by
  have hc : ∀ {a b base}, (ιW aid 8).blockOf a = some (b, base) →
      (a = N.ofNat 1 ∧ b = 6) ∨ (a = N.ofNat 2 ∧ b = 5) ∨ (a = aid ∧ b = 8) := by
    intro a b base h
    simp only [ιW] at h
    by_cases ha : a = N.ofNat 1
    · simp only [ha, ↓reduceIte] at h; cases h; exact .inl ⟨ha, rfl⟩
    simp only [ha, ↓reduceIte] at h
    by_cases hb : a = N.ofNat 2
    · simp only [hb, ↓reduceIte] at h; cases h; exact .inr (.inl ⟨hb, rfl⟩)
    simp only [hb, ↓reduceIte] at h
    by_cases hd : a = aid
    · simp only [hd, ↓reduceIte] at h; cases h; exact .inr (.inr ⟨hd, rfl⟩)
    simp only [hd, ↓reduceIte] at h; cases h
  refine ⟨fun a b base h => ?_, fun a a' b base base' h h' => ?_⟩
  · rcases hc h with ⟨-, hb⟩ | ⟨-, hb⟩ | ⟨-, hb⟩ <;> (subst hb; decide)
  · rcases hc h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases hc h' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;>
      first | (rw [ha, ha']; done) | exact absurd (hb.symm.trans hb') (by decide)

open Equiv.Whole.ArgvStrAccess (accessAid_notArgv) in
/-- **The reached store, through the core**: from any main entry of `witness_ret.ll`, the
`store i32 40, ptr %p` head is reached with `%p ↦ (a, some [aid])`, `aid` is not `argv`'s, and
under every injective `ι` that puts `argv`'s ids at `sb`/`sb+1` and `aid` at `(b, base)`, the
FVM pointer `%p` is related to satisfies `AccOffP sb`. -/
theorem accOffP_witness_ret_store_at {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos}
    (he : Entry6 witness_retP e) :
    ∃ (x : VPos) (a : Z) (aid : N), Reach6 witness_retP e.1 x ∧
      headAccessOps x = [(ptrT, EXP_Ident (ID_Local pId))] ∧
      Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
      ¬ RelF6.ArgvAid aid ∧
      ∀ (ι : PtrMap) (sb : LLVM2Lean.IR.BlockId) (b1 b2 base : Z) (b : LLVM2Lean.IR.BlockId),
        ι.Injective → ι.blockOf (N.ofNat 2) = some (sb, b2) → ι.blockOf (N.ofNat 1) = some (sb + 1, b1) →
        ι.blockOf aid = some (b, base) →
        AccOffP sb (.ptr (.val ⟨b, BitVec.ofInt 64 (a.toInt - base.toInt), []⟩)) := by
  obtain ⟨x, a, aid, hR, hO, hl⟩ := wr_store_at he
  obtain ⟨ws, hc⟩ := corrP_witness_ret.1
  have hS0 := MemF6InitF6Ext6.entrySealedP_of_inF6 inF6_witness_ret corrP_witness_ret
  have hW := AAWitnessRetTplKB.witness_ret_aa.2.1.noWild
  have ho : ((DTYPE_Base DTYPE_Pointer : dtyp), EXP_Ident (ID_Local pId)) ∈ headAccessOps x := by
    rw [hO]; exact List.mem_singleton_self _
  have he' : Equiv.Whole.RunHypF3.EvalTo e.1 (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Local pId)) x.st
      (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) := fun r _ k => VRun_atom r _ _ k _ _ hl
  obtain ⟨aid', haid, hna⟩ := accessAid_notArgv hc inF6_witness_ret hS0 hW hR ho he'
  cases haid
  refine ⟨x, a, aid, hR, hO, hl, hna, fun ι sb b1 b2 base b hI h2 h1 hb => ?_⟩
  exact accOffP_of_valRel hc inF6_witness_ret hS0 hW hR ho he' (.ptr _ _ (PtrRel.alloc a aid b base hb)) hI h2 h1

/-- **Rule 6 instance at `F0`**: the `store` head of `witness_ret.ll` is reached at
`F6EntryF0.F0 witness_retP`, and an injective `ι` with `argv`'s ids at blocks `5`/`6` and `%p`'s
id at block `8` exists (`ιW`); `%p` is `ValRel`-related under it to a block-8 pointer, and that
pointer satisfies `AccOffP 5` (through `accOffP_of_valRel`, not by computation alone). -/
theorem accOffP_witness_ret_store_F0 :
    ∃ (x : VPos) (a : Z) (aid : N), Reach6 witness_retP (F6EntryF0.F0 witness_retP) x ∧
      headAccessOps x = [(ptrT, EXP_Ident (ID_Local pId))] ∧
      Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
      (ιW aid 8).Injective ∧ (ιW aid 8).blockOf (N.ofNat 2) = some (5, 0) ∧
      (ιW aid 8).blockOf (N.ofNat 1) = some (5 + 1, 0) ∧
      ValRel (ιW aid 8) (DTYPE_Base DTYPE_Pointer) (DVALUE_Base (DVALUE_Pointer (a, some [aid])))
        (.ptr (.val ⟨8, BitVec.ofInt 64 (a.toInt - (0 : Z).toInt), []⟩)) ∧
      AccOffP 5 (.ptr (.val ⟨8, BitVec.ofInt 64 (a.toInt - (0 : Z).toInt), []⟩)) := by
  obtain ⟨he, hF⟩ := F6EntryF0.F0_spec AALinksF0FreeMutWitRetReach.wr_entry
  rw [← hF]
  obtain ⟨x, a, aid, hR, hO, hl, hna, hall⟩ := accOffP_witness_ret_store_at he
  have h1 : aid ≠ N.ofNat 1 := fun h => hna (.inl h)
  have h2 : aid ≠ N.ofNat 2 := fun h => hna (.inr h)
  exact ⟨x, a, aid, hR, hO, hl, ιW_injective aid, ιW_h2 aid 8, ιW_h1 aid 8,
    .ptr _ _ (PtrRel.alloc a aid 8 0 (ιW_aid h1 h2 8)),
    hall _ 5 0 0 0 8 (ιW_injective aid) (ιW_h2 aid 8) (ιW_h1 aid 8) (ιW_aid h1 h2 8)⟩

/-- **Mutation (rule 6): `hI` is needed.** At the same reached `store` head, the map `ιW aid 5`
puts `%p`'s id onto `argv`'s string block `5`. It still satisfies `h2` and `h1`, it is not
injective, it relates `%p` to an FVM pointer into block `5`, and that pointer is not `AccOffP 5`. -/
theorem not_accOffP_witness_ret_store_nonInj :
    ∃ (x : VPos) (a : Z) (aid : N), Reach6 witness_retP (F6EntryF0.F0 witness_retP) x ∧
      headAccessOps x = [(ptrT, EXP_Ident (ID_Local pId))] ∧
      Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
      ¬ (ιW aid 5).Injective ∧ (ιW aid 5).blockOf (N.ofNat 2) = some (5, 0) ∧
      (ιW aid 5).blockOf (N.ofNat 1) = some (5 + 1, 0) ∧
      ValRel (ιW aid 5) (DTYPE_Base DTYPE_Pointer) (DVALUE_Base (DVALUE_Pointer (a, some [aid])))
        (.ptr (.val ⟨5, BitVec.ofInt 64 (a.toInt - (0 : Z).toInt), []⟩)) ∧
      ¬ AccOffP 5 (.ptr (.val ⟨5, BitVec.ofInt 64 (a.toInt - (0 : Z).toInt), []⟩)) := by
  obtain ⟨he, hF⟩ := F6EntryF0.F0_spec AALinksF0FreeMutWitRetReach.wr_entry
  rw [← hF]
  obtain ⟨x, a, aid, hR, hO, hl, hna, -⟩ := accOffP_witness_ret_store_at he
  have h1 : aid ≠ N.ofNat 1 := fun h => hna (.inl h)
  have h2 : aid ≠ N.ofNat 2 := fun h => hna (.inr h)
  refine ⟨x, a, aid, hR, hO, hl, fun hI => h2 (hI.2 _ _ 5 0 0 (ιW_aid h1 h2 5) (ιW_h2 aid 5)),
    ιW_h2 aid 5, ιW_h1 aid 5, .ptr _ _ (PtrRel.alloc a aid 5 0 (ιW_aid h1 h2 5)), ?_⟩
  rintro (⟨r, h, hn⟩ | h)
  · simp at h; subst h; simp [Equiv.Whole.ArgvStrEq.argvBlks] at hn
  · simp at h

end Equiv.Whole.ArgvStrAccInstExamples
