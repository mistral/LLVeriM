import Equiv.Whole.AALinksF0FreeMutWitRet
import Equiv.Whole.LogClosedAtF0
import Equiv.Whole.AARelocSinkF6
import Equiv.Whole.F6EntryF0
import Equiv.Whole.RunHypF3Flags23
import Equiv.Whole.RelocFreshEntryAAExamples
import Equiv.Whole.AAWitnessRetTplLib
import Equiv.Whole.F6PtrMixRun

/-!
# `witness_ret.ll`'s `free` heads are reached at `F0`

Both `free` heads of
`witness_ret.ll` (block indices 7 and 8, `free(%q)` and `free(%p)`) are reached at
`F0 witness_retP`, so `AALinksF0FreeMut.freeZeroOk_witness_ret` is exercised at real heads.

* `wr_heads_at`: from any main entry `e` (`Entry6 witness_retP e`), the walk entry → `malloc(8)` →
  `malloc(8)` → `store i32 40, %p` → `store i32 2, %q` → `load %p` → `load %q` → `add` reaches the
  `free(%q)` head (index 7) with `%q` a pointer `(aq, some [aidq])`, and one more `free` step reaches
  the `free(%p)` head (index 8) with `%p` a pointer `(ap, some [aidp])`. Both positions are
  `Reach6 witness_retP e.1`.
* `wr_entry`: `witness_ret.ll` has a main entry (`reach6_main0_entry`, then
  `RelocTestAA.FreshExamples.entry_of_reach6'`).
* `wr_free_reached_F0`: `wr_heads_at` at the entry `F0_spec` chooses, so the table is
  `F6EntryF0.F0 witness_retP`.
* `wr_free_reach`: the statement verbatim,
  `∃ x, Reach6 witness_retP (F0 witness_retP) x ∧ ∃ t y, headFree x = some (t, EXP_Ident (ID_Local y))`.
* `wr_free_reached_ne0`: `wr_free_reached_F0` with `AALinksF0FreeMut.wr_free_ne0` at both heads, so
  the freed addresses are non-zero there (the premise `freeZeroOk_of_ne0` discharges).

Helpers: `i32_bytes` and `load_i32` (an `i32` load from 4 bytes written by a `store i32` returns an
`i32`), and `heapV_setMem`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.AALinksF0FreeMutWitRetReach
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Numeric
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations
open Equiv.Whole.AARelocWitnessF6More Equiv.Whole.AAWitnessRetNoObs
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- The bytes `store i32` writes decode to an `i32`. -/
theorem i32_bytes (x : Vellvm.Numeric.Integers.bit_int 32) : ∃ i, Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue
    (baseBytes (DTYPE_I 32) (DVALUE_I 32 x)) i32 = Vellvm.Semantics.EOU.raise_ret (DVALUE_Base (DVALUE_I 32 i)) := by
  rw [baseBytes, F6RunHypInst.ss_i32N4]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map, Equiv.Ops.baseGen]
  rw [Equiv.Sim.memory_bytes_to_dvalue_base_eq]
  have h1 : ((Npos 32).modulo 8).eqb 0 = true := by decide +kernel
  have h2 : (Vellvm.Semantics.Implementations.Sizeof.round_up_to_eight (Npos 32)).div 8 = 4 := by decide +kernel
  simp [h1, h2, Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue_base, Vellvm.Semantics.MemoryBytes.absorb_pois,
    Vellvm.Semantics.EOU.catch_pois, Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp,
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp, Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_int]
  simp only [Vellvm.Semantics.MemoryBytes.memory_byte_of_dvalue_bv]
  exact ⟨_, rfl⟩

/-- An `i32` load from 4 bytes holding a stored `i32`, all owned by `aid`, returns an `i32` and keeps the
state. -/
theorem load_i32 (σ : state) (a : Z) (aid : N) (x : Vellvm.Numeric.Integers.bit_int 32)
    (hrd : ∀ (k : Nat) (hk : k < 4), read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (a.toInt + k)) =
      some ((baseBytes (DTYPE_I 32) (DVALUE_I 32 x))[k]'(by
        rw [baseBytes, List.length_map, List.length_range, F6RunHypInst.ss_i32N4]; exact hk), some aid)) :
    ∃ i, memM_interp (E := MCFGEbot) (handle_memoryM (Load i32 (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))) σ =
      Ret (σ, DVALUE_Base (DVALUE_I 32 i)) := by
  have hlen : (baseBytes (DTYPE_I 32) (DVALUE_I 32 x)).length = 4 := by
    rw [baseBytes, List.length_map, List.length_range, F6RunHypInst.ss_i32N4]
  obtain ⟨vbs, hl, hv, hr⟩ := Equiv.Ops.runMemE_read_bytes σ a aid
    (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32)
    (fun k hk => ⟨_, hrd k (by rw [F6RunHypInst.ss_i32N4] at hk; exact hk)⟩)
  have hvbs : vbs = baseBytes (DTYPE_I 32) (DVALUE_I 32 x) := by
    apply List.ext_getElem (by rw [hl, F6RunHypInst.ss_i32N4, hlen])
    intro k h1 h2
    have h := hv k (by rw [← hl]; exact h1)
    rw [hrd k (by omega)] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  obtain ⟨i, hi⟩ := i32_bytes x
  refine ⟨i, ?_⟩
  rw [Equiv.Ops.memM_interp_eq_runMemE]
  show Vellvm.Semantics.LLVMEvents.EOU_to_itree (Equiv.Ops.runMemE (handle_memoryM (Load i32 (Equiv.Ops.vptr (a, some [aid])))) σ) = _
  rw [Equiv.Ops.load_run, hr, hvbs]
  show Vellvm.Semantics.LLVMEvents.EOU_to_itree ((fun v => (σ, v)) <$> Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue _ i32) = _
  rw [hi]; rfl

/-- `VState.setMem` leaves Vellvm's heap map unchanged. -/
theorem heapV_setMem (σ : Equiv.Bridge.VState) (M : @memory ParamsV) :
    Equiv.Ops.heapV (Equiv.Ops.VState.setMem σ M) = Equiv.Ops.heapV σ := rfl

open Equiv.Whole.AASinkExamples (mallocPos vstep6_malloc8 lookup_malloc8 lookup_malloc8_ne) in
open Equiv.Whole.RunHypF3Reach (store_step hal4) in
open Equiv.Whole.LogClosedAtExamples (reach6_of_entry entry_abE_at) in
open Equiv.Whole.AAWitnessRetTplSteps (malloc8_read_in malloc8_read_out malloc8_heap) in
open Equiv.Whole.F6PtrMixRun (read_setRange_in read_setRange_out) in
set_option maxRecDepth 100000 in
/-- **The walk**: from any main entry of `witness_ret.ll`, the `free(%q)` head (index 7) and the
`free(%p)` head (index 8) are reached at the entry's table, each with its freed local bound to a
pointer `(addr, some [aid])`. -/
theorem wr_heads_at {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 witness_retP e) :
    ∃ (x7 x8 : VPos) (aq ap : Z) (aidq aidp : N),
      Reach6 witness_retP e.1 x7 ∧ Reach6 witness_retP e.1 x8 ∧
      GlueF4.headFree x7 = some (ptrT, EXP_Ident (ID_Local qId)) ∧
      GlueF4.headFree x8 = some (ptrT, EXP_Ident (ID_Local pId)) ∧
      Maps.lookup qId (locals x7.st) = some (DVALUE_Base (DVALUE_Pointer (aq, some [aidq]))) ∧
      Maps.lookup pId (locals x8.st) = some (DVALUE_Base (DVALUE_Pointer (ap, some [aidp]))) := by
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
  have hlmd : ∀ i ∈ witness_retB0.blk_code, Equiv.Corr.loadMdNone i.2 = true := AAWitnessRetTplFacts.wr_loadMd
  rw [hcode] at hmd hlmd
  have hm1 : metadata_range m1 = none := hmd (mallocI8 pId m1) (by simp)
  have hm2 : metadata_range m2 = none := hmd (mallocI8 qId m2) (by simp)
  have hm8 : metadata_range m8 = none := hmd (freeI 2 qId m8) (by simp)
  have hl5 : Equiv.Corr.loadMdNone m5 = true := hlmd (loadI aId pId m5) (by simp)
  have hl6 : Equiv.Corr.loadMdNone m6 = true := hlmd (loadI bId qId m6) (by simp)
  let x0 := e.2.2.2.2
  let st0 := x0.st
  have hxc : x0.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: storeI 0 c40 pId m3 :: storeI 1 c2 qId m4 ::
      loadI aId pId m5 :: loadI bId qId m6 :: addI m7 :: freeI 2 qId m8 :: [freeI 3 pId m9] := by rw [hx, hcode]
  -- the two `malloc(8)`s
  have st1 := vstep6_malloc8 (lower witness_retP) e.1 x0 pId m1 hm1 _ hxc
  let x1 := mallocPos x0 pId (mallocI8 qId m2 :: storeI 0 c40 pId m3 :: storeI 1 c2 qId m4 ::
      loadI aId pId m5 :: loadI bId qId m6 :: addI m7 :: freeI 2 qId m8 :: [freeI 3 pId m9])
  have st2 := vstep6_malloc8 (lower witness_retP) e.1 x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (storeI 0 c40 pId m3 :: storeI 1 c2 qId m4 ::
      loadI aId pId m5 :: loadI bId qId m6 :: addI m7 :: freeI 2 qId m8 :: [freeI 3 pId m9])
  let st1' := x1.st
  let st2' := x2.st
  have h8 : (nk8 st1').toInt = (nk8 st0).toInt + 8 := nk8_after st0 pId
  have hd0 : (8:Int) ∣ (nk8 st0).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  have hd1 : (8:Int) ∣ (nk8 st1').toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  have hpos : 0 < (nk8 st0).toInt := Equiv.Sim.VMainF1.next_key_pos _ _
  have hp2 : Maps.lookup pId (locals st2') = some (DVALUE_Base (DVALUE_Pointer (nk8 st0, some [np8 st0]))) := by
    show Maps.lookup pId (locals (malloc8St st1' qId)) = _
    rw [lookup_malloc8_ne _ _ _ AAWitnessRetTplLib.qId_ne_pId]; exact lookup_malloc8 _ _
  have hq2 : Maps.lookup qId (locals st2') = some (DVALUE_Base (DVALUE_Pointer (nk8 st1', some [np8 st1']))) :=
    lookup_malloc8 _ _
  -- `store i32 40, ptr %p`
  obtain ⟨i40, hv40⟩ : ∃ i, atomVal (locals st2') (some i32) c40 = some (DVALUE_Base (DVALUE_I 32 i)) := ⟨_, rfl⟩
  have hown3 : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 32))).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV st2'.1) (Z.ofInt ((nk8 st0).toInt + i)) = some (mb, some (np8 st0)) := by
    intro i hi
    rw [F6RunHypInst.ss_i32N4] at hi
    show ∃ mb, read_byte_raw_mem (Equiv.Ops.memV (malloc8St st1' qId).1) _ = _
    rw [malloc8_read_out st1' qId _ (by rw [Z.toInt_ofInt]; omega)]
    exact ⟨_, malloc8_read_in st0 pId i (by omega)⟩
  let σ3 := Equiv.Ops.VState.setMem st2'.1 (Equiv.Ops.setRange (Equiv.Ops.memV st2'.1) (np8 st0) (nk8 st0).toInt
    (baseBytes (DTYPE_I 32) (DVALUE_I 32 i40)))
  have hrun3 : RunsTo e.1 (denote_instr (storeI 0 c40 pId m3) x2.top.va) st2' () (σ3, st2'.2) :=
    store_step e.1 0 i32 ptrT c40 (EXP_Ident (ID_Local pId)) [al4] m3 x2.top.va st2' _
      (nk8 st0, some [np8 st0]) _ hv40 hp2 (hal4 _ _ (Int.dvd_trans ⟨2, rfl⟩ hd0))
      (store_base_eq (DTYPE_I 32) _ st2'.1 (nk8 st0) (np8 st0) hown3)
  have st3 := vstep6_instr (q := lower witness_retP) (F := e.1) x2.top _ _ x2.callers st2' (σ3, st2'.2)
    x2.log x2.log rfl rfl hrun3 rfl ⟨rfl, rfl⟩ (by dsimp only)
  let fr3 := { x2.top with code := (storeI 1 c2 qId m4 :: loadI aId pId m5 :: loadI bId qId m6 :: addI m7 ::
    freeI 2 qId m8 :: [freeI 3 pId m9]) }
  let s3 : FusedS := (σ3, st2'.2)
  -- `store i32 2, ptr %q`
  obtain ⟨i2, hv2⟩ : ∃ i, atomVal (locals s3) (some i32) c2 = some (DVALUE_Base (DVALUE_I 32 i)) := ⟨_, rfl⟩
  have hq3 : Maps.lookup qId (locals s3) = some (DVALUE_Base (DVALUE_Pointer (nk8 st1', some [np8 st1']))) := by
    rw [show locals s3 = locals st2' from FreeF4Examples.locals_pair σ3 st2']; exact hq2
  have hp3 : Maps.lookup pId (locals s3) = some (DVALUE_Base (DVALUE_Pointer (nk8 st0, some [np8 st0]))) := by
    rw [show locals s3 = locals st2' from FreeF4Examples.locals_pair σ3 st2']; exact hp2
  have hlen4 : ∀ x : Vellvm.Numeric.Integers.bit_int 32, (baseBytes (DTYPE_I 32) (DVALUE_I 32 x)).length = 4 := by
    intro x; rw [baseBytes, List.length_map, List.length_range, F6RunHypInst.ss_i32N4]
  have hown4 : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 32))).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s3.1) (Z.ofInt ((nk8 st1').toInt + i)) = some (mb, some (np8 st1')) := by
    intro i hi
    rw [F6RunHypInst.ss_i32N4] at hi
    show ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ3) _ = _
    rw [read_setRange_out _ _ _ _ _ (by rw [Z.toInt_ofInt, hlen4]; omega)]
    exact ⟨_, malloc8_read_in st1' qId i (by omega)⟩
  let σ4 := Equiv.Ops.VState.setMem σ3 (Equiv.Ops.setRange (Equiv.Ops.memV σ3) (np8 st1') (nk8 st1').toInt
    (baseBytes (DTYPE_I 32) (DVALUE_I 32 i2)))
  have hrun4 : RunsTo e.1 (denote_instr (storeI 1 c2 qId m4) fr3.va) s3 () (σ4, s3.2) :=
    store_step e.1 1 i32 ptrT c2 (EXP_Ident (ID_Local qId)) [al4] m4 fr3.va s3 _
      (nk8 st1', some [np8 st1']) _ hv2 hq3 (hal4 _ _ (Int.dvd_trans ⟨2, rfl⟩ hd1))
      (store_base_eq (DTYPE_I 32) _ s3.1 (nk8 st1') (np8 st1') hown4)
  have st4 := vstep6_instr (q := lower witness_retP) (F := e.1) fr3 (storeI 1 c2 qId m4)
    (loadI aId pId m5 :: loadI bId qId m6 :: addI m7 :: freeI 2 qId m8 :: [freeI 3 pId m9]) x2.callers s3 (σ4, s3.2)
    x2.log x2.log rfl rfl hrun4 rfl ⟨rfl, rfl⟩ (by dsimp only)
  let fr4 := { fr3 with code := (loadI aId pId m5 :: loadI bId qId m6 :: addI m7 ::
    freeI 2 qId m8 :: [freeI 3 pId m9]) }
  let s4 : FusedS := (σ4, s3.2)
  -- the bytes of both blocks at `σ4`
  have hrdP : ∀ (k : Nat) (hk : k < 4), read_byte_raw_mem (Equiv.Ops.memV σ4) (Z.ofInt ((nk8 st0).toInt + k)) =
      some ((baseBytes (DTYPE_I 32) (DVALUE_I 32 i40))[k]'(by rw [hlen4]; exact hk), some (np8 st0)) := by
    intro k hk
    show read_byte_raw_mem (Equiv.Ops.memV (Equiv.Ops.VState.setMem σ3 _)) _ = _
    rw [read_setRange_out _ _ _ _ _ (by rw [Z.toInt_ofInt, hlen4]; omega)]
    exact read_setRange_in _ _ _ _ k (by rw [hlen4]; exact hk)
  have hrdQ : ∀ (k : Nat) (hk : k < 4), read_byte_raw_mem (Equiv.Ops.memV σ4) (Z.ofInt ((nk8 st1').toInt + k)) =
      some ((baseBytes (DTYPE_I 32) (DVALUE_I 32 i2))[k]'(by rw [hlen4]; exact hk), some (np8 st1')) :=
    fun k hk => read_setRange_in _ _ _ _ k (by rw [hlen4]; exact hk)
  -- `%a = load i32, ptr %p`
  have hl4 : locals s4 = locals s3 := FreeF4Examples.locals_pair σ4 s3
  have hp4 : Maps.lookup pId (locals s4) = some (DVALUE_Base (DVALUE_Pointer (nk8 st0, some [np8 st0]))) := by
    rw [hl4]; exact hp3
  have hq4 : Maps.lookup qId (locals s4) = some (DVALUE_Base (DVALUE_Pointer (nk8 st1', some [np8 st1']))) := by
    rw [hl4]; exact hq3
  have hs41 : s4.1 = σ4 := rfl
  obtain ⟨ia, hlda⟩ := load_i32 σ4 (nk8 st0) (np8 st0) i40 hrdP
  have hal5 := hal4 (nk8 st0) (np8 st0) (Int.dvd_trans ⟨2, rfl⟩ hd0) (RunHypF3frExamples.loadAlignMsg m5)
  rw [← hs41] at hlda
  have hrun5 : RunsTo e.1 (denote_instr (loadI aId pId m5) fr4.va) s4 ()
      (withLocals (σ4, s4.2) (Maps.add aId (DVALUE_Base (DVALUE_I 32 ia)) (locals s4))) :=
    RunHypF3frExamples.load_step e.1 aId i32 ptrT (EXP_Ident (ID_Local pId)) [al4] m5 fr4.va
      s4 _ _ σ4 hl5 hp4 hal5 hlda
  let s5 : FusedS := withLocals (σ4, s4.2) (Maps.add aId (DVALUE_Base (DVALUE_I 32 ia)) (locals s4))
  have st5 := vstep6_instr (q := lower witness_retP) (F := e.1) fr4 (loadI aId pId m5)
    (loadI bId qId m6 :: addI m7 :: freeI 2 qId m8 :: [freeI 3 pId m9]) x2.callers s4 s5
    x2.log x2.log rfl rfl hrun5 rfl ⟨rfl, rfl⟩ (by simp only [s5, withLocals])
  let fr5 := { fr4 with code := (loadI bId qId m6 :: addI m7 :: freeI 2 qId m8 :: [freeI 3 pId m9]) }
  -- `%b = load i32, ptr %q`
  have hl5' : locals s5 = Maps.add aId (DVALUE_Base (DVALUE_I 32 ia)) (locals s4) := rfl
  have hq5 : Maps.lookup qId (locals s5) = some (DVALUE_Base (DVALUE_Pointer (nk8 st1', some [np8 st1']))) := by
    rw [hl5', Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]; exact hq4
  have hp5 : Maps.lookup pId (locals s5) = some (DVALUE_Base (DVALUE_Pointer (nk8 st0, some [np8 st0]))) := by
    rw [hl5', Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]; exact hp4
  have hs51 : s5.1 = σ4 := rfl
  obtain ⟨ib, hldb⟩ := load_i32 σ4 (nk8 st1') (np8 st1') i2 hrdQ
  have hal6 := hal4 (nk8 st1') (np8 st1') (Int.dvd_trans ⟨2, rfl⟩ hd1) (RunHypF3frExamples.loadAlignMsg m6)
  rw [← hs51] at hldb
  have hrun6 : RunsTo e.1 (denote_instr (loadI bId qId m6) fr5.va) s5 ()
      (withLocals (s5.1, s5.2) (Maps.add bId (DVALUE_Base (DVALUE_I 32 ib)) (locals s5))) :=
    RunHypF3frExamples.load_step e.1 bId i32 ptrT (EXP_Ident (ID_Local qId)) [al4] m6 fr5.va
      s5 _ _ _ hl6 hq5 hal6 hldb
  let s6 : FusedS := withLocals (s5.1, s5.2) (Maps.add bId (DVALUE_Base (DVALUE_I 32 ib)) (locals s5))
  have st6 := vstep6_instr (q := lower witness_retP) (F := e.1) fr5 (loadI bId qId m6)
    (addI m7 :: freeI 2 qId m8 :: [freeI 3 pId m9]) x2.callers s5 s6
    x2.log x2.log rfl rfl hrun6 rfl ⟨rfl, rfl⟩ (by simp only [s6, withLocals])
  let fr6 := { fr5 with code := (addI m7 :: freeI 2 qId m8 :: [freeI 3 pId m9]) }
  -- `%s = add i32 %a, %b`
  have hl6' : locals s6 = Maps.add bId (DVALUE_Base (DVALUE_I 32 ib)) (locals s5) := rfl
  have ha6 : Maps.lookup aId (locals s6) = some (DVALUE_Base (DVALUE_I 32 ia)) := by
    rw [hl6', Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide), hl5']; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hb6 : Maps.lookup bId (locals s6) = some (DVALUE_Base (DVALUE_I 32 ib)) := by
    rw [hl6']; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hq6 : Maps.lookup qId (locals s6) = some (DVALUE_Base (DVALUE_Pointer (nk8 st1', some [np8 st1']))) := by
    rw [hl6', Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]; exact hq5
  have hp6 : Maps.lookup pId (locals s6) = some (DVALUE_Base (DVALUE_Pointer (nk8 st0, some [np8 st0]))) := by
    rw [hl6', Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]; exact hp5
  obtain ⟨vs, hvs⟩ : ∃ v, opVal (locals s6) (OP_IBinop (ibinop.Add false false) i32 (EXP_Ident (ID_Local aId))
      (EXP_Ident (ID_Local bId))) = some (Vellvm.Semantics.EOU.raise_ret v) := by
    simp only [opVal, atomVal, ha6, hb6]; exact ⟨_, rfl⟩
  have hrun7 : RunsTo e.1 (denote_instr (addI m7) fr6.va) s6 () (withLocals s6 (Maps.add AAWitnessRetNoObs.sId vs (locals s6))) :=
    RunHypF3Flags23.op_run e.1 AAWitnessRetNoObs.sId _ m7 fr6.va s6 vs hvs
  let s7 : FusedS := withLocals s6 (Maps.add AAWitnessRetNoObs.sId vs (locals s6))
  have st7 := vstep6_instr (q := lower witness_retP) (F := e.1) fr6 (addI m7)
    (freeI 2 qId m8 :: [freeI 3 pId m9]) x2.callers s6 s7
    x2.log x2.log rfl rfl hrun7 rfl ⟨rfl, rfl⟩ (by simp only [s7, withLocals])
  let x7 : VPos := ⟨{ fr6 with code := (freeI 2 qId m8 :: [freeI 3 pId m9]) }, x2.callers, s7, x2.log⟩
  have hR7 : Reach6 witness_retP e.1 x7 :=
    Reach6.steps hR0 (.step st1 (.step st2 (.step st3 (.step st4 (.step st5 (.step st6 (.step st7 (.refl _))))))))
  have hl7 : locals s7 = Maps.add AAWitnessRetNoObs.sId vs (locals s6) := rfl
  have hq7 : Maps.lookup qId (locals s7) = some (DVALUE_Base (DVALUE_Pointer (nk8 st1', some [np8 st1']))) := by
    rw [hl7, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]; exact hq6
  have hp7 : Maps.lookup pId (locals s7) = some (DVALUE_Base (DVALUE_Pointer (nk8 st0, some [np8 st0]))) := by
    rw [hl7, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]; exact hp6
  have hf7 : GlueF4.headFree x7 = some (ptrT, EXP_Ident (ID_Local qId)) :=
    AARelocSinkF6.headFree_freeI x7 2 qId m8 _ rfl
  -- `free(%q)`
  obtain ⟨blk, hlq⟩ : ∃ blk, Vellvm.Utils.IntMaps.lookup (nk8 st1') (Equiv.Ops.heapV s7.1) = some blk := by
    have h : Vellvm.Utils.IntMaps.lookup (nk8 st1') (Equiv.Ops.heapV s7.1) =
        some ((Equiv.Bridge.allocPtrs (np8 st1') (nk8 st1') 8).reverse ++
          (Vellvm.Utils.IntMaps.lookup (nk8 st1') (Equiv.Ops.heapV st1'.1)).getD []) := by
      have hs7 : s7.1 = σ4 := rfl
      have hσ4 : Equiv.Ops.heapV σ4 = Equiv.Ops.heapV σ3 := heapV_setMem _ _
      have hσ3 : Equiv.Ops.heapV σ3 = Equiv.Ops.heapV st2'.1 := heapV_setMem _ _
      have hst2 : st2' = malloc8St st1' qId := rfl
      rw [hs7, hσ4, hσ3, hst2, malloc8_heap, ite_eq_left_iff]; intro h; exact absurd rfl h
    exact ⟨_, h⟩
  have h0 : (nk8 st1').toInt ≠ 0 := Int.ne_of_gt (Equiv.Sim.VMainF1.next_key_pos _ _)
  have r8 : RunsTo e.1 (denote_instr (freeI 2 qId m8) x7.top.va) s7 ()
      (Equiv.Ops.VState.freeHeap s7.1 (nk8 st1') blk, s7.2) :=
    FreeF4Examples.free_stepL e.1 qId 2 m8 hm8 x7.top.va s7 (nk8 st1') _ hq7 h0 blk hlq
  let x8 : VPos := ⟨{ fr6 with code := [freeI 3 pId m9] }, x2.callers,
    (Equiv.Ops.VState.freeHeap s7.1 (nk8 st1') blk, s7.2), x2.log⟩
  have st8 : VStep6 (lower witness_retP) e.1 x7 x8 :=
    ⟨.inr ⟨GlueF4.LibCallStep.intr _ _ _ x2.callers _ _ x2.log _ (string% "free") rfl rfl r8
      (show x2.log = x2.log from rfl), GlueF4.LibHeadOK.of_intr (n := string% "free") rfl rfl⟩, rfl⟩
  have hR8 : Reach6 witness_retP e.1 x8 := Reach6.steps hR7 (.step st8 (.refl _))
  have hp8 : Maps.lookup pId (locals x8.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 st0, some [np8 st0]))) := by
    rw [show locals x8.st = locals s7 from FreeF4Examples.locals_pair _ s7]; exact hp7
  have hf8 : GlueF4.headFree x8 = some (ptrT, EXP_Ident (ID_Local pId)) :=
    AARelocSinkF6.headFree_freeI x8 3 pId m9 _ rfl
  exact ⟨x7, x8, _, _, _, _, hR7, hR8, hf7, hf8, hq7, hp8⟩

/-- `witness_ret.ll` has a main entry (`Entry6`), so `F0 witness_retP` is the table of a real entry. -/
theorem wr_entry : ∃ e, Entry6 witness_retP e := by
  obtain ⟨hdf, hfind, hargs, -⟩ := witness_ret_facts
  obtain ⟨F, x, hR, -⟩ := reach6_main0_entry witness_retP witness_retM witness_retDf witness_retB0
    modF4_witness_ret (by rw [lower_witness_ret]; decide +kernel) (by rw [lower_witness_ret]; decide +kernel)
    (by rw [lower_witness_ret]; decide +kernel) (by rw [lower_witness_ret]; decide +kernel)
    (by rw [lower_witness_ret, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold witness_retDf witness_retV; rfl) hargs hfind
  obtain ⟨e, he, -⟩ := RelocTestAA.FreshExamples.entry_of_reach6' hR
  exact ⟨e, he⟩

/-- **Both `free` heads are reached at `F0`**: `wr_heads_at` at `F0_spec wr_entry`. -/
theorem wr_free_reached_F0 :
    ∃ (x7 x8 : VPos) (aq ap : Z) (aidq aidp : N),
      Reach6 witness_retP (F6EntryF0.F0 witness_retP) x7 ∧
      Reach6 witness_retP (F6EntryF0.F0 witness_retP) x8 ∧
      GlueF4.headFree x7 = some (ptrT, EXP_Ident (ID_Local qId)) ∧
      GlueF4.headFree x8 = some (ptrT, EXP_Ident (ID_Local pId)) ∧
      Maps.lookup qId (locals x7.st) = some (DVALUE_Base (DVALUE_Pointer (aq, some [aidq]))) ∧
      Maps.lookup pId (locals x8.st) = some (DVALUE_Base (DVALUE_Pointer (ap, some [aidp]))) := by
  obtain ⟨he, hF⟩ := F6EntryF0.F0_spec wr_entry
  rw [← hF]
  exact wr_heads_at he

/-- **The owed reach witness**, at the `free(%q)` head. -/
theorem wr_free_reach :
    ∃ x, Reach6 witness_retP (F6EntryF0.F0 witness_retP) x ∧
      ∃ t y, GlueF4.headFree x = some (t, EXP_Ident (ID_Local y)) := by
  obtain ⟨x7, -, -, -, -, -, hR7, -, hf7, -⟩ := wr_free_reached_F0
  exact ⟨x7, hR7, _, _, hf7⟩

/-- At both reached `free` heads the freed address is non-zero (`AALinksF0FreeMut.wr_free_ne0`), so
`freeZeroOk_witness_ret`'s `freeZeroOk_of_ne0` premise is met at real heads. -/
theorem wr_free_reached_ne0 :
    ∃ (x7 x8 : VPos) (aq ap : Z) (aidq aidp : N),
      Reach6 witness_retP (F6EntryF0.F0 witness_retP) x7 ∧
      Reach6 witness_retP (F6EntryF0.F0 witness_retP) x8 ∧
      GlueF4.headFree x7 = some (ptrT, EXP_Ident (ID_Local qId)) ∧
      GlueF4.headFree x8 = some (ptrT, EXP_Ident (ID_Local pId)) ∧
      Maps.lookup qId (locals x7.st) = some (DVALUE_Base (DVALUE_Pointer (aq, some [aidq]))) ∧
      Maps.lookup pId (locals x8.st) = some (DVALUE_Base (DVALUE_Pointer (ap, some [aidp]))) ∧
      aq.toInt ≠ 0 ∧ ap.toInt ≠ 0 := by
  obtain ⟨x7, x8, aq, ap, aidq, aidp, hR7, hR8, hf7, hf8, hq7, hp8⟩ := wr_free_reached_F0
  exact ⟨x7, x8, aq, ap, aidq, aidp, hR7, hR8, hf7, hf8, hq7, hp8,
    AALinksF0FreeMut.wr_free_ne0 x7 _ _ aq aidq hR7 hf7 hq7,
    AALinksF0FreeMut.wr_free_ne0 x8 _ _ ap aidp hR8 hf8 hp8⟩

end Equiv.Whole.AALinksF0FreeMutWitRetReach
