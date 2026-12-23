import Equiv.Whole.AAWitnessRetHeadOk
import Equiv.Whole.FreeF4Start
import Equiv.Whole.F6RunHypInst
import Equiv.Whole.FnF4AggI64RunHypPtrRun
import Equiv.Whole.WalkLibLocalsF6

/-!
# The steps of `witness_ret.ll`'s block

Table-independent lemmas for the run invariant table of `witness_ret.ll` (in
`AAWitnessRetTplFacts`). Each lemma gives Vellvm's state and the log after one instruction of
`witness_retB0.blk_code` (`AAWitnessRetNoObs.wr_code`), from the `RunsTo` and `logAfter`/`logAfterLib`
premises that the template's `TplInstr`/`TplLib` obligations receive:

* `wr_malloc_res`: `%y = call ptr @malloc(i64 8)` runs to `malloc8St` and logs `⟨nk8, 8, mallocAlign⟩`
  for `np8`. `malloc8_locals`, `malloc8_read_in`/`_out`, `malloc8_heap`, `malloc8_prov` give that
  state's locals, bytes, heap map and provenance. `nk8_le`/`keysBelow_malloc8`: from a key bound
  `B`, `nk8 ≤ B + 8` and the bound after the call is `B + 16`.
* `wr_store_res`: `store i32 c, ptr %y` (`c` a literal) writes 4 non-pointer bytes owned by `%y`'s
  allocation and keeps everything else (`log`, locals, heap map, provenance).
* `wr_load_res`, `wr_add_res`: only the result local changes.
* `wr_free_res`: `free(ptr %y)` at a heap root runs to `freeHeap` and keeps the log.
  `wr_free_keep`: with no root premise, `free` keeps the locals, the frame stack and the log.

No `sorry`. Standard axioms only.
-/

namespace Equiv.Whole.AAWitnessRetTplSteps
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations
open Equiv.Whole.AARelocWitnessF6More Equiv.Whole.AAWitnessRetNoObs
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## `malloc(8)` -/

/-- `malloc(8)`'s logged size. -/
abbrev size8N : N := Z.to_N (dvalue_base_int_unsigned (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
  (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))))))

theorem size8N_toNat : size8N.toNat = 8 := by decide +kernel

set_option maxRecDepth 10000 in
/-- **`%y = call ptr @malloc(i64 8)`**: the state is `malloc8St` and `np8` is logged at `nk8`
with size 8 and `mallocAlign`. -/
theorem wr_malloc_res {F : FTab} {y : raw_id} {m : List (metadata dtyp)} {x : VPos} {s' : FusedS}
    {log' : N → Option LogE} (hmd : metadata_range m = none)
    (hr : RunsTo F (denote_instr (mallocI8 y m) x.top.va) x.st () s')
    (hla : GlueF4.logAfterLib F (mallocI8 y m) x.st s' x.log log') :
    s' = malloc8St x.st y ∧
      log' = fun a => if a = np8 x.st then some ⟨nk8 x.st, size8N, GlueF4.mallocAlign⟩ else x.log a := by
  have hs := (Equiv.Whole.RunHypF3Reach.RunsTo.det hr (malloc8_step F y m hmd x.top.va x.st)).2
  subst hs
  have hM : GlueF4.isMallocExp mallocE = true := by decide +kernel
  unfold GlueF4.logAfterLib at hla
  simp only at hla
  simp only [hM, ↓reduceIte] at hla
  obtain ⟨v, vb, w, base, aid, hev, hvb, hw, hpo, hlog⟩ := hla
  have hv := Equiv.Whole.RunHypF3Reach.EvalTo.det hev
    (fun r _ k => VRun_atom r _ _ k _ _ (atom_c8 _))
  subst hv
  cases hvb
  have hlk : Maps.lookup y (locals (malloc8St x.st y)) =
      some (DVALUE_Base (DVALUE_Pointer (nk8 x.st, some [np8 x.st]))) :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  rw [hlk] at hw; cases hw
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpo
  obtain ⟨rfl, rfl⟩ := hpo
  exact ⟨rfl, hlog⟩

/-- `malloc8St`'s locals: `%y` is the new pointer, every other local is kept. -/
theorem malloc8_locals (st : FusedS) (y z : raw_id) :
    Maps.lookup z (locals (malloc8St st y)) =
      if y = z then some (DVALUE_Base (DVALUE_Pointer (nk8 st, some [np8 st]))) else Maps.lookup z (locals st) :=
  Equiv.Sim.RMLaw.lookup_add _ _ _ _

/-- `malloc8St`'s 8 new bytes, owned by `np8`. -/
theorem malloc8_read_in (st : FusedS) (y : raw_id) (j : Nat) (hj : j < 8) :
    read_byte_raw_mem (Equiv.Ops.memV (malloc8St st y).1) (Z.ofInt ((nk8 st).toInt + j)) =
      some (bytes8[j]'(by rw [bytes8_len]; exact hj), some (np8 st)) :=
  Equiv.Bridge.read_allocHeap_in { st.1 with state_provenance := np8 st } (np8 st) (nk8 st) bytes8 j
    (by rw [bytes8_len]; exact hj)

/-- `malloc8St` keeps every other byte. -/
theorem malloc8_read_out (st : FusedS) (y : raw_id) (z : Z)
    (hz : z.toInt < (nk8 st).toInt ∨ (nk8 st).toInt + 8 ≤ z.toInt) :
    read_byte_raw_mem (Equiv.Ops.memV (malloc8St st y).1) z = read_byte_raw_mem (Equiv.Ops.memV st.1) z := by
  show read_byte_raw_mem (Memory_stack_memory (state_memory_stack
    (Equiv.Bridge.VState.allocHeap { st.1 with state_provenance := np8 st } (np8 st) (nk8 st) bytes8))) z = _
  rw [Equiv.Bridge.read_allocHeap_out]
  intro j hj h
  rw [bytes8_len] at hj
  have := congrArg Z.toInt h
  rw [Z.toInt_ofInt] at this
  omega

/-- Every byte present before `malloc(8)` lies below `nk8`, and `nk8` is positive and 8-aligned. -/
theorem nk8_facts (st : FusedS) :
    0 < (nk8 st).toInt ∧ (8 : Int) ∣ (nk8 st).toInt ∧
      ∀ z o, read_byte_raw_mem (Equiv.Ops.memV st.1) z = some o → z.toInt < (nk8 st).toInt :=
  ⟨Equiv.Sim.VMainF1.next_key_pos _ _, Equiv.Whole.RunHypF3frExamples.nk_dvd8 _, fun z o h =>
    Equiv.Sim.VMainF1.lt_next_key _ 8 z (by
      show read_byte_raw_mem (Equiv.Ops.memV st.1) z ≠ none; rw [h]; simp)⟩

/-- **`nk8` from a key bound**: below `B` before, so `nk8 ≤ B + 8`. -/
theorem nk8_le {st : FusedS} {B : Nat} (hB : 1 ≤ B)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV st.1) B) :
    0 < (nk8 st).toInt ∧ (nk8 st).toInt ≤ B + 8 :=
  Equiv.Whole.F6RunHypInst.nk_bound hB hK 8

/-- **The key bound after `malloc(8)`**: below `B` before, below `B + 16` after. -/
theorem keysBelow_malloc8 {st : FusedS} {B : Nat} (hB : 1 ≤ B)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV st.1) B) (y : raw_id) :
    Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV (malloc8St st y).1) (B + 16) := by
  intro z o hz
  have hn := nk8_le hB hK
  by_cases hout : z.toInt < (nk8 st).toInt ∨ (nk8 st).toInt + 8 ≤ z.toInt
  · rw [malloc8_read_out st y z hout] at hz
    have := hK z o hz
    omega
  · omega

/-- `malloc8St`'s heap map: a new root at `nk8`. -/
theorem malloc8_heap (st : FusedS) (y : raw_id) (r : Z) :
    Vellvm.Utils.IntMaps.lookup r (Equiv.Ops.heapV (malloc8St st y).1) =
      if nk8 st = r then some ((Equiv.Bridge.allocPtrs (np8 st) (nk8 st) 8).reverse ++
        (Vellvm.Utils.IntMaps.lookup r (Equiv.Ops.heapV st.1)).getD [])
      else Vellvm.Utils.IntMaps.lookup r (Equiv.Ops.heapV st.1) := by
  show Vellvm.Utils.IntMaps.lookup r (Memory_stack_heap (state_memory_stack
    (Equiv.Bridge.VState.allocHeap { st.1 with state_provenance := np8 st } (np8 st) (nk8 st) bytes8))) = _
  rw [(Equiv.Bridge.allocHeap_eq _ _ _ _).2.2, bytes8_len]
  by_cases h : nk8 st = r
  · rw [if_pos ⟨h, by omega⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.1), if_neg h]

/-- `malloc8St`'s provenance counter is `np8`, above the old one. -/
theorem malloc8_prov (st : FusedS) (y : raw_id) :
    (malloc8St st y).1.state_provenance = np8 st ∧ st.1.state_provenance.toNat < (np8 st).toNat :=
  ⟨rfl, Equiv.Ops.next_provenance_toNat_gt _⟩

/-! ## `store i32 c, ptr %y, align 4` -/

/-- `baseGen` of an integer is never a pointer byte. -/
theorem baseGen_I_noPtr {sz : positive} (v : Vellvm.Numeric.Integers.bit_int sz) (j : N)
    (pp : Vellvm.Semantics.Interfaces.Pointer.ptr) (idx : N) :
    Equiv.Ops.baseGen (DVALUE_I sz v) j ≠ BYTE_Pointer pp idx := by
  simp [Equiv.Ops.baseGen, Vellvm.Semantics.MemoryBytes.memory_byte_of_dvalue_bv]

set_option maxRecDepth 10000 in
/-- **`store i32 c, ptr %y, align 4`** with `c` one of the block's literals: Vellvm writes 4
non-pointer bytes owned by `%y`'s allocation; the log, locals, heap map, provenance and every other
byte are kept. -/
theorem wr_store_res {F : FTab} {n : int_ast} {v : exp dtyp} {y : raw_id} {m : List (metadata dtyp)}
    {x : VPos} {s' : FusedS} {log' : N → Option LogE} (hv : v = c40 ∨ v = c2) {a : Z} {aid : N}
    (hy : Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (h4 : (4 : Int) ∣ a.toInt)
    (hown : ∀ i : Nat, i < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (a.toInt + i)) =
      some (mb, some aid))
    (hr : RunsTo F (denote_instr (storeI n v y m) x.top.va) x.st () s')
    (hla : logAfter F (storeI n v y m) x.st s' x.log log') :
    log' = x.log ∧ locals s' = locals x.st ∧ s'.2 = x.st.2 ∧
      (∀ j : Nat, j < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s'.1) (Z.ofInt (a.toInt + j)) =
        some (mb, some aid) ∧ ∀ (pp : Vellvm.Semantics.Interfaces.Pointer.ptr) (idx : N), mb ≠ BYTE_Pointer pp idx) ∧
      (∀ z : Z, z.toInt < a.toInt ∨ a.toInt + 4 ≤ z.toInt →
        read_byte_raw_mem (Equiv.Ops.memV s'.1) z = read_byte_raw_mem (Equiv.Ops.memV x.st.1) z) ∧
      Equiv.Ops.heapV s'.1 = Equiv.Ops.heapV x.st.1 ∧
      s'.1.state_provenance = x.st.1.state_provenance := by
  have hl : log' = x.log := hla
  obtain ⟨sz, iv, hvI⟩ : ∃ sz iv, atomVal (locals x.st) (some i32) v = some (DVALUE_Base (DVALUE_I sz iv)) := by
    rcases hv with rfl | rfl <;> exact ⟨_, _, rfl⟩
  have hs := Equiv.Whole.F6RunHypInst.store_res (dtb := DTYPE_I 32) hvI hy
    (Equiv.Whole.RunHypF3Reach.hal4 a aid h4)
    (fun i hi => hown i (by rw [Equiv.Whole.F6RunHypInst.ss_i32N4] at hi; exact hi)) hr
  have hlen := Equiv.Whole.F6RunHypInst.bb_i32_len (DVALUE_I sz iv)
  subst hs
  refine ⟨hl, rfl, rfl, fun j hj => ⟨_, Equiv.Whole.F6PtrMixRun.read_setRange_in x.st.1 aid a _ j (by omega),
    fun pp idx => ?_⟩, fun z hz => Equiv.Whole.F6PtrMixRun.read_setRange_out x.st.1 aid a _ z (by omega),
    rfl, rfl⟩
  simp only [baseBytes, List.getElem_map, List.getElem_range]
  exact baseGen_I_noPtr _ _ pp idx

/-! ## `load`, `add` -/

/-- **`%d = load i32, ptr %y, align 4`**: only `%d` changes. -/
theorem wr_load_res {F : FTab} {d y : raw_id} {m : List (metadata dtyp)} {x : VPos} {s' : FusedS}
    {log' : N → Option LogE} (hmd : Equiv.Corr.loadMdNone m = true) {w : dvalue}
    (hy : Maps.lookup y (locals x.st) = some w)
    (hr : RunsTo F (denote_instr (loadI d y m) x.top.va) x.st () s')
    (hla : logAfter F (loadI d y m) x.st s' x.log log') :
    ∃ v, s' = withLocals x.st (Maps.add d v (locals x.st)) ∧ log' = x.log := by
  obtain ⟨v, -, hs⟩ := Equiv.Whole.F6RunHypInst.load_res hmd hy hr
  exact ⟨v, hs, hla⟩

/-- **`%s = add i32 %a, %b`**: only `%s` changes. -/
theorem wr_add_res {F : FTab} {m : List (metadata dtyp)} {x : VPos} {s' : FusedS}
    {log' : N → Option LogE}
    (hr : RunsTo F (denote_instr (addI m) x.top.va) x.st () s')
    (hla : logAfter F (addI m) x.st s' x.log log') :
    ∃ v, s' = withLocals x.st (Maps.add AAWitnessRetNoObs.sId v (locals x.st)) ∧ log' = x.log := by
  obtain ⟨v, hs⟩ := Equiv.Whole.FnF4AggI64RunHypPtrRun.op_runsTo_inv (gl := []) (by decide +kernel) hr
  exact ⟨v, hs, hla⟩

/-! ## `free` -/

set_option maxRecDepth 10000 in
/-- **`call void @free(ptr %y)`** at a heap root `a` of block `blk`: the state is `freeHeap` and the
log is kept. -/
theorem wr_free_res {F : FTab} {n : int_ast} {y : raw_id} {m : List (metadata dtyp)} {x : VPos}
    {s' : FusedS} {log' : N → Option LogE} (hmd : metadata_range m = none) {a : Z} {pr}
    (hy : Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, pr))))
    (h0 : a.toInt ≠ 0) {blk : List Equiv.Bridge.VPtr}
    (hl : Vellvm.Utils.IntMaps.lookup a (Equiv.Ops.heapV x.st.1) = some blk)
    (hr : RunsTo F (denote_instr (freeI n y m) x.top.va) x.st () s')
    (hla : GlueF4.logAfterLib F (freeI n y m) x.st s' x.log log') :
    s' = (Equiv.Ops.VState.freeHeap x.st.1 a blk, x.st.2) ∧ log' = x.log := by
  have hs := (Equiv.Whole.RunHypF3Reach.RunsTo.det hr
    (Equiv.Whole.FreeF4Examples.free_stepL F y n m hmd x.top.va x.st a pr hy h0 blk hl)).2
  exact ⟨hs, hla⟩

set_option maxRecDepth 10000 in
/-- `witness_ret`'s entry block is one of its definition's blocks. -/
theorem wr_b0_mem : witness_retB0 ∈ blks (df_instrs witness_retDf) := by
  obtain ⟨b, bs, hbs⟩ : ∃ b bs, blks (df_instrs witness_retDf) = b :: bs := ⟨_, _, by with_unfolding_all rfl⟩
  have : witness_retB0 = b := by unfold witness_retB0; rw [hbs]; rfl
  rw [this, hbs]; exact List.mem_cons_self ..

set_option maxRecDepth 10000 in
/-- **`call void @free(ptr %y)`, with no heap-root premise**: the call has no result, so the locals,
the frame stack and the log are kept (`WalkLibLocalsF6.libIntr_run_inv6`). -/
theorem wr_free_keep {F : FTab} {n : int_ast} {y : raw_id} {m : List (metadata dtyp)} {x : VPos}
    {s' : FusedS} {log' : N → Option LogE} (hi : freeI n y m ∈ witness_retB0.blk_code)
    (hr : RunsTo F (denote_instr (freeI n y m) x.top.va) x.st () s')
    (hla : GlueF4.logAfterLib F (freeI n y m) x.st s' x.log log') :
    locals s' = locals x.st ∧ s'.2 = x.st.2 ∧ log' = x.log := by
  have hli : GlueF4.libIntr? (freeI n y m) = some (string% "free") := by
    simp [GlueF4.libIntr?]; decide +kernel
  obtain ⟨id, dt, args, anns, md, dvs, σ', v, he, -, -, -, hs⟩ :=
    Equiv.Whole.WalkLibLocalsF6.libIntr_run_inv6 inF6_witness_ret F _ x.top.va x.st s' _ hli
      ⟨witness_retDf, witness_retB0, by rw [lower_witness_ret, witness_ret_facts.1]; exact List.mem_singleton_self _,
        wr_b0_mem, hi⟩ hr
  simp only [freeI, Prod.mk.injEq] at he
  obtain ⟨⟨rfl, -⟩, -⟩ := he
  subst hs
  exact ⟨rfl, rfl, hla⟩

end Equiv.Whole.AAWitnessRetTplSteps
