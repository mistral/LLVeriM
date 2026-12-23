import Equiv.Whole.F6CoverageCexRun

/-!
# F6 NoPtrMix mutation: the run facts

`foreign_int.ll` stores `%x`'s address in `%s` and `%y`'s in
`%d`, copies 4 bytes from `%s` to `%d` with `llvm.memcpy`, and loads `ptr` from `%d`. This file proves,
on Vellvm's own run (`Reach6`, built from `runV`), that the load is a `BadPtrMix`:

* `not_noPtrMix_foreign_int` (`foreign_int_reach_bad`): from `@main`'s entry
  (`F6CoverageCexRun.reach6_main0_entry_ab`), the four `alloca`s (`alloca_reach`), the two pointer
  `store`s (`storeP_reach`) and the `memcpy` (`memcpy_reach`: Vellvm's `LibCallStep.intr`, which
  `read_bytes` the 4 source bytes and `write_bytes` them at the destination) reach
  `%q = load ptr, ptr %d`. The 8 bytes at `%d` are then `%x`'s `BYTE_Pointer` bytes 0–3 followed by
  `%y`'s bytes 4–7 (`HasPtrByte`). They are not one pointer's bytes (`¬ OnePtrBytes`) because `%x`
  and `%y` are at different addresses: the allocations' keys strictly increase (`nk_allocSt`).

So NoPtrMix has a Lean mutation where the sides disagree. LLVM2Lean refuses the load (mixed
fragments); Vellvm returns a `nil_prov` address. `nullmix.ll` (two nulls of different provenance)
needs the `inttoptr` and `store ptr null` steps, which this file does not prove. Standard axioms only.
-/

namespace Equiv.Whole.F6PtrMixRun
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

section run
open Equiv.Sim.Call
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8 alloca_step store_step alloca_al)
open Equiv.Whole.F6Mutations (c4 vstep6_instr Reach6.steps runsTo_intrCall hal8 sId)
open Equiv.Whole.F6CoverageCexRun (i64 atom_c4 dv4 reach6_main0_entry_ab)
open Equiv.Whole.F6Mutations (store_base_eq baseBytes)

set_option maxRecDepth 100000 in
theorem modF4_fi : Equiv.Ops.MemInvInitF4.ModF4 (lower foreign_intP) foreign_intM where
  globals := by rw [lower_foreign_int]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_foreign_int]; decide +kernel
  nodup := by rw [lower_foreign_int]; decide +kernel
  noKernel := by decide +kernel

def fiDf : definition dtyp (cfg dtyp) := foreign_intV.m_definitions[0]!
def fiB0 : block dtyp := (blks (df_instrs fiDf))[0]!
abbrev yId : raw_id := Name (string% "y")
abbrev dId : raw_id := Name (string% "d")
abbrev qId : raw_id := Name (string% "q")
abbrev memcpyS : string := string% "llvm.memcpy.p0.p0.i64"
abbrev i1 : dtyp := DTYPE_Base (DTYPE_I 1)
abbrev locE (x : raw_id) : exp dtyp := EXP_Ident (ID_Local x)
/-- The arguments of `call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 4, i1 false)`. -/
abbrev cpArgs : List ((dtyp × exp dtyp) × List param_attr) :=
  [((ptrT, locE dId), []), ((ptrT, locE sId), []), ((i64, c4), []), ((i1, EXP_Bool false), [])]

set_option maxRecDepth 10000 in
theorem fi_facts : foreign_intV.m_definitions = [fiDf] ∧ foreign_intV.m_globals = [] ∧
    RM.find (init (df_instrs fiDf)) (ocfg_map (blks (df_instrs fiDf))) = some fiB0 ∧
    df_args fiDf = [] ∧
    ∃ m1 m2 m3 m4 m5 m6 m7 m8 c, fiB0.blk_code =
      ((IId xId, INSTR_Alloca i32 [al4]), m1) ::
      ((IId yId, INSTR_Alloca i32 [al4]), m2) ::
      ((IId sId, INSTR_Alloca ptrT [al8]), m3) ::
      ((IId dId, INSTR_Alloca ptrT [al8]), m4) ::
      ((IVoid 0, INSTR_Store (ptrT, locE xId) (ptrT, locE sId) [al8]), m5) ::
      ((IVoid 1, INSTR_Store (ptrT, locE yId) (ptrT, locE dId) [al8]), m6) ::
      ((IVoid 2, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name memcpyS))) cpArgs [] []), m7) ::
      ((IId qId, INSTR_Load ptrT (ptrT, locE dId) [al8]), m8) :: c ∧
      metadata_range m7 = none := by
  refine ⟨by unfold fiDf foreign_intV; rfl, rfl, rfl, by unfold fiDf foreign_intV; rfl,
    _, _, _, _, _, _, _, _, _, rfl, ?_⟩
  with_unfolding_all rfl

theorem memcpy_lookup : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic memcpyS = some .Intr_memcpy := by
  rfl

/-- `llvm.memcpy(d, s, 4, false)` as an intrinsic event, between two disjoint ranges each owned by its
allocation: the 4 source bytes written at the destination (`runMemE_memcpy`, `runMemE_read_bytes`,
`runMemE_write_bytes`). -/
theorem intr_memcpy4_run (dt : dtyp) (va) (σ : Equiv.Bridge.VState) (da sa : Z) (daid said : N)
    (l4 : Vellvm.Numeric.Integers.bit_int 64) (hl4 : (Vellvm.Numeric.Integers.unsigned 64 l4).toInt.toNat = 4)
    (f : Vellvm.Numeric.Integers.bit_int 1)
    (hsrc : ∀ i : Nat, i < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (sa.toInt + i)) = some (mb, some said))
    (hdst : ∀ i : Nat, i < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (da.toInt + i)) = some (mb, some daid))
    (hdis : da.toInt + 4 ≤ sa.toInt ∨ sa.toInt + 4 ≤ da.toInt) :
    ∃ vbs : List Vellvm.Semantics.MemoryBytes.memory_byte, ∃ hl : vbs.length = 4,
      (∀ (i : Nat) (h : i < 4), read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (sa.toInt + i)) = some (vbs[i]'(hl ▸ h), some said)) ∧
      Equiv.Ops.runMemE (handle_intrinsicM (Intrinsic dt memcpyS
        [(ptrT, DVALUE_Base (DVALUE_Pointer (da, some [daid]))), (ptrT, DVALUE_Base (DVALUE_Pointer (sa, some [said]))),
         (i64, DVALUE_Base (DVALUE_I 64 l4)), (i1, DVALUE_Base (DVALUE_I 1 f))] va)) σ =
      .raise_ret (Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) daid da.toInt vbs),
        .inr Vellvm.Semantics.Implementations.Memory.NONE) := by
  have h4 : (N.ofNat 4).toNat = 4 := rfl
  obtain ⟨vbs, hl, hv, hr⟩ := Equiv.Ops.runMemE_read_bytes σ sa said (N.ofNat 4) (by rw [h4]; exact hsrc)
  refine ⟨vbs, hl, hv, ?_⟩
  simp only [handle_intrinsicM, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift, memcpy_lookup]
  have : Vellvm.Utils.ListUtil.map_monad Vellvm.Semantics.DynamicValues.dvalue_to_dvalue_base
      (List.map Prod.snd [(ptrT, DVALUE_Base (DVALUE_Pointer (da, some [daid]))), (ptrT, DVALUE_Base (DVALUE_Pointer (sa, some [said]))),
         (i64, DVALUE_Base (DVALUE_I 64 l4)), (i1, DVALUE_Base (DVALUE_I 1 f))]) =
      .raise_ret [DVALUE_Pointer (da, some [daid]), DVALUE_Pointer (sa, some [said]), DVALUE_I 64 l4, DVALUE_I 1 f] := rfl
  rw [this]
  show (Equiv.Ops.runMemE (handle_memcpy _) σ >>= _) = _
  rw [(Equiv.Ops.runMemE_memcpy σ da sa _ _ 64 l4 1 f 4 hl4.symm).1 (.inr (by omega)),
    Equiv.Ops.runMemE_bind, hr]
  show (Equiv.Ops.runMemE (write_bytes (da, some [daid]) vbs) σ >>= _) = _
  rw [Equiv.Ops.runMemE_write_bytes σ da daid vbs (by rw [hl, h4]; exact hdst)]
  rfl

open Vellvm.Semantics.Interfaces.Provenance (next_provenance) in
open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment) in
/-- The state after `%id = alloca t, align al` from `st`: a fresh block of `t`'s poison bytes at
`next_key_with_alignment … al`, with the next allocation id, bound to `%id`. -/
abbrev allocSt (st : FusedS) (id : raw_id) (t : dtyp) (al : N) : FusedS :=
  withLocals (Equiv.Bridge.VState.allocStack
      { state_memory_stack := st.1.state_memory_stack, state_provenance := next_provenance st.1.state_provenance }
      (next_provenance st.1.state_provenance) (next_key_with_alignment st.1.state_memory_stack.Memory_stack_memory al)
      (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes t))), st.2)
    (Maps.add id (DVALUE_Base (DVALUE_Pointer (next_key_with_alignment st.1.state_memory_stack.Memory_stack_memory al,
      some [next_provenance st.1.state_provenance]))) (locals st))

/-- **An `alloca` at the head of a `Reach6` position runs** to `allocSt`. -/
theorem alloca_reach {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (hR : Reach6 p F x)
    (id : raw_id) (t : dtyp) (anns : List (annotation dtyp)) (al : N) (m : List (metadata dtyp)) (c : code dtyp)
    (hxc : x.top.code = ((IId id, INSTR_Alloca t anns), m) :: c)
    (hv : dtyp_eqb t (DTYPE_Base DTYPE_Void) = false)
    (hne : Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none)
    (hea : Vellvm.Semantics.Attributes.explicit_alignment anns = some al) :
    ∃ log', Reach6 p F ⟨{ x.top with code := c }, x.callers, allocSt x.st id t al, log'⟩ := by
  have hAl := alloca_al t al x.st.1 hv
  rw [← hea] at hAl
  have hr : RunsTo F (denote_instr ((IId id, INSTR_Alloca t anns), m) x.top.va) x.st () (allocSt x.st id t al) :=
    alloca_step F id t anns m x.top.va hne x.st _ _ hAl
  have hlp : Maps.lookup id (locals (allocSt x.st id t al)) = some _ := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hcnt : AllocaCount F anns x.st 1 := by unfold AllocaCount; rw [hne]
  exact ⟨_, Reach6.steps hR (.step (vstep6_instr (q := lower p) x.top _ c x.callers x.st _ x.log _
    hxc rfl hr ⟨1, _, _, _, hcnt, hlp, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl) (.refl _))⟩

/-- The state after `store ptr v, ptr a` (`a` of allocation `aid`) from `st`. -/
abbrev storePSt (st : FusedS) (a : Z) (aid : N) (v : Vellvm.Semantics.Interfaces.Pointer.ptr) : FusedS :=
  (Equiv.Ops.VState.setMem st.1 (Equiv.Ops.setRange (Equiv.Ops.memV st.1) aid a.toInt
    (baseBytes DTYPE_Pointer (DVALUE_Pointer v))), st.2)

/-- **A `store ptr %v, ptr %a, align 8` at the head of a `Reach6` position runs** to `storePSt`. -/
theorem storeP_reach {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (hR : Reach6 p F x)
    (n : int_ast) (ve pe : raw_id) (m : List (metadata dtyp)) (c : code dtyp)
    (hxc : x.top.code = ((IVoid n, INSTR_Store (ptrT, locE ve) (ptrT, locE pe) [al8]), m) :: c)
    (v : Vellvm.Semantics.Interfaces.Pointer.ptr) (a : Z) (aid : N)
    (hve : Maps.lookup ve (locals x.st) = some (DVALUE_Base (DVALUE_Pointer v)))
    (hpe : Maps.lookup pe (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (h8 : (8:Int) ∣ a.toInt)
    (hown : ∀ i : Nat, i < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) :
    Reach6 p F ⟨{ x.top with code := c }, x.callers, storePSt x.st a aid v, x.log⟩ := by
  have hst := store_base_eq DTYPE_Pointer (DVALUE_Pointer v) x.st.1 a aid
    (by rw [Equiv.Whole.F6Mutations.ss_ptr]; exact hown)
  have hr : RunsTo F (denote_instr ((IVoid n, INSTR_Store (ptrT, locE ve) (ptrT, locE pe) [al8]), m) x.top.va)
      x.st () (storePSt x.st a aid v) :=
    store_step F n ptrT ptrT (locE ve) (locE pe) [al8] m x.top.va x.st _ (a, some [aid]) _
      hve hpe (hal8 a aid h8) hst
  exact Reach6.steps hR (.step (vstep6_instr (q := lower p) x.top _ c x.callers x.st _ x.log x.log
    hxc rfl hr rfl ⟨rfl, rfl⟩ rfl) (.refl _))

/-- The state after `llvm.memcpy(d, s, 4)` copied the bytes `vbs` to `da` (allocation `daid`). -/
abbrev cpSt (st : FusedS) (da : Z) (daid : N) (vbs : List Vellvm.Semantics.MemoryBytes.memory_byte) : FusedS :=
  (Equiv.Ops.VState.setMem st.1 (Equiv.Ops.setRange (Equiv.Ops.memV st.1) daid da.toInt vbs), st.2)

/-- **`call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 4, i1 false)` at the head of a
`Reach6` position runs** (a `LibCallStep.intr`) when `%d` and `%s` hold pointers to two disjoint
4-byte ranges, each owned by its allocation: the 4 source bytes `vbs` are written at the
destination. -/
theorem memcpy_reach {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (hR : Reach6 p F x)
    (n : int_ast) (m : List (metadata dtyp)) (c : code dtyp) (hm : metadata_range m = none)
    (hxc : x.top.code = ((IVoid n, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name memcpyS))) cpArgs [] []), m) :: c)
    (da sa : Z) (daid said : N)
    (hd : Maps.lookup dId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (da, some [daid]))))
    (hs : Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (sa, some [said]))))
    (hsrc : ∀ i : Nat, i < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (sa.toInt + i)) = some (mb, some said))
    (hdst : ∀ i : Nat, i < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (da.toInt + i)) = some (mb, some daid))
    (hdis : da.toInt + 4 ≤ sa.toInt ∨ sa.toInt + 4 ≤ da.toInt) :
    ∃ vbs : List Vellvm.Semantics.MemoryBytes.memory_byte, ∃ hl : vbs.length = 4,
      (∀ (i : Nat) (h : i < 4), read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (sa.toInt + i)) =
        some (vbs[i]'(hl ▸ h), some said)) ∧
      Reach6 p F ⟨{ x.top with code := c }, x.callers, cpSt x.st da daid vbs, x.log⟩ := by
  obtain ⟨vbs, hl, hv, hrun⟩ := intr_memcpy4_run (DTYPE_Base DTYPE_Void) x.top.va x.st.1 da sa daid said
    (Vellvm.Numeric.Integers.repr 64 4) (by decide +kernel) Vellvm.Semantics.VellvmIntegers.zero hsrc hdst hdis
  refine ⟨vbs, hl, hv, ?_⟩
  have hr : RunsTo F (denote_instr ((IVoid n, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name memcpyS))) cpArgs [] []), m)
      x.top.va) x.st () (cpSt x.st da daid vbs) :=
    runsTo_intrCall F (IVoid n) (DTYPE_Base DTYPE_Void) memcpyS cpArgs m x.top.va .Intr_memcpy memcpy_lookup (.inl rfl) rfl hm x.st
      [DVALUE_Base (DVALUE_Pointer (da, some [daid])), DVALUE_Base (DVALUE_Pointer (sa, some [said])), dv4,
        DVALUE_Base (DVALUE_I 1 Vellvm.Semantics.VellvmIntegers.zero)]
      (by simp only [List.mapM_cons, List.mapM_nil, atom_c4]; simp only [atomVal, hd, hs]; rfl) _ _ hrun
  exact Reach6.steps hR (.step ⟨.inr ⟨GlueF4.LibCallStep.intr x.top _ c x.callers x.st _ x.log x.log memcpyS hxc rfl hr rfl,
      GlueF4.LibHeadOK.of_intr hxc rfl⟩, rfl⟩ (.refl _))

open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment) in
abbrev nkS (st : FusedS) (al : N) : Z := next_key_with_alignment st.1.state_memory_stack.Memory_stack_memory al
abbrev npS (st : FusedS) : N := Vellvm.Semantics.Interfaces.Provenance.next_provenance st.1.state_provenance
abbrev szT (t : dtyp) : Nat := (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat

theorem read_allocSt_in (st : FusedS) (id : raw_id) (t : dtyp) (al : N) (i : Nat) (hi : i < szT t) :
    ∃ mb, read_byte_raw_mem (Equiv.Ops.memV (allocSt st id t al).1) (Z.ofInt ((nkS st al).toInt + i)) =
      some (mb, some (npS st)) := by
  show ∃ mb, read_byte_raw_mem (Equiv.Ops.memV (Equiv.Bridge.VState.allocStack _ _ _ _)) _ = _
  rw [Equiv.Ops.MainEntryF4.read_alloc]
  split
  · exact ⟨_, rfl⟩
  · rename_i hn
    exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; dsimp only [nkS, szT] at hi ⊢; omega) hn

theorem read_allocSt_out (st : FusedS) (id : raw_id) (t : dtyp) (al : N) (z : Z) (hz : z.toInt < (nkS st al).toInt) :
    read_byte_raw_mem (Equiv.Ops.memV (allocSt st id t al).1) z = read_byte_raw_mem (Equiv.Ops.memV st.1) z := by
  show read_byte_raw_mem (Equiv.Ops.memV (Equiv.Bridge.VState.allocStack _ _ _ _)) _ = _
  rw [Equiv.Ops.MainEntryF4.read_alloc, dif_neg (by dsimp only [nkS] at hz ⊢; omega)]

/-- The next block after an `alloca` of a type of nonzero size starts past it. -/
theorem nk_allocSt (st : FusedS) (id : raw_id) (t : dtyp) (al al' : N) (h0 : 0 < szT t) :
    (nkS st al).toInt + szT t ≤ (nkS (allocSt st id t al) al').toInt := by
  obtain ⟨mb, h⟩ := read_allocSt_in st id t al (szT t - 1) (by omega)
  have := Equiv.Sim.VMainF1.lt_next_key (Equiv.Ops.memV (allocSt st id t al).1) al' _
    (by simp only [read_byte_raw_mem] at h; rw [h]; simp)
  rw [Z.toInt_ofInt] at this
  have e : ((szT t - 1 : Nat) : Int) = szT t - 1 := by omega
  show _ ≤ (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment (Equiv.Ops.memV (allocSt st id t al).1) al').toInt
  omega

theorem read_setRange_in (σ : state) (aid : N) (a : Z) (bs : List Vellvm.Semantics.MemoryBytes.memory_byte)
    (i : Nat) (hi : i < bs.length) :
    read_byte_raw_mem (Equiv.Ops.memV (Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aid a.toInt bs)))
      (Z.ofInt (a.toInt + i)) = some (bs[i], some aid) := by
  show read_byte_raw_mem (Equiv.Ops.setRange _ _ _ _) _ = _
  rw [Equiv.Ops.find_setRange, dif_pos (by rw [Z.toInt_ofInt]; omega)]
  congr 3; rw [Z.toInt_ofInt]; omega

theorem read_setRange_out (σ : state) (aid : N) (a : Z) (bs : List Vellvm.Semantics.MemoryBytes.memory_byte)
    (z : Z) (hz : z.toInt < a.toInt ∨ a.toInt + bs.length ≤ z.toInt) :
    read_byte_raw_mem (Equiv.Ops.memV (Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aid a.toInt bs))) z =
      read_byte_raw_mem (Equiv.Ops.memV σ) z := by
  show read_byte_raw_mem (Equiv.Ops.setRange _ _ _ _) _ = _
  rw [Equiv.Ops.find_setRange, dif_neg (by omega)]

theorem baseBytes_ptr (v : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    baseBytes DTYPE_Pointer (DVALUE_Pointer v) = (List.range 8).map fun j => BYTE_Pointer v (N.ofNat j) := by
  simp only [baseBytes, Equiv.Whole.F6Mutations.ss_ptr, Equiv.Ops.baseGen]

theorem mapM_some {α β : Type} (g : α → Option β) (f : α → β) :
    ∀ l : List α, (∀ a ∈ l, g a = some (f a)) → l.mapM g = some (l.map f)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), mapM_some g f l (fun b hb => h b (by simp [hb]))]; rfl

theorem baseBytes_ptr_len (v : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    (baseBytes DTYPE_Pointer (DVALUE_Pointer v)).length = 8 := by
  rw [baseBytes_ptr]; simp

theorem baseBytes_ptr_get (v : Vellvm.Semantics.Interfaces.Pointer.ptr) (i : Nat) (h : i < (baseBytes DTYPE_Pointer (DVALUE_Pointer v)).length) :
    (baseBytes DTYPE_Pointer (DVALUE_Pointer v))[i] = BYTE_Pointer v (N.ofNat i) := by
  simp only [baseBytes_ptr, List.getElem_map, List.getElem_range]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **`foreign_int.ll` reaches a `BadPtrMix`**: on Vellvm's run, after the four `alloca`s, the stores
of `%x`'s and `%y`'s addresses into `%s` and `%d`, and `llvm.memcpy(%d, %s, 4)`, the `load ptr, ptr %d`
is reached; the 8 bytes at `%d` are `%x`'s pointer bytes 0–3 then `%y`'s pointer bytes 4–7, which
carry pointer bits but are not one pointer's (`%x` and `%y` are at different addresses). -/
theorem foreign_int_reach_bad : ∃ F x, Reach6 foreign_intP F x ∧ BadPtrMix F x := by
  obtain ⟨hdf, hgl, hfind, hargs, m1, m2, m3, m4, m5, m6, m7, m8, c, hcode, hm7⟩ := fi_facts
  obtain ⟨F, x, hR, hx, -⟩ := reach6_main0_entry_ab foreign_intP foreign_intM fiDf fiB0
    modF4_fi (by rw [lower_foreign_int]; decide +kernel) (by rw [lower_foreign_int]; decide +kernel)
    (by rw [lower_foreign_int, hgl]; decide) (by rw [lower_foreign_int, hgl]; decide)
    (by rw [lower_foreign_int, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold fiDf foreign_intV; rfl) hargs hfind
  rw [hcode] at hx
  have s4 : szT i32 = 4 := by decide +kernel
  have s8 : szT ptrT = 8 := by decide +kernel
  -- the four `alloca`s
  obtain ⟨l1, hR1⟩ := alloca_reach hR xId i32 [al4] 4 m1 _ hx rfl rfl rfl
  obtain ⟨l2, hR2⟩ := alloca_reach hR1 yId i32 [al4] 4 m2 _ rfl rfl rfl rfl
  obtain ⟨l3, hR3⟩ := alloca_reach hR2 sId ptrT [al8] 8 m3 _ rfl rfl rfl rfl
  obtain ⟨l4, hR4⟩ := alloca_reach hR3 dId ptrT [al8] 8 m4 _ rfl rfl rfl rfl
  have o1 := nk_allocSt x.st xId i32 4 4 (by omega)
  have o2 := nk_allocSt (allocSt x.st xId i32 4) yId i32 4 8 (by omega)
  have o3 := nk_allocSt (allocSt (allocSt x.st xId i32 4) yId i32 4) sId ptrT 8 8 (by omega)
  rw [s4] at o1 o2; rw [s8] at o3
  generalize hst1 : allocSt x.st xId i32 4 = st1 at hR1 hR2 hR3 hR4 o1 o2 o3
  generalize hst2 : allocSt st1 yId i32 4 = st2 at hR2 hR3 hR4 o2 o3
  generalize hst3 : allocSt st2 sId ptrT 8 = st3 at hR3 hR4 o3
  generalize hst4 : allocSt st3 dId ptrT 8 = st4 at hR4
  -- addresses, ids and locals
  let xp : Vellvm.Semantics.Interfaces.Pointer.ptr := (nkS x.st 4, some [npS x.st])
  let yp : Vellvm.Semantics.Interfaces.Pointer.ptr := (nkS st1 4, some [npS st1])
  have hlx : Maps.lookup xId (locals st4) = some (DVALUE_Base (DVALUE_Pointer xp)) := by
    rw [← hst4, ← hst3, ← hst2, ← hst1]
    simp only [allocSt, locals_withLocals]
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide), Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide),
      Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide), Equiv.Sim.RMLaw.lookup_add_eq]
  have hly : Maps.lookup yId (locals st4) = some (DVALUE_Base (DVALUE_Pointer yp)) := by
    rw [← hst4, ← hst3, ← hst2]
    simp only [allocSt, locals_withLocals]
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide), Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide),
      Equiv.Sim.RMLaw.lookup_add_eq]
  have hls : Maps.lookup sId (locals st4) = some (DVALUE_Base (DVALUE_Pointer (nkS st2 8, some [npS st2]))) := by
    rw [← hst4, ← hst3]
    simp only [allocSt, locals_withLocals]
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide), Equiv.Sim.RMLaw.lookup_add_eq]
  have hld : Maps.lookup dId (locals st4) = some (DVALUE_Base (DVALUE_Pointer (nkS st3 8, some [npS st3]))) := by
    rw [← hst4]
    simp only [allocSt, locals_withLocals]
    rw [Equiv.Sim.RMLaw.lookup_add_eq]
  -- `%s`'s and `%d`'s bytes at `st4`
  have hsIn : ∀ i : Nat, i < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV st4.1)
      (Z.ofInt ((nkS st2 8).toInt + i)) = some (mb, some (npS st2)) := by
    intro i hi
    rw [← hst4, read_allocSt_out st3 dId ptrT 8 _ (by rw [Z.toInt_ofInt]; omega), ← hst3]
    exact read_allocSt_in st2 sId ptrT 8 i (by rw [s8]; exact hi)
  have hdIn : ∀ i : Nat, i < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV st4.1)
      (Z.ofInt ((nkS st3 8).toInt + i)) = some (mb, some (npS st3)) := by
    intro i hi; rw [← hst4]; exact read_allocSt_in st3 dId ptrT 8 i (by rw [s8]; exact hi)
  have h8s : (8:Int) ∣ (nkS st2 8).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  have h8d : (8:Int) ∣ (nkS st3 8).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  -- `store ptr %x, ptr %s`; `store ptr %y, ptr %d`
  have hR5 := storeP_reach hR4 0 xId sId m5 _ rfl xp _ _ hlx hls h8s hsIn
  generalize hst5 : storePSt st4 (nkS st2 8) (npS st2) xp = st5 at hR5
  have hl5 : locals st5 = locals st4 := by rw [← hst5]; rfl
  have hR6 := storeP_reach hR5 1 yId dId m6 _ rfl yp _ _ (hl5 ▸ hly) (hl5 ▸ hld) h8d (by
    intro i hi
    rw [← hst5, read_setRange_out _ _ _ _ _ (by rw [baseBytes_ptr_len, Z.toInt_ofInt]; omega)]
    exact hdIn i hi)
  generalize hst6 : storePSt st5 (nkS st3 8) (npS st3) yp = st6 at hR6
  have hl6 : locals st6 = locals st4 := by rw [← hst6, ← hl5]; rfl
  -- the bytes of `%s` at `st6`: `%x`'s pointer
  have hs6 : ∀ i : Nat, (hi : i < 8) → read_byte_raw_mem (Equiv.Ops.memV st6.1) (Z.ofInt ((nkS st2 8).toInt + i)) =
      some (BYTE_Pointer xp (N.ofNat i), some (npS st2)) := by
    intro i hi
    rw [← hst6, read_setRange_out _ _ _ _ _ (by rw [baseBytes_ptr_len, Z.toInt_ofInt]; omega), ← hst5,
      read_setRange_in _ _ _ _ i (by rw [baseBytes_ptr_len]; exact hi), baseBytes_ptr_get]
  have hd6 : ∀ i : Nat, (hi : i < 8) → read_byte_raw_mem (Equiv.Ops.memV st6.1) (Z.ofInt ((nkS st3 8).toInt + i)) =
      some (BYTE_Pointer yp (N.ofNat i), some (npS st3)) := by
    intro i hi
    rw [← hst6, read_setRange_in _ _ _ _ i (by rw [baseBytes_ptr_len]; exact hi), baseBytes_ptr_get]
  -- `llvm.memcpy(%d, %s, 4)`
  obtain ⟨vbs, hl, hv, hR7⟩ := memcpy_reach hR6 2 m7 _ hm7 rfl (nkS st3 8) (nkS st2 8) (npS st3) (npS st2)
    (hl6 ▸ hld) (hl6 ▸ hls) (fun i hi => ⟨_, hs6 i (by omega)⟩) (fun i hi => ⟨_, hd6 i (by omega)⟩) (by omega)
  have hvb : ∀ (i : Nat) (h : i < 4), vbs[i]'(hl ▸ h) = BYTE_Pointer xp (N.ofNat i) := by
    intro i h
    have := (hv i h).symm.trans (hs6 i (by omega))
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact this.1
  -- the `load ptr, ptr %d`
  let f : Nat → Vellvm.Semantics.MemoryBytes.memory_byte := fun j =>
    if j < 4 then BYTE_Pointer xp (N.ofNat j) else BYTE_Pointer yp (N.ofNat j)
  refine ⟨F, _, hR7, Or.inl ⟨(List.range 8).map f, ⟨qId, ptrT, ptrT, locE dId, [al8], m8, c,
    (nkS st3 8, some [npS st3]), 0, rfl, ?_, by decide, ?_⟩, ?_, ?_⟩⟩
  · intro T O r _ k
    exact VRun_atom r _ _ k _ _ (by simp only [atomVal]; exact hl6 ▸ hld)
  · have key : ∀ j ∈ List.range 8, (read_byte_raw_mem (vmem (cpSt st6 (nkS st3 8) (npS st3) vbs).1)
        (Z.ofInt ((nkS st3 8).toInt + (0:N).toNat + j))).map Prod.fst = some (f j) := by
      intro j hj
      have hj8 := List.mem_range.1 hj
      have e0 : ((nkS st3 8).toInt + (0:N).toNat + (j:Int)) = (nkS st3 8).toInt + j := by simp
      rw [e0]
      show (read_byte_raw_mem (Equiv.Ops.memV (cpSt st6 _ _ vbs).1) _).map Prod.fst = _
      by_cases h4 : j < 4
      · rw [read_setRange_in _ _ _ _ j (by rw [hl]; exact h4)]
        simp only [Option.map_some, f, if_pos h4]
        exact congrArg some (hvb j h4)
      · rw [read_setRange_out _ _ _ _ _ (by rw [hl, Z.toInt_ofInt]; omega), hd6 j hj8]
        simp only [Option.map_some, f, if_neg h4]
    exact mapM_some _ f _ key
  · exact ⟨BYTE_Pointer xp (N.ofNat 0), List.mem_map.2 ⟨0, List.mem_range.2 (by decide), rfl⟩, .inl ⟨xp, _, rfl⟩⟩
  · rintro ⟨pp, h⟩
    have h' := List.map_inj_left.1 h
    have a0 := h' 0 (List.mem_range.2 (by decide))
    have a4 := h' 4 (List.mem_range.2 (by decide))
    simp only [f] at a0 a4
    rw [if_pos (by decide)] at a0
    rw [if_neg (by decide)] at a4
    injection a0 with a0; injection a4 with a4
    have := congrArg (fun q : Vellvm.Semantics.Interfaces.Pointer.ptr => q.1.toInt) (a0.trans a4.symm)
    simp only [xp, yp] at this
    omega

/-- **`foreign_int.ll` fails `NoPtrMix`** (`foreign_int_reach_bad`). -/
theorem not_noPtrMix_foreign_int : ¬ NoPtrMix foreign_intP := fun h =>
  let ⟨F, x, hR, hB⟩ := foreign_int_reach_bad
  h F x hR hB

end run
end Equiv.Whole.F6PtrMixRun
