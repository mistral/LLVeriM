import Equiv.Whole.GlueF6FullAggFragCorpus
import Equiv.Whole.F6PtrMixRun

/-!
# `agg_fragbits.ll` fails `NoPtrMix` (D-0059 witness, Vellvm side)

`agg_fragbits.ll` stores `%x`'s
address in `%d`, overwrites bytes 4–7 of `%d` with `store i32 0` through
`%h = getelementptr i8, ptr %d, i64 4`, and loads `{ptr}` from `%d`. This file proves, on Vellvm's
own run (`Reach6`, built from `runV`), that the load is a `BadFragPtrLoad` (arm 1 of `BadPtrMix`):

* `aggFrag_reach_bad`: from `@main`'s entry (`F6CoverageCexRun.reach6_main0_entry_ab`), the two
  `alloca`s (`F6PtrMixRun.alloca_reach`), `store ptr %x, ptr %d` (`F6PtrMixRun.storeP_reach`), the
  `gep` (`gep4_step`) and `store i32 0, ptr %h` (`storeI32_reach`) reach
  `%v = load {ptr}, ptr %d`. The 8 bytes under its `ptr` leaf (offset 0) are `%x`'s
  `BYTE_Pointer` bytes 0–3 then the `i32`'s 4 `BYTE_I` bytes: they carry pointer bits
  (`HasPtrByte`) but are not one pointer's (`¬ OnePtrBytes`: byte 4 is a `BYTE_I`).
* `not_noPtrMix_agg_fragbits : ¬ NoPtrMix agg_fragbitsP`.

LLVM2Lean side: `GlueF6FullAggFragL`; assembly: `GlueF6FullAggFrag`.
Standard axioms only, no premise.
-/

namespace Equiv.Whole.GlueF6FullAggFragReach
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.GlueF6FullAggFrag
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

section run
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8 store_step hal4)
open Equiv.Whole.F6Mutations (c4 vstep6_instr Reach6.steps store_base_eq baseBytes)
open Equiv.Whole.F6CoverageCexRun (i64 atom_c4 dv4 reach6_main0_entry_ab vId)
open Equiv.Whole.F6PtrMixRun (dId locE allocSt alloca_reach storeP_reach storePSt nkS npS szT
  read_allocSt_in read_allocSt_out nk_allocSt read_setRange_in read_setRange_out baseBytes_ptr_len
  baseBytes_ptr_get mapM_some)

set_option maxRecDepth 100000 in
theorem modF4_af : Equiv.Ops.MemInvInitF4.ModF4 (lower agg_fragbitsP) agg_fragbitsM where
  globals := by rw [lower_agg_fragbits]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_agg_fragbits]; decide +kernel
  nodup := by rw [lower_agg_fragbits]; decide +kernel
  noKernel := by decide +kernel

def afDf : definition dtyp (cfg dtyp) := agg_fragbitsV.m_definitions[0]!
def afB0 : block dtyp := (blks (df_instrs afDf))[0]!
abbrev hId : raw_id := Name (string% "h")
abbrev i8 : dtyp := DTYPE_Base (DTYPE_I 8)
abbrev sPtr : dtyp := DTYPE_Struct false [ptrT]
abbrev c0 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))
/-- `%h = getelementptr i8, ptr %d, i64 4`. -/
abbrev gepOp : exp dtyp := OP_GetElementPtr gep_no_flags i8 (ptrT, locE dId) [(i64, c4)]

set_option maxRecDepth 10000 in
theorem af_facts : agg_fragbitsV.m_definitions = [afDf] ∧ agg_fragbitsV.m_globals = [] ∧
    RM.find (init (df_instrs afDf)) (ocfg_map (blks (df_instrs afDf))) = some afB0 ∧
    df_args afDf = [] ∧
    ∃ m1 m2 m3 m4 m5 m6 c, afB0.blk_code =
      ((IId xId, INSTR_Alloca i32 [al4]), m1) ::
      ((IId dId, INSTR_Alloca ptrT [al8]), m2) ::
      ((IVoid 0, INSTR_Store (ptrT, locE xId) (ptrT, locE dId) [al8]), m3) ::
      ((IId hId, INSTR_Op gepOp), m4) ::
      ((IVoid 1, INSTR_Store (i32, c0) (ptrT, locE hId) [al4]), m5) ::
      ((IId vId, INSTR_Load sPtr (ptrT, locE dId) [al8]), m6) :: c := by
  refine ⟨by unfold afDf agg_fragbitsV; rfl, rfl, rfl, by unfold afDf agg_fragbitsV; rfl,
    _, _, _, _, _, _, _, rfl⟩

/-! ### The `gep` step -/

def steps4 : EOUP (List (Z × Z)) → Bool
  | raise_ret (some [(k, sz)]) => k.toInt * sz.toInt == 4
  | _ => false

theorem steps4_ok : steps4 (Vellvm.Semantics.Operations.Gep.gep_steps i8 [dv4]) = true := by
  decide +kernel

theorem gep_4 (a : Z) (pr : _) : ∃ a',
    Vellvm.Semantics.Operations.Gep.eval_gep gep_no_flags i8 (DVALUE_Base (DVALUE_Pointer (a, pr)))
      [dv4] = raise_ret (DVALUE_Base (DVALUE_Pointer (a', pr))) ∧ a'.toInt = a.toInt + 4 := by
  rw [Equiv.Ops.eval_gep_noflags]
  have h := steps4_ok
  revert h
  generalize Vellvm.Semantics.Operations.Gep.gep_steps i8 [dv4] = r
  intro h
  match r, h with
  | raise_ret (some [(k, sz)]), h =>
    simp only [steps4, beq_iff_eq] at h
    refine ⟨_, rfl, ?_⟩
    show (a + _).toInt = _
    rw [Z.toInt_add', Equiv.Ops.gep_offset_toInt]
    simp [Equiv.Ops.vsum, h]

/-- **`%h = getelementptr i8, ptr %d, i64 4`**: `%d`'s address plus 4, same provenance. -/
theorem gep4_step (F : FTab) (md : List (metadata dtyp)) (va : Option _) (s : FusedS)
    (a : Z) (pr : _) (hx : Maps.lookup dId (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, pr)))) :
    ∃ a', a'.toInt = a.toInt + 4 ∧
      RunsTo F (denote_instr ((IId hId, INSTR_Op gepOp), md) va) s ()
        (withLocals s (Maps.add hId (DVALUE_Base (DVALUE_Pointer (a', pr))) (locals s))) := by
  obtain ⟨a', hg, ha'⟩ := gep_4 a pr
  refine ⟨a', ha', ?_⟩
  intro T O r _ k
  rw [denote_instr_op, bind_bind, RunHypF3Reach.denote_exp'_gep, bind_bind]
  refine (VRun_atom r (some ptrT) (EXP_Ident (ID_Local dId)) _ s _ hx).trans ?_
  simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  refine (VRun_atom r _ _ _ s _ (atom_c4 _)).trans ?_
  rw [hg, VRun_EOU_ret, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

/-! ### The `store i32` step -/

theorem ss_i32 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 32))).toNat = 4 := by
  decide +kernel

theorem atom_c0 (l : Vellvm.Semantics.Handlers.Local.local_env) :
    ∃ i, atomVal l (some i32) c0 = some (DVALUE_Base (DVALUE_I 32 i)) :=
  ⟨_, by with_unfolding_all rfl⟩

/-- **A `store i32 %v, ptr %a, align 4` at the head of a `Reach6` position runs**: the `i32`'s bytes
are written over the 4 bytes at `a`, owned by its allocation. -/
theorem storeI32_reach {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (hR : Reach6 p F x)
    (n : int_ast) (ve : exp dtyp) (pe : raw_id) (m : List (metadata dtyp)) (c : code dtyp)
    (hxc : x.top.code = ((IVoid n, INSTR_Store (i32, ve) (ptrT, locE pe) [al4]), m) :: c)
    (i : Vellvm.Numeric.Integers.bit_int 32) (a : Z) (aid : N)
    (hve : atomVal (locals x.st) (some i32) ve = some (DVALUE_Base (DVALUE_I 32 i)))
    (hpe : Maps.lookup pe (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (h4 : (4:Int) ∣ a.toInt)
    (hown : ∀ j : Nat, j < 4 →
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (a.toInt + j)) = some (mb, some aid)) :
    Reach6 p F ⟨{ x.top with code := c }, x.callers,
      (Equiv.Ops.VState.setMem x.st.1 (Equiv.Ops.setRange (Equiv.Ops.memV x.st.1) aid a.toInt
        (baseBytes (DTYPE_I 32) (DVALUE_I 32 i))), x.st.2), x.log⟩ := by
  have hst := store_base_eq (DTYPE_I 32) (DVALUE_I 32 i) x.st.1 a aid (by rw [ss_i32]; exact hown)
  have hr : RunsTo F (denote_instr ((IVoid n, INSTR_Store (i32, ve) (ptrT, locE pe) [al4]), m) x.top.va)
      x.st () _ :=
    store_step F n i32 ptrT ve (locE pe) [al4] m x.top.va x.st _ (a, some [aid]) _
      hve hpe (hal4 a aid h4) hst
  exact Reach6.steps hR (.step (vstep6_instr (q := lower p) x.top _ c x.callers x.st _ x.log x.log
    hxc rfl hr rfl ⟨rfl, rfl⟩ rfl) (.refl _))

theorem baseBytes_i32_len (i : Vellvm.Numeric.Integers.bit_int 32) :
    (baseBytes (DTYPE_I 32) (DVALUE_I 32 i)).length = 4 := by
  rw [baseBytes, List.length_map, List.length_range, ss_i32]

/-- **The bytes of an `i32` store are integer bytes** (`BYTE_I`). -/
theorem baseGen_i32 (i : Vellvm.Numeric.Integers.bit_int 32) (j : Nat) :
    ∃ v, Equiv.Ops.baseGen (DVALUE_I 32 i) (N.ofNat j) = BYTE_I v :=
  ⟨_, rfl⟩

theorem baseBytes_i32_get (i : Vellvm.Numeric.Integers.bit_int 32) (j : Nat)
    (h : j < (baseBytes (DTYPE_I 32) (DVALUE_I 32 i)).length) :
    (baseBytes (DTYPE_I 32) (DVALUE_I 32 i))[j] = Equiv.Ops.baseGen (DVALUE_I 32 i) (N.ofNat j) := by
  simp only [baseBytes, List.getElem_map, List.getElem_range]

theorem ptrOffs_sPtr : (0 : N) ∈ ptrOffs sPtr := by decide +kernel

/-! ### The walk -/

set_option maxRecDepth 100000 in
/-- **`agg_fragbits.ll` reaches a `BadFragPtrLoad`**: on Vellvm's run, after the two `alloca`s,
`store ptr %x, ptr %d`, `%h = gep i8, ptr %d, i64 4` and `store i32 0, ptr %h`, the
`load {ptr}, ptr %d` is reached; the 8 bytes under its `ptr` leaf are `%x`'s pointer bytes 0–3 then
the `i32`'s integer bytes, which carry pointer bits but are not one pointer's. -/
theorem aggFrag_reach_bad : ∃ F x, Reach6 agg_fragbitsP F x ∧ BadFragPtrLoad F x := by
  obtain ⟨hdf, hgl, hfind, hargs, m1, m2, m3, m4, m5, m6, c, hcode⟩ := af_facts
  obtain ⟨F, x, hR, hx, -⟩ := reach6_main0_entry_ab agg_fragbitsP agg_fragbitsM afDf afB0
    modF4_af (by rw [lower_agg_fragbits]; decide +kernel) (by rw [lower_agg_fragbits]; decide +kernel)
    (by rw [lower_agg_fragbits, hgl]; decide) (by rw [lower_agg_fragbits, hgl]; decide)
    (by rw [lower_agg_fragbits, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold afDf agg_fragbitsV; rfl) hargs hfind
  rw [hcode] at hx
  have s8 : szT ptrT = 8 := by decide +kernel
  -- the two `alloca`s
  obtain ⟨l1, hR1⟩ := alloca_reach hR xId i32 [al4] 4 m1 _ hx rfl rfl rfl
  obtain ⟨l2, hR2⟩ := alloca_reach hR1 dId ptrT [al8] 8 m2 _ rfl rfl rfl rfl
  generalize hst1 : allocSt x.st xId i32 4 = st1 at hR1 hR2
  generalize hst2 : allocSt st1 dId ptrT 8 = st2 at hR2
  let xp : Vellvm.Semantics.Interfaces.Pointer.ptr := (nkS x.st 4, some [npS x.st])
  have hlx : Maps.lookup xId (locals st2) = some (DVALUE_Base (DVALUE_Pointer xp)) := by
    rw [← hst2, ← hst1]
    simp only [allocSt, locals_withLocals]
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide), Equiv.Sim.RMLaw.lookup_add_eq]
  have hld : Maps.lookup dId (locals st2) = some (DVALUE_Base (DVALUE_Pointer (nkS st1 8, some [npS st1]))) := by
    rw [← hst2]
    simp only [allocSt, locals_withLocals]
    rw [Equiv.Sim.RMLaw.lookup_add_eq]
  have hdIn : ∀ i : Nat, i < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV st2.1)
      (Z.ofInt ((nkS st1 8).toInt + i)) = some (mb, some (npS st1)) := by
    intro i hi; rw [← hst2]; exact read_allocSt_in st1 dId ptrT 8 i (by rw [s8]; exact hi)
  have h8d : (8:Int) ∣ (nkS st1 8).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  -- `store ptr %x, ptr %d`
  have hR3 := storeP_reach hR2 0 xId dId m3 _ rfl xp _ _ hlx hld h8d hdIn
  generalize hst3 : storePSt st2 (nkS st1 8) (npS st1) xp = st3 at hR3
  have hl3 : locals st3 = locals st2 := by rw [← hst3]; rfl
  have hd3 : ∀ i : Nat, (hi : i < 8) → read_byte_raw_mem (Equiv.Ops.memV st3.1) (Z.ofInt ((nkS st1 8).toInt + i)) =
      some (BYTE_Pointer xp (N.ofNat i), some (npS st1)) := by
    intro i hi
    rw [← hst3, read_setRange_in _ _ _ _ i (by rw [baseBytes_ptr_len]; exact hi), baseBytes_ptr_get]
  -- `%h = getelementptr i8, ptr %d, i64 4`
  let base : Z := nkS st1 8
  let aid : N := npS st1
  have hld3 : Maps.lookup dId (locals st3) = some (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) := hl3 ▸ hld
  obtain ⟨a', ha', hrG⟩ := gep4_step F m4 x.top.va st3 base (some [aid]) hld3
  have hR4 := Reach6.steps hR3 (.step (vstep6_instr (q := lower agg_fragbitsP) _ _ _ _ st3 _ l2 l2
    rfl rfl hrG rfl ⟨rfl, rfl⟩ rfl) (.refl _))
  generalize hst4 : withLocals st3 (Maps.add hId (DVALUE_Base (DVALUE_Pointer (a', some [aid]))) (locals st3)) = st4
    at hR4
  have hm4 : Equiv.Ops.memV st4.1 = Equiv.Ops.memV st3.1 := by rw [← hst4]; rfl
  have hlh4 : Maps.lookup hId (locals st4) = some (DVALUE_Base (DVALUE_Pointer (a', some [aid]))) := by
    rw [← hst4, locals_withLocals, Equiv.Sim.RMLaw.lookup_add_eq]
  have hld4 : Maps.lookup dId (locals st4) = some (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) := by
    rw [← hst4, locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]; exact hld3
  -- `store i32 0, ptr %h`
  obtain ⟨i0, hi0⟩ := atom_c0 (locals st4)
  have hR5 := storeI32_reach hR4 1 c0 hId m5 _ rfl i0 a' aid hi0 hlh4
    (by rw [ha']; exact Int.dvd_add (Int.dvd_trans (by decide) h8d) (Int.dvd_refl _)) (by
      intro j hj
      rw [hm4, show Z.ofInt (a'.toInt + j) = Z.ofInt (base.toInt + ((4 + j : Nat) : Int)) by
        congr 1; rw [ha']; push_cast; omega]
      exact ⟨_, hd3 (4 + j) (by omega)⟩)
  generalize hst5 : (Equiv.Ops.VState.setMem st4.1 (Equiv.Ops.setRange (Equiv.Ops.memV st4.1) aid a'.toInt
    (baseBytes (DTYPE_I 32) (DVALUE_I 32 i0))), st4.2) = st5 at hR5
  have hl5 : locals st5 = locals st4 := by rw [← hst5]; rfl
  -- the `load {ptr}, ptr %d`
  let f : Nat → Vellvm.Semantics.MemoryBytes.memory_byte := fun j =>
    if j < 4 then BYTE_Pointer xp (N.ofNat j) else Equiv.Ops.baseGen (DVALUE_I 32 i0) (N.ofNat (j - 4))
  refine ⟨F, _, hR5, (List.range 8).map f, ⟨vId, sPtr, ptrT, locE dId, [al8], m6, c,
    (base, some [aid]), 0, rfl, ?_, ptrOffs_sPtr, ?_⟩, ?_, ?_⟩
  · intro T O r _ k
    exact VRun_atom r _ _ k _ _ (by simp only [atomVal]; exact hl5 ▸ hld4)
  · have key : ∀ j ∈ List.range 8, (read_byte_raw_mem (vmem st5.1)
        (Z.ofInt (base.toInt + (0:N).toNat + j))).map Prod.fst = some (f j) := by
      intro j hj
      have hj8 := List.mem_range.1 hj
      have e0 : (base.toInt + (0:N).toNat + (j:Int)) = base.toInt + j := by simp
      rw [e0, ← hst5]
      show (read_byte_raw_mem (Equiv.Ops.memV (Equiv.Ops.VState.setMem st4.1 _)) _).map Prod.fst = _
      by_cases h4 : j < 4
      · rw [read_setRange_out _ _ _ _ _ (by rw [Z.toInt_ofInt, ha']; omega), hm4, hd3 j hj8]
        simp only [Option.map_some, f, h4, ↓reduceIte]
      · rw [show Z.ofInt (base.toInt + j) = Z.ofInt (a'.toInt + ((j - 4 : Nat) : Int)) by
          congr 1; rw [ha']; omega,
          read_setRange_in _ _ _ _ (j - 4) (by rw [baseBytes_i32_len]; omega), baseBytes_i32_get]
        simp only [Option.map_some, f, h4, ↓reduceIte]
    exact mapM_some _ f _ key
  · exact ⟨BYTE_Pointer xp (N.ofNat 0), List.mem_map.2 ⟨0, List.mem_range.2 (by decide), rfl⟩, .inl ⟨xp, _, rfl⟩⟩
  · rintro ⟨pp, h⟩
    have h' := List.map_inj_left.1 h
    have a4 := h' 4 (List.mem_range.2 (by decide))
    simp only [f, show ¬ (4 < 4) from by decide, ↓reduceIte] at a4
    obtain ⟨v, hv⟩ := baseGen_i32 i0 (4 - 4)
    rw [hv] at a4
    cases a4

/-- **`agg_fragbits.ll` fails `NoPtrMix`** (`aggFrag_reach_bad`, arm 1). -/
theorem not_noPtrMix_agg_fragbits : ¬ NoPtrMix agg_fragbitsP := fun h =>
  let ⟨F, x, hR, hB⟩ := aggFrag_reach_bad
  h F x hR (.inl hB)

end run
end Equiv.Whole.GlueF6FullAggFragReach
