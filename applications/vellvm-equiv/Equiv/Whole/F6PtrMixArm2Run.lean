import Equiv.Whole.F6PtrMixRun
import Equiv.Whole.F6Examples

/-!
# F6 NoPtrMix arm 2 mutation: the run facts

`nullpun.ll` stores `i64 0` into `%s` and loads it back as a `ptr`
(`%z = load ptr, ptr %s`). That is the pun that starts the N-2 disagreement (a later `store ptr %z`
writes `BYTE_Pointer` bytes on Vellvm's side and integer bytes on LLVM2Lean's). This file proves, on
Vellvm's own run (`Reach6`, built from `runV`), that the pun load is a `BadPtrMix` by arm 2
(`BadIntPtrLoad`):

* `nullpun_reach_bad`: from `@main`'s entry (`F6CoverageCexRun.reach6_main0_entry_ab`), the three
  `alloca`s (`F6PtrMixRun.alloca_reach`) and the `store i64 0, ptr %s` (`storeB_reach`, a base-type
  store, `F6Mutations.store_base_eq`) reach `%z = load ptr, ptr %s`. The 8 bytes at `%s` are the
  `i64`'s `BYTE_I` bytes, so `F6Examples.badPtrMix_of_intBytes` applies (`¬ HasPtrByte`).
* `not_noPtrMix_nullpun`: so `nullpun.ll`, an F6a program (`F6Examples.inF6a_nullpun`), fails
  `NoPtrMix`.

So arm 2 of NoPtrMix has a Lean mutation on a real program where the sides disagree
(Vellvm returns 1, LLVM2Lean refuses the final `load ptr`
with "mixed pointer fragments"). Standard axioms only.

The pun load proved bad here is not where the sides disagree: both sides return the null-valued
pointer there. They disagree only at the final `%q = load ptr, ptr %d`, after the 4-byte `memcpy`
of `null` over `%z`'s copy. Arm 2 fires at the earlier pun load and is conservative: it also
excludes `nullpun_ctl.ll` (no `memcpy`, the sides agree), which has the
same pun load.
-/

namespace Equiv.Whole.F6PtrMixArm2Run
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

section run
open Equiv.Whole.RunHypF3Reach (ptrT al8 store_step)
open Equiv.Whole.F6Mutations (vstep6_instr Reach6.steps hal8 sId store_base_eq baseBytes ss_i64)
open Equiv.Whole.F6CoverageCexRun (i64 reach6_main0_entry_ab)
open Equiv.Whole.F6PtrMixRun (dId locE allocSt alloca_reach nkS npS szT read_allocSt_in read_allocSt_out
  nk_allocSt read_setRange_in mapM_some)

set_option maxRecDepth 100000 in
theorem modF4_np : Equiv.Ops.MemInvInitF4.ModF4 (lower nullpunP) nullpunM where
  globals := by rw [lower_nullpun]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_nullpun]; decide +kernel
  nodup := by rw [lower_nullpun]; decide +kernel
  noKernel := by decide +kernel

def npDf : definition dtyp (cfg dtyp) := nullpunV.m_definitions[0]!
def npB0 : block dtyp := (blks (df_instrs npDf))[0]!
abbrev nId : raw_id := Name (string% "n")
abbrev zId : raw_id := Name (string% "z")
abbrev c0 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))

set_option maxRecDepth 10000 in
theorem np_facts : nullpunV.m_definitions = [npDf] ∧ nullpunV.m_globals = [] ∧
    RM.find (init (df_instrs npDf)) (ocfg_map (blks (df_instrs npDf))) = some npB0 ∧
    df_args npDf = [] ∧
    ∃ m1 m2 m3 m4 m5 c, npB0.blk_code =
      ((IId sId, INSTR_Alloca i64 [al8]), m1) ::
      ((IId dId, INSTR_Alloca ptrT [al8]), m2) ::
      ((IId nId, INSTR_Alloca ptrT [al8]), m3) ::
      ((IVoid 0, INSTR_Store (i64, c0) (ptrT, locE sId) [al8]), m4) ::
      ((IId zId, INSTR_Load ptrT (ptrT, locE sId) [al8]), m5) :: c :=
  ⟨by unfold npDf nullpunV; rfl, rfl, rfl, by unfold npDf nullpunV; rfl, _, _, _, _, _, _, rfl⟩

/-- **A `store` of a base-type value through a local pointer, `align 8`, at the head of a `Reach6`
position runs**: the value's bytes (`baseBytes`) are written over the pointee, owned by its
allocation. -/
theorem storeB_reach {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (hR : Reach6 p F x)
    (n : int_ast) (dtb : dtyp_base) (ve : exp dtyp) (pe : raw_id) (m : List (metadata dtyp)) (c : code dtyp)
    (hxc : x.top.code = ((IVoid n, INSTR_Store (DTYPE_Base dtb, ve) (ptrT, locE pe) [al8]), m) :: c)
    (dv : dvalue_base) (a : Z) (aid : N)
    (hve : atomVal (locals x.st) (some (DTYPE_Base dtb)) ve = some (DVALUE_Base dv))
    (hpe : Maps.lookup pe (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (h8 : (8:Int) ∣ a.toInt)
    (hown : ∀ i : Nat, i < szT (DTYPE_Base dtb) →
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) :
    Reach6 p F ⟨{ x.top with code := c }, x.callers,
      (Equiv.Ops.VState.setMem x.st.1 (Equiv.Ops.setRange (Equiv.Ops.memV x.st.1) aid a.toInt (baseBytes dtb dv)),
        x.st.2), x.log⟩ := by
  have hst := store_base_eq dtb dv x.st.1 a aid hown
  have hr : RunsTo F (denote_instr ((IVoid n, INSTR_Store (DTYPE_Base dtb, ve) (ptrT, locE pe) [al8]), m) x.top.va)
      x.st () _ :=
    store_step F n (DTYPE_Base dtb) ptrT ve (locE pe) [al8] m x.top.va x.st _ (a, some [aid]) _
      hve hpe (hal8 a aid h8) hst
  exact Reach6.steps hR (.step (vstep6_instr (q := lower p) x.top _ c x.callers x.st _ x.log x.log
    hxc rfl hr rfl ⟨rfl, rfl⟩ rfl) (.refl _))

/-- **The bytes of an `i64` store are integer bytes** (`BYTE_I`). -/
theorem baseGen_i64 (i : Vellvm.Numeric.Integers.bit_int 64) (j : Nat) :
    ∃ v, Equiv.Ops.baseGen (DVALUE_I 64 i) (N.ofNat j) = BYTE_I v :=
  ⟨_, rfl⟩

theorem baseBytes_i64_len (i : Vellvm.Numeric.Integers.bit_int 64) :
    (baseBytes (DTYPE_I 64) (DVALUE_I 64 i)).length = 8 := by
  rw [baseBytes, List.length_map, List.length_range, ss_i64]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **`nullpun.ll` reaches a `BadPtrMix`** (arm 2): on Vellvm's run, after the three `alloca`s and
`store i64 0, ptr %s`, the pun `%z = load ptr, ptr %s` is reached, and the 8 bytes under its `ptr`
leaf are the `i64`'s `BYTE_I` bytes, with no pointer bits. -/
theorem nullpun_reach_bad : ∃ F x, Reach6 nullpunP F x ∧ BadPtrMix F x := by
  obtain ⟨hdf, hgl, hfind, hargs, m1, m2, m3, m4, m5, c, hcode⟩ := np_facts
  obtain ⟨F, x, hR, hx, -⟩ := reach6_main0_entry_ab nullpunP nullpunM npDf npB0
    modF4_np (by rw [lower_nullpun]; decide +kernel) (by rw [lower_nullpun]; decide +kernel)
    (by rw [lower_nullpun, hgl]; decide) (by rw [lower_nullpun, hgl]; decide)
    (by rw [lower_nullpun, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold npDf nullpunV; rfl) hargs hfind
  rw [hcode] at hx
  have s8i : szT i64 = 8 := by decide +kernel
  have s8 : szT ptrT = 8 := by decide +kernel
  -- the three `alloca`s
  obtain ⟨l1, hR1⟩ := alloca_reach hR sId i64 [al8] 8 m1 _ hx rfl rfl rfl
  obtain ⟨l2, hR2⟩ := alloca_reach hR1 dId ptrT [al8] 8 m2 _ rfl rfl rfl rfl
  obtain ⟨l3, hR3⟩ := alloca_reach hR2 nId ptrT [al8] 8 m3 _ rfl rfl rfl rfl
  have o1 := nk_allocSt x.st sId i64 8 8 (by omega)
  have o2 := nk_allocSt (allocSt x.st sId i64 8) dId ptrT 8 8 (by omega)
  rw [s8i] at o1; rw [s8] at o2
  generalize hst1 : allocSt x.st sId i64 8 = st1 at hR1 hR2 hR3 o1 o2
  generalize hst2 : allocSt st1 dId ptrT 8 = st2 at hR2 hR3 o2
  generalize hst3 : allocSt st2 nId ptrT 8 = st3 at hR3
  have hls : Maps.lookup sId (locals st3) = some (DVALUE_Base (DVALUE_Pointer (nkS x.st 8, some [npS x.st]))) := by
    rw [← hst3, ← hst2, ← hst1]
    simp only [allocSt, locals_withLocals]
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide), Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide),
      Equiv.Sim.RMLaw.lookup_add_eq]
  have hsIn : ∀ i : Nat, i < szT i64 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV st3.1)
      (Z.ofInt ((nkS x.st 8).toInt + i)) = some (mb, some (npS x.st)) := by
    intro i hi
    rw [s8i] at hi
    rw [← hst3, read_allocSt_out st2 nId ptrT 8 _ (by rw [Z.toInt_ofInt]; omega), ← hst2,
      read_allocSt_out st1 dId ptrT 8 _ (by rw [Z.toInt_ofInt]; omega), ← hst1]
    exact read_allocSt_in x.st sId i64 8 i (by rw [s8i]; exact hi)
  have h8s : (8:Int) ∣ (nkS x.st 8).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  -- `store i64 0, ptr %s`
  obtain ⟨i0, hv0⟩ : ∃ i, atomVal (locals st3) (some i64) c0 = some (DVALUE_Base (DVALUE_I 64 i)) := by
    exact ⟨_, by with_unfolding_all rfl⟩
  have hR4 := storeB_reach hR3 0 (DTYPE_I 64) c0 sId m4 _ rfl (DVALUE_I 64 i0) _ _ hv0 hls h8s hsIn
  generalize hst4 : (Equiv.Ops.VState.setMem st3.1 (Equiv.Ops.setRange (Equiv.Ops.memV st3.1) (npS x.st)
    (nkS x.st 8).toInt (baseBytes (DTYPE_I 64) (DVALUE_I 64 i0))), st3.2) = st4 at hR4
  have hl4 : locals st4 = locals st3 := by rw [← hst4]; rfl
  -- the pun `load ptr, ptr %s`
  let f : Nat → Vellvm.Semantics.MemoryBytes.memory_byte := fun j => Equiv.Ops.baseGen (DVALUE_I 64 i0) (N.ofNat j)
  refine ⟨F, _, hR4, Equiv.Whole.F6Examples.badPtrMix_of_intBytes F _ f (baseGen_i64 i0)
    ⟨zId, ptrT, ptrT, locE sId, [al8], m5, c, (nkS x.st 8, some [npS x.st]), 0, rfl, ?_, by decide, ?_⟩⟩
  · intro T O r _ k
    exact VRun_atom r _ _ k _ _ (by simp only [atomVal]; exact hl4 ▸ hls)
  · have key : ∀ j ∈ List.range 8, (read_byte_raw_mem (vmem st4.1)
        (Z.ofInt ((nkS x.st 8).toInt + (0:N).toNat + j))).map Prod.fst = some (f j) := by
      intro j hj
      have hj8 := List.mem_range.1 hj
      have e0 : ((nkS x.st 8).toInt + (0:N).toNat + (j:Int)) = (nkS x.st 8).toInt + j := by simp
      rw [e0, ← hst4]
      show (read_byte_raw_mem (Equiv.Ops.memV (Equiv.Ops.VState.setMem st3.1 _)) _).map Prod.fst = _
      rw [read_setRange_in _ _ _ _ j (by rw [baseBytes_i64_len]; exact hj8)]
      simp only [Option.map_some, baseBytes, List.getElem_map, List.getElem_range, f]
    exact mapM_some _ f _ key

/-- **`nullpun.ll` fails `NoPtrMix`** (`nullpun_reach_bad`, arm 2). -/
theorem not_noPtrMix_nullpun : ¬ NoPtrMix nullpunP := fun h =>
  let ⟨F, x, hR, hB⟩ := nullpun_reach_bad
  h F x hR hB

end run
end Equiv.Whole.F6PtrMixArm2Run
