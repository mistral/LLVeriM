import Equiv.Whole.AARelocSinkF6Cascade
import Equiv.Whole.PrefixLockRetResume
import Equiv.Whole.PutsStrF4
import Equiv.Whole.UBFreeF4AlignLExamples

/-!
# The integer-load and `puts` arms, reached

The load arm (`BadAddrObsLoad`) and the `puts` arm (`BadAddrObsPuts`) of `AASink.BadAddrObs` at a
position of Vellvm's real run (`Reach6`), on the two `aa.oracle-indep` programs that read a pointer's
address through memory and not through an instruction.

- `mut_slot_intload_reach_iff` (mutation and control, arm 2 `BadAddrObsLoad`): `mut_slot_intload.ll`
  runs `malloc(8)` twice (`%p`, `%q`), `%s = alloca ptr, align 8`, `store ptr %q, ptr %s`, and reaches
  `%i = load i64, ptr %s`. The 8 loaded bytes are `%q`'s pointer bytes. The sink fires there **iff**
  `S` holds `%q`'s block: the mutation is the `→` direction (`mut_slot_intload_reach_addrObs`), the
  control the `←` one. In particular the slot's own (stack) block does not matter, and a heap-only `S`
  without `%q`'s block admits the position.
- `mut_puts_reach_addrObs` (mutation, arm 3 `BadAddrObsPuts`): `mut_puts.ll` runs `malloc(8)` twice
  (`%p`, `%q`) and `store ptr %p, ptr @buf, align 1`, and reaches `%c = call i32 @puts(ptr @buf)`.
  Byte `0` of `@buf` is `%p`'s pointer byte `0`, so the sink fires there (at `k = 0`) at every `S`
  that holds `%p`'s block.

The programs' observable outcomes (by design, `mut_slot_intload` returns the low 4 bits of `%q`'s
address and `mut_puts` prints `%p`'s low address byte, so Vellvm's and LLVM2Lean's results differ
when the block is relocated) are **not part of these theorems**. `base` is existential: nothing here
states `base % 16 = 8` or `RelocAid x aid`. The theorems show only that the run reaches the position
and that the arm fires there at every `S` holding the block (and, for the load arm, only then).

No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.AARelocSinkF6LoadPuts
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Numeric
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.AASink
open Equiv.Whole.AASinkExamples (mLog mallocPos vstep6_malloc8 lookup_malloc8 lookup_malloc8_ne np8_malloc8)
open Equiv.Whole.AARelocWitnessF6 Equiv.Whole.AARelocWitnessF6Adm
open Equiv.Whole.RunHypF3Reach (alloca_step alloca_al store_step al8)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
/-- The store size of `t`, as a `Nat`. -/
abbrev szN (t : dtyp) : Nat := (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat

/-- The log entry of an `alloca t, align 8` block at `base`. -/
abbrev a8Log (t : dtyp) (base : Z) : LogE :=
  ⟨base, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t, declAlign t [al8]⟩

/-- **An `alloca t, align 8` step** of the F6 machine: the new block gets allocation id `np8 x.st`,
is logged, sits at an 8-aligned base, and owns its `szN t` bytes. -/
theorem vstep6_alloca8 (q : mcfg dtyp) (F : FTab) (x : VPos) (y : raw_id) (t : dtyp)
    (m : List (metadata dtyp)) (c : code dtyp) (hxc : x.top.code = ((IId y, INSTR_Alloca t [al8]), m) :: c)
    (hv : dtyp_eqb t (DTYPE_Base DTYPE_Void) = false) :
    ∃ (s' : FusedS) (base : Z), VStep6 q F x ⟨{ x.top with code := c }, x.callers, s',
        fun a => if a = np8 x.st then some (a8Log t base) else x.log a⟩ ∧
      Maps.lookup y (locals s') = some (DVALUE_Base (DVALUE_Pointer (base, some [np8 x.st]))) ∧
      (∀ z, z ≠ y → Maps.lookup z (locals s') = Maps.lookup z (locals x.st)) ∧
      (8:Int) ∣ base.toInt ∧
      (∀ i < szN t, ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s'.1) (Z.ofInt (base.toInt + i)) =
        some (mb, some (np8 x.st))) := by
  obtain ⟨top, cs, s, log⟩ := x
  have hAl := alloca_al t 8 s.1 hv
  refine ⟨_, _, vstep6_instr top _ c cs s _ log _ hxc rfl
      (alloca_step F y t [al8] m top.va rfl s _ _ hAl)
      ⟨1, _, _, _, rfl, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl,
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _, fun z hz => Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm hz),
    Equiv.Whole.RunHypF3frExamples.nk_dvd8 _, ?_⟩
  intro i hi
  show ∃ mb, read_byte_raw_mem (Equiv.Ops.memV (Equiv.Bridge.VState.allocStack _ _ _ _)) _ = _
  rw [Equiv.Ops.MainEntryF4.read_alloc]
  split
  · exact ⟨_, rfl⟩
  · rename_i hn
    have hi' : i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat := hi
    exfalso; apply hn
    simp only [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]
    omega

/-- **Byte `j` of a stored pointer** is `BYTE_Pointer pq j`, in the stored range's allocation. -/
theorem read_store_ptr (σ : state) (aid : N) (a : Z) (pq : Vellvm.Semantics.Interfaces.Pointer.ptr)
    (j : Nat) (hj : j < 8) :
    read_byte_raw_mem (vmem (Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aid a.toInt
      (baseBytes DTYPE_Pointer (DVALUE_Pointer pq))))) (Z.ofInt (a.toInt + j)) =
      some (BYTE_Pointer pq (N.ofNat j), some aid) := by
  show read_byte_raw_mem (Equiv.Ops.setRange _ _ _ _) _ = _
  have hl : (baseBytes DTYPE_Pointer (DVALUE_Pointer pq)).length = 8 := by
    simp only [baseBytes, List.length_map, List.length_range, ss_ptr]
  rw [Equiv.Ops.find_setRange, dite_eq_left_of_eq_true (eq_true (by rw [Z.toInt_ofInt, hl]; omega))]
  have e : (Z.toInt (Z.ofInt (a.toInt + j)) - a.toInt).toNat = j := by rw [Z.toInt_ofInt]; omega
  simp only [baseBytes, e, List.getElem_map, List.getElem_range, Equiv.Ops.baseGen]

/-- **A read in the stored range of a pointer** gives a byte of that pointer. -/
theorem read_store_ptr_inv (σ : state) (aid : N) (a : Z) (pq : Vellvm.Semantics.Interfaces.Pointer.ptr)
    (j : Nat) (hj : j < 8) (mb : _) (aid' : Option N)
    (h : read_byte_raw_mem (vmem (Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aid a.toInt
      (baseBytes DTYPE_Pointer (DVALUE_Pointer pq))))) (Z.ofInt (a.toInt + j)) = some (mb, aid')) :
    mb = BYTE_Pointer pq (N.ofNat j) := by
  rw [read_store_ptr σ aid a pq j hj] at h
  injection h with h; injection h with h; exact h.symm

theorem sId_ne_qId : sId ≠ qId := by decide +kernel
theorem sId_ne_pId : sId ≠ pId := by decide +kernel
theorem hv_ptr : dtyp_eqb ptrT (DTYPE_Base DTYPE_Void) = false := by decide +kernel

/-! ## `mut_slot_intload.ll` -/

/-- `%s = alloca ptr, align 8`. -/
abbrev allocaS (m : List (metadata dtyp)) : VInstrT := ((IId sId, INSTR_Alloca ptrT [al8]), m)
/-- `store ptr %q, ptr %s, align 8`. -/
abbrev storeQS (m : List (metadata dtyp)) : VInstrT :=
  ((IVoid 0, INSTR_Store (ptrT, EXP_Ident (ID_Local qId)) (ptrT, EXP_Ident (ID_Local sId)) [al8]), m)
/-- `%i = load i64, ptr %s, align 8`. -/
abbrev loadIS (m : List (metadata dtyp)) : VInstrT :=
  ((IId iId, INSTR_Load tI64 (ptrT, EXP_Ident (ID_Local sId)) [al8]), m)

set_option maxRecDepth 10000 in
theorem msi_code : ∃ m1 m2 mA mS mL c, mut_slot_intloadB0.blk_code =
    mallocI8 pId m1 :: mallocI8 qId m2 :: allocaS mA :: storeQS mS :: loadIS mL :: c ∧
    metadata_range m1 = none ∧ metadata_range m2 = none := by
  refine ⟨_, _, _, _, _, _, rfl, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- **The sink at an `i64` load of a slot holding a stored pointer**: at a position whose head is
`loadIS`, where `%s` is a pointer to `ab` (allocation `aidb`) and the 8 bytes at `ab` are `pq`'s
stored bytes, `BadAddrObs S` holds iff `S` holds `pq`'s allocation `aidq`. -/
theorem slotLoad_addrObs_iff (F : FTab) (x : VPos) (mL : List (metadata dtyp)) (c : code dtyp)
    (hc : x.top.code = loadIS mL :: c) (ab : Z) (aidb : N) (σ : state) (bq : Z) (aidq : N)
    (hs : Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (ab, some [aidb]))))
    (hm : x.st.1 = Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aidb ab.toInt
      (baseBytes DTYPE_Pointer (DVALUE_Pointer (bq, some [aidq]))))) (S : N → Prop) :
    BadAddrObs S F x ↔ S aidq := by
  have hev : EvalTo F (some ptrT) (EXP_Ident (ID_Local sId)) x.st (DVALUE_Base (DVALUE_Pointer (ab, some [aidb]))) :=
    fun r _ k => VRun_atom r _ _ k _ _ hs
  constructor
  · rintro (⟨o, v, c', aid', ho, -⟩ | ⟨t, k, du, e, v, a, j, mb, aid', pp, idx, c', aid, hh, -, -, hv, ⟨b, rfl, rfl⟩,
      hj, hrd, rfl, hp, hS⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc', -⟩ | ⟨_, _, _, _, hh, -⟩)
    · simp [headAddrObs, hc] at ho
    · simp only [headAccess, hc, Option.some.injEq, Prod.mk.injEq] at hh
      obtain ⟨rfl, -, rfl, rfl⟩ := hh
      have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev hv
      injection this with this; injection this with this; subst this
      rw [ss_i64] at hj
      rw [hm] at hrd
      have e := read_store_ptr_inv σ aidb ab _ j hj _ _ hrd
      injection e with e1 e2; subst e1
      simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨-, rfl⟩ := hp
      exact hS
    · rw [hc] at hc'; cases hc'
    · simp [GlueF4.headFree, hc] at hh
  · intro hS
    refine .inr (.inl ⟨tI64, accAlign tI64 [al8], ptrT, EXP_Ident (ID_Local sId), _, ab, 0, _, some aidb, (bq, some [aidq]), 0, bq,
      aidq, by simp [headAccess, hc], ⟨iId, [al8], mL, c, hc⟩, by decide, hev, ⟨_, rfl, rfl⟩,
      by rw [ss_i64]; decide, ?_, rfl, by simp [ptrOf, Equiv.Bridge.VPtr.aid?], hS⟩)
    rw [hm]
    exact read_store_ptr σ aidb ab _ 0 (by decide)

set_option maxRecDepth 100000 in
/-- **Mutation and control** (arm 2 `BadAddrObsLoad`; `mut_slot_intload.ll`): on Vellvm's run,
`%i = load i64, ptr %s` is reached after the two `malloc(8)`s, `%s = alloca ptr` and
`store ptr %q, ptr %s`. The load reads `%q`'s pointer bytes, so the sink fires there exactly at the
`S` that hold `%q`'s block (logged at its Vellvm base), whatever `S` says of `%s`'s stack block. -/
theorem mut_slot_intload_reach_iff : ∃ F x aid, Reach6 mut_slot_intloadP F x ∧
    (∃ base, x.log aid = some (mLog base)) ∧ ∀ S : N → Prop, BadAddrObs S F x ↔ S aid := by
  obtain ⟨hdf, hfind, hargs, -⟩ := mut_slot_intload_facts
  obtain ⟨m1, m2, mA, mS, mL, c, hcode, hm1, hm2⟩ := msi_code
  obtain ⟨F, x, hR, hx, -, -, -⟩ := reach6_main0_entry mut_slot_intloadP mut_slot_intloadM mut_slot_intloadDf
    mut_slot_intloadB0 modF4_mut_slot_intload (by rw [lower_mut_slot_intload]; decide +kernel)
    (by rw [lower_mut_slot_intload]; decide +kernel) (by rw [lower_mut_slot_intload]; decide +kernel)
    (by rw [lower_mut_slot_intload]; decide +kernel)
    (by rw [lower_mut_slot_intload, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold mut_slot_intloadDf mut_slot_intloadV; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: allocaS mA :: storeQS mS :: loadIS mL :: c := by
    rw [hx, hcode]
  -- `%p = malloc(8)`, `%q = malloc(8)`
  have st1 := vstep6_malloc8 (lower mut_slot_intloadP) F x pId m1 hm1 _ hxc
  let x1 := mallocPos x pId (mallocI8 qId m2 :: allocaS mA :: storeQS mS :: loadIS mL :: c)
  have st2 := vstep6_malloc8 (lower mut_slot_intloadP) F x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (allocaS mA :: storeQS mS :: loadIS mL :: c)
  have hq2 : Maps.lookup qId (locals x2.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x1.st, some [np8 x1.st]))) :=
    lookup_malloc8 _ _
  have hlog2 : x2.log (np8 x1.st) = some (mLog (nk8 x1.st)) := by
    show (if _ = _ then _ else _) = _
    simp only [↓reduceIte]
  have hne : np8 x1.st ≠ np8 x2.st := Ne.symm (np8_malloc8 _ _)
  -- `%s = alloca ptr, align 8`
  obtain ⟨s3, ab, st3, hs3, hl3, hdvd, hown⟩ :=
    vstep6_alloca8 (lower mut_slot_intloadP) F x2 sId ptrT mA (storeQS mS :: loadIS mL :: c) rfl hv_ptr
  let x3 : VPos := ⟨{ x2.top with code := storeQS mS :: loadIS mL :: c }, x2.callers, s3,
    fun a => if a = np8 x2.st then some (a8Log ptrT ab) else x2.log a⟩
  have hq3 : Maps.lookup qId (locals s3) = some (DVALUE_Base (DVALUE_Pointer (nk8 x1.st, some [np8 x1.st]))) := by
    rw [hl3 _ (Ne.symm sId_ne_qId)]; exact hq2
  have hlog3 : x3.log (np8 x1.st) = some (mLog (nk8 x1.st)) := by
    show (if np8 x1.st = np8 x2.st then _ else _) = _
    simp only [hne, ↓reduceIte]; exact hlog2
  -- `store ptr %q, ptr %s, align 8`
  have hst := store_base_eq DTYPE_Pointer (DVALUE_Pointer (nk8 x1.st, some [np8 x1.st])) s3.1 ab (np8 x2.st) hown
  have hrunS : RunsTo F (denote_instr (storeQS mS) x3.top.va) s3 ()
      (Equiv.Ops.VState.setMem s3.1 (Equiv.Ops.setRange (Equiv.Ops.memV s3.1) (np8 x2.st) ab.toInt
        (baseBytes DTYPE_Pointer (DVALUE_Pointer (nk8 x1.st, some [np8 x1.st])))), s3.2) :=
    store_step F 0 ptrT ptrT (EXP_Ident (ID_Local qId)) (EXP_Ident (ID_Local sId)) [al8] mS x3.top.va s3 _
      (ab, some [np8 x2.st]) _ hq3 hs3 (hal8 ab _ hdvd) hst
  have st4 := vstep6_instr (q := lower mut_slot_intloadP) x3.top _ (loadIS mL :: c) x3.callers s3 _
    x3.log x3.log rfl rfl hrunS rfl ⟨rfl, rfl⟩ rfl
  refine ⟨F, _, np8 x1.st, Reach6.steps hR (.step st1 (.step st2 (.step st3 (.step st4 (.refl _))))),
    ⟨nk8 x1.st, hlog3⟩, fun S => slotLoad_addrObs_iff F _ mL c rfl ab (np8 x2.st) s3.1 _ _ hs3 rfl S⟩

/-- **Mutation** (arm 2 `BadAddrObsLoad`; `mut_slot_intload.ll`): the sink fires at the reached
`load i64` at every `S` that holds `%q`'s block (`mut_slot_intload_reach_iff`, `←`). -/
theorem mut_slot_intload_reach_addrObs : ∃ F x aid, Reach6 mut_slot_intloadP F x ∧
    (∃ base, x.log aid = some (mLog base)) ∧ ∀ S : N → Prop, S aid → BadAddrObs S F x :=
  let ⟨F, x, aid, hR, hl, h⟩ := mut_slot_intload_reach_iff
  ⟨F, x, aid, hR, hl, fun S hS => (h S).2 hS⟩

/-- **Control** (`mut_slot_intload.ll`): at the same reached `load i64`, the sink does not fire at
any `S` that leaves `%q`'s block out (`mut_slot_intload_reach_iff`, `→`). -/
theorem mut_slot_intload_reach_noAddrObs : ∃ F x aid, Reach6 mut_slot_intloadP F x ∧
    (∃ base, x.log aid = some (mLog base)) ∧ ∀ S : N → Prop, ¬ S aid → ¬ BadAddrObs S F x :=
  let ⟨F, x, aid, hR, hl, h⟩ := mut_slot_intload_reach_iff
  ⟨F, x, aid, hR, hl, fun S hS hB => hS ((h S).1 hB)⟩

/-! ## `mut_puts.ll` -/

/-- `@buf`, `@puts` and `%c`. -/
abbrev bufId : raw_id := Name (string% "buf")
abbrev putsNm : raw_id := Name (string% "puts")
abbrev cId : raw_id := Name (string% "c")
/-- `align 1`. -/
abbrev al1 : annotation dtyp := ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil)))
/-- `store ptr %p, ptr @buf, align 1`. -/
abbrev storePB (m : List (metadata dtyp)) : VInstrT :=
  ((IVoid 0, INSTR_Store (ptrT, EXP_Ident (ID_Local pId)) (ptrT, EXP_Ident (ID_Global bufId)) [al1]), m)
/-- `%c = call i32 @puts(ptr @buf)`. -/
abbrev putsC (m : List (metadata dtyp)) : VInstrT :=
  ((IId cId, INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global putsNm))
    [((ptrT, EXP_Ident (ID_Global bufId)), [])] [] []), m)

set_option maxRecDepth 10000 in
/-- `@main`'s entry block: the two mallocs, the store to `@buf`, the `@puts` call. -/
theorem mut_puts_code : ∃ m1 m2 mS mC c, mut_putsB0.blk_code =
    mallocI8 pId m1 :: mallocI8 qId m2 :: storePB mS :: putsC mC :: c ∧
    metadata_range m1 = none ∧ metadata_range m2 = none := by
  refine ⟨_, _, _, _, _, rfl, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- `@buf = global [16 x i8] zeroinitializer`. -/
def bufG : global dtyp := mut_putsV.m_globals[0]!

set_option maxRecDepth 10000 in
/-- `@buf` is a global of the lowered module. -/
theorem bufG_facts : bufG ∈ (lower mut_putsP).m_globals ∧ bufG.g_ident = bufId ∧
    Equiv.Ops.MainEntryF4.SS bufG.g_typ = 16 := by
  rw [lower_mut_puts]
  refine ⟨by unfold bufG mut_putsV; exact List.mem_cons_self .., by unfold bufG mut_putsV; rfl, by decide +kernel⟩

/-- `@puts` is a library function of `mut_puts.ll`. -/
theorem hmemL : (putsNm, Vellvm.Semantics.Libraries.puts_denotation) ∈
    Vellvm.Semantics.Libraries.library_functions (lower mut_putsP).m_declarations := by
  rw [lower_mut_puts]
  unfold Vellvm.Semantics.Libraries.library_functions
  refine List.mem_filter.2 ⟨List.mem_cons.2 (.inl (Prod.ext (by decide +kernel) rfl)), ?_⟩
  decide +kernel


/-- `RunHypF3Reach.store_step` with the address a global (`atomVal4`). -/
theorem storeG_step (F : FTab) (n : int_ast) (dt du : dtyp) (ve pe : exp dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option _)
    (s : FusedS) (v : dvalue) (a : Vellvm.Semantics.Interfaces.Pointer.ptr) (σ' : state)
    (hv : atomVal (locals s) (some dt) ve = some v)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some du) pe = some (DVALUE_Base (DVALUE_Pointer a)))
    (hal : ∀ msg, Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base (DVALUE_Pointer a)) anns msg = raise_ret ())
    (h : memM_interp (E := MCFGEbot) (handle_memoryM (Store dt (DVALUE_Base (DVALUE_Pointer a)) v)) s.1 = Ret (σ', ())) :
    RunsTo F (denote_instr ((IVoid n, INSTR_Store (dt, ve) (du, pe) anns), md) va) s () (σ', s.2) := by
  intro T O r _ k
  simp only [denote_instr, ITree.bind_eq, ITree.pure_eq, bind_bind]
  refine (VRun_atom r _ _ _ s v hv).trans ?_
  refine (Equiv.Sim.InstrF4Mem.VRun_atom4 r _ _ _ s _ ha).trans ?_
  rw [hal, VRun_EOU_ret]
  rw [store_eq]
  refine (Run_vis_mem r _ _ s σ' () h).trans (.of_eq ?_)
  simp only [bind_ret_l]

/-- `align 1` holds at every address. -/
theorem hal1 (addr : Z) (aid : N) (msg : string) :
    Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) [al1] msg = raise_ret () :=
  Equiv.Whole.UBFreeF4AlignLExamples.hal1 addr aid msg


/-- `malloc(8)` keeps every byte that was already there. -/
theorem read_malloc8_old (st : FusedS) (y : raw_id) (z : Z)
    (h : read_byte_raw_mem (Equiv.Ops.memV st.1) z ≠ none) :
    read_byte_raw_mem (Equiv.Ops.memV (malloc8St st y).1) z = read_byte_raw_mem (Equiv.Ops.memV st.1) z := by
  have hlt : z.toInt < (nk8 st).toInt := Equiv.Sim.VMainF1.lt_next_key (Equiv.Ops.memV st.1) 8 z h
  show read_byte_raw_mem (Equiv.Ops.memV (Equiv.Bridge.VState.allocHeap { st.1 with state_provenance := np8 st } (np8 st) (nk8 st) bytes8)) z = _
  refine (Equiv.Bridge.read_allocHeap_out { st.1 with state_provenance := np8 st } (np8 st) (nk8 st) bytes8 z
    fun j _ he => ?_).trans rfl
  subst he; rw [Z.toInt_ofInt] at hlt; omega

/-- `malloc(8)` keeps the ownership of the bytes already there. -/
theorem owns_malloc8 (st : FusedS) (y : raw_id) (a : Z) (aid : N) (n : Nat)
    (h : Equiv.Ops.MainEntryF4.Owns st.1 a aid n) : Equiv.Ops.MainEntryF4.Owns (malloc8St st y).1 a aid n := by
  intro i hi
  obtain ⟨mb, hb⟩ := h i hi
  exact ⟨mb, (read_malloc8_old st y _ (by rw [hb]; simp)).trans hb⟩


/-- A global read at a state whose global environment is `s`'s. -/
theorem evalTo_global_with (F : FTab) (t : Option dtyp) (g : raw_id) (σ : state) (s : FusedS) (v : dvalue)
    (h : RM.find g s.2.2 = some v) : EvalTo F t (EXP_Ident (ID_Global g)) (σ, s.2) v :=
  PutsStrF4.evalTo_global (s := (σ, s.2)) h

set_option maxRecDepth 100000 in
/-- **Mutation** (arm 3 `BadAddrObsPuts`; `mut_puts.ll`): on Vellvm's run, `%c = call i32 @puts(ptr @buf)`
is reached after the two `malloc(8)`s and `store ptr %p, ptr @buf, align 1`. `@buf`'s byte `0` is
`%p`'s pointer byte `0` (`k = 0`, an empty prefix), so the sink fires there at every `S` that holds
`%p`'s block, logged at its Vellvm base. -/
theorem mut_puts_reach_addrObs : ∃ F x aid, Reach6 mut_putsP F x ∧
    (∃ base, x.log aid = some (mLog base)) ∧ ∀ S : N → Prop, S aid → BadAddrObs S F x := by
  obtain ⟨hdf, hfind, hargs, -⟩ := mut_puts_facts
  obtain ⟨m1, m2, mS, mC, c, hcode, hm1, hm2⟩ := mut_puts_code
  obtain ⟨F, x, hR, hx, -, -, -, hO⟩ := reach6_main0_entry mut_putsP mut_putsM mut_putsDf
    mut_putsB0 modF4_mut_puts (by rw [lower_mut_puts]; decide +kernel)
    (by rw [lower_mut_puts]; decide +kernel) (by rw [lower_mut_puts]; decide +kernel)
    (by rw [lower_mut_puts]; decide +kernel)
    (by rw [lower_mut_puts, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold mut_putsDf mut_putsV; rfl) hargs hfind
  obtain ⟨hgm, hgi, hgs⟩ := bufG_facts
  obtain ⟨a, aidb, hgl, how, -⟩ := hO bufG hgm
  rw [hgi] at hgl
  rw [hgs] at how
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: storePB mS :: putsC mC :: c := by
    rw [hx, hcode]
  -- `%p = malloc(8)`, `%q = malloc(8)`
  have st1 := vstep6_malloc8 (lower mut_putsP) F x pId m1 hm1 _ hxc
  let x1 := mallocPos x pId (mallocI8 qId m2 :: storePB mS :: putsC mC :: c)
  have st2 := vstep6_malloc8 (lower mut_putsP) F x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (storePB mS :: putsC mC :: c)
  have hp2 : Maps.lookup pId (locals x2.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x.st, some [np8 x.st]))) := by
    rw [lookup_malloc8_ne _ _ _ Equiv.Whole.AASinkExamples.qId_ne_pId]; exact lookup_malloc8 _ _
  have hlog2 : x2.log (np8 x.st) = some (mLog (nk8 x.st)) := by
    have hne : np8 x.st ≠ np8 x1.st := Ne.symm (np8_malloc8 _ _)
    show (if np8 x.st = np8 x1.st then _ else (if np8 x.st = np8 x.st then _ else _)) = _
    simp only [hne, ↓reduceIte]
  have hg2 : Maps.lookup bufId (globals x2.st) = some (Equiv.Ops.vptr (a, some [aidb])) := hgl
  have how2 : Equiv.Ops.MainEntryF4.Owns x2.st.1 a aidb 16 := owns_malloc8 _ _ _ _ _ (owns_malloc8 _ _ _ _ _ how)
  -- `store ptr %p, ptr @buf, align 1`
  have hst := store_base_eq DTYPE_Pointer (DVALUE_Pointer (nk8 x.st, some [np8 x.st])) x2.st.1 a aidb
    (fun i hi => how2 i (by rw [ss_ptr] at hi; omega))
  have hrunS : RunsTo F (denote_instr (storePB mS) x2.top.va) x2.st ()
      (Equiv.Ops.VState.setMem x2.st.1 (Equiv.Ops.setRange (Equiv.Ops.memV x2.st.1) aidb a.toInt
        (baseBytes DTYPE_Pointer (DVALUE_Pointer (nk8 x.st, some [np8 x.st])))), x2.st.2) := storeG_step F 0 ptrT ptrT (EXP_Ident (ID_Local pId)) (EXP_Ident (ID_Global bufId)) [al1] mS
    x2.top.va x2.st _ (a, some [aidb]) _ hp2 hg2 (hal1 a aidb) hst
  have st3 := vstep6_instr (q := lower mut_putsP) x2.top _ (putsC mC :: c) x2.callers x2.st _
    x2.log x2.log rfl rfl hrunS rfl ⟨rfl, rfl⟩ rfl
  have hR3 := Reach6.steps hR (.step st1 (.step st2 (.step st3 (.refl _))))
  refine ⟨F, _, np8 x.st, hR3, ⟨nk8 x.st, hlog2⟩, fun S hS => ?_⟩
  obtain ⟨fv, hfv, hlk⟩ := PrefixLockRetResume.reach4_libTable (F6.reach4_of_reach6 hR3) _ hmemL
  let σ' := Equiv.Ops.VState.setMem x2.st.1 (Equiv.Ops.setRange
    (Equiv.Ops.memV x2.st.1) aidb a.toInt (baseBytes DTYPE_Pointer (DVALUE_Pointer (nk8 x.st, some [np8 x.st]))))
  have hf : EvalTo F none (EXP_Ident (ID_Global putsNm)) (σ', x2.st.2) fv :=
    evalTo_global_with F none putsNm σ' x2.st fv hfv
  have he : EvalTo F (some ptrT) (EXP_Ident (ID_Global bufId)) (σ', x2.st.2) (DVALUE_Base (DVALUE_Pointer (a, some [aidb]))) :=
    evalTo_global_with F (some ptrT) bufId σ' x2.st _ hg2
  have hrd := read_store_ptr x2.st.1 aidb a (nk8 x.st, some [np8 x.st]) 0 (by decide)
  refine .inr (.inr (.inl ⟨IId cId, DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global putsNm), ptrT,
    EXP_Ident (ID_Global bufId), [], [], [], mC, c, fv, (a, some [aidb]), 0, some aidb,
    (nk8 x.st, some [np8 x.st]), N.ofNat 0, nk8 x.st, np8 x.st, rfl, hf, hlk,
    he, fun j hj => absurd hj (Nat.not_lt_zero _), ?_, by simp [ptrOf, Equiv.Bridge.VPtr.aid?], hS⟩))
  exact hrd

end Equiv.Whole.AARelocSinkF6LoadPuts
