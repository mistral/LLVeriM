import Equiv.Whole.RunHypG7wLateF6

/-!
# `G7wLateRest` along the run of `g7w_memcpy.ll`, and `RunHypF6 g7wP` with no premise

`RunHypG7wLateF6.runHypF6_g7w_rest` proves `RunHypF6 g7wP` from `G7wLateRest` at every reached
position. `G7wLateRest` has three facts: `@gd`'s `Slot8` at `k = 5` and `k = 7`, and `%h`'s eight pointer
bytes at `k = 8`. This file proves them all, so `runHypF6_g7w` has no premise.

* **The table** `RestJ` extends `LateJ`. In the entry block it adds:
  * `GdA` for `k ≤ 7`: `@gd`'s global binding, an 8-byte range below `LBw` owned by its aid, no log
    entry for that aid, and the aid at most the provenance counter;
  * `GdB` for `6 ≤ k ≤ 7`: `@gd`'s bytes are one pointer's bytes, which the first `memcpy` writes;
  * `HOwn` at `k = 7`: `%h` is the `malloc`'s logged block, which owns its 8 bytes;
  * `HBytes` at `k = 8`: `%h`'s bytes are `@gd`'s pointer bytes, which the second `memcpy` writes.
* **The obligations** are `rest_entry`, `rest_instr`, `rest_lib` and `rest_jump`, closed by
  `reach6_tplN`:
  * `gd_entry` reads `@gd`'s slot from the initial globals (`genvBindsG_of_AInv`) and carries it over
    the varargs block.
  * `GdA` survives the two allocas because their keys are fresh (`gdA_alloca`).
  * The store of `%p` into `%s` cannot hit `@gd`, because two 8-byte ranges with different owners are
    disjoint (`disj8`).
  * `malloc_res` shows the `malloc` adds one fresh block whose aid is above `@gd`'s.
  * Both `memcpy`s run through `memcpy8_runsTo`, an 8-byte `llvm.memcpy` run lemma.
* **`Slot8`** comes from `GdA`: `x.log aid = none`, so `logG` falls back to `globalLogE`, which gives
  `@gd`'s base, size 8 and align 8 (`slot8_gd`).
-/

namespace Equiv.Whole.RunHypG7wLateRestF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.MemIntrReachedF6 Equiv.Whole.RunHypF6G7wStatic Equiv.Whole.RunHypG7wFactsF6
open Equiv.Whole.RunHypTplF6 Equiv.Whole.RunHypG7wReachF6 Equiv.Whole.RunHypG7wLateF6
open Equiv.Whole.RunHypTplF6G7w (g7wLayout le_of_drop_cons)
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId sId c8 nk8 np8 malloc8St bytes8)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE i1 memcpyS yId qId cpSt)
open Equiv.Whole.LdstReachedF6 (aId)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## Memory facts -/

/-- Two 8-byte ranges owned by two different allocation ids are disjoint. -/
theorem disj8 {M : @memory ParamsV} {a b : Z} {i j : N} (hne : i ≠ j)
    (ha : ∀ k : Nat, k < 8 → ∃ mb, read_byte_raw_mem M (Z.ofInt (a.toInt + k)) = some (mb, some i))
    (hb : ∀ k : Nat, k < 8 → ∃ mb, read_byte_raw_mem M (Z.ofInt (b.toInt + k)) = some (mb, some j)) :
    a.toInt + 8 ≤ b.toInt ∨ b.toInt + 8 ≤ a.toInt := by
  refine Classical.byContradiction fun hc => ?_
  rcases Int.le_total a.toInt b.toInt with h | h
  · obtain ⟨m1, h1⟩ := ha (b.toInt - a.toInt).toNat (by omega)
    obtain ⟨m2, h2⟩ := hb 0 (by omega)
    have e : a.toInt + ((b.toInt - a.toInt).toNat : Int) = b.toInt + ((0 : Nat) : Int) := by omega
    rw [e, h2] at h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    exact hne h1.2.symm
  · obtain ⟨m1, h1⟩ := hb (a.toInt - b.toInt).toNat (by omega)
    obtain ⟨m2, h2⟩ := ha 0 (by omega)
    have e : b.toInt + ((a.toInt - b.toInt).toNat : Int) = a.toInt + ((0 : Nat) : Int) := by omega
    rw [e, h2] at h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    exact hne h1.2

/-- A present byte is below Vellvm's next key. -/
theorem lt_nk {M : @memory ParamsV} {z : Z} {o} (h : read_byte_raw_mem M z = some o) (al : N) :
    z.toInt < (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment M al).toInt :=
  Equiv.Sim.VMainF1.lt_next_key M al z (by show read_byte_raw_mem M z ≠ none; rw [h]; simp)

set_option maxRecDepth 10000 in
theorem len8 : (Vellvm.Numeric.Integers.unsigned 64 (Vellvm.Semantics.VellvmIntegers.repr
    (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))))).toInt.toNat = 8 := by
  decide +kernel

/-- **`llvm.memcpy(d, s, 8, false)`** between two disjoint 8-byte ranges, each owned by its
allocation, runs to `cpSt`: the 8 source bytes written at the destination. The arguments are read
by `atomVal4` (globals as well as locals). -/
theorem memcpy8_runsTo (F : FTab) (n : int_ast) (args : List ((dtyp × exp dtyp) × List param_attr))
    (md : List (metadata dtyp)) (hmd : metadata_range md = none) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (st : FusedS) (da sa : Z) (daid said : N)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
      some ([DVALUE_Pointer (da, some [daid]), DVALUE_Pointer (sa, some [said]),
        DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
          (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8)))),
        DVALUE_I 1 Vellvm.Semantics.VellvmIntegers.zero].map .DVALUE_Base))
    (hl : args.length = 4)
    (hsrc : ∀ i : Nat, i < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV st.1) (Z.ofInt (sa.toInt + i)) = some (mb, some said))
    (hdst : ∀ i : Nat, i < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV st.1) (Z.ofInt (da.toInt + i)) = some (mb, some daid))
    (hdis : da.toInt + 8 ≤ sa.toInt ∨ sa.toInt + 8 ≤ da.toInt) :
    ∃ vbs : List Vellvm.Semantics.MemoryBytes.memory_byte, ∃ hl : vbs.length = 8,
      (∀ (i : Nat) (h : i < 8), read_byte_raw_mem (Equiv.Ops.memV st.1) (Z.ofInt (sa.toInt + i)) =
        some (vbs[i]'(hl ▸ h), some said)) ∧
      RunsTo F (denote_instr ((IVoid n, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name memcpyS)))
        args [] []), md) va) st () (cpSt st da daid vbs) := by
  have h8 : (N.ofNat 8).toNat = 8 := rfl
  obtain ⟨vbs, hlv, hv, hr⟩ := Equiv.Ops.runMemE_read_bytes st.1 sa said (N.ofNat 8) (by rw [h8]; exact hsrc)
  have hlv' : vbs.length = 8 := hlv
  refine ⟨vbs, hlv', hv, ?_⟩
  have hmem : Equiv.Ops.runMemE (Equiv.Sim.MemIntrSite.memHandler .Intr_memcpy
      [DVALUE_Pointer (da, some [daid]), DVALUE_Pointer (sa, some [said]),
        DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
          (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8)))),
        DVALUE_I 1 Vellvm.Semantics.VellvmIntegers.zero]) st.1 =
      .raise_ret ((cpSt st da daid vbs).1, ()) := by
    show Equiv.Ops.runMemE (handle_memcpy _) st.1 = _
    rw [(Equiv.Ops.runMemE_memcpy st.1 da sa _ _ 64 _ 1 _ 8 len8.symm).1 (.inr (by omega)),
      Equiv.Ops.runMemE_bind, hr]
    show Equiv.Ops.runMemE (write_bytes (da, some [daid]) vbs) st.1 = _
    rw [Equiv.Ops.runMemE_write_bytes st.1 da daid vbs (by rw [hlv']; exact hdst)]
  intro T O r _ k
  exact Equiv.Sim.MemIntrSim4.VRun_memIntr4 r n _ memcpyS args [] md va .Intr_memcpy
    Equiv.Whole.F6PtrMixRun.memcpy_lookup (.inl rfl) hpa rfl rfl hmd k st _ (by rw [hl]; rfl) hdvs _ () hmem

theorem ss_ptr8' : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT).toNat = 8 := by
  decide +kernel

/-! ## The arguments of the two `memcpy`s -/

/-- The arguments of `call void @llvm.memcpy.p0.p0.i64(ptr %h, ptr @gd, i64 8, i1 false)`. -/
abbrev cp2Args : List ((dtyp × exp dtyp) × List param_attr) :=
  [((ptrT, locE hId), []), ((ptrT, EXP_Ident (ID_Global gdId)), []), ((i64, c8), []),
    ((i1, EXP_Bool false), [])]

theorem cpArgsW_vals (st : FusedS) (a as : Z) (gaid said : N)
    (h1 : Maps.lookup gdId (globals st) = some (DVALUE_Base (DVALUE_Pointer (a, some [gaid]))))
    (h2 : Maps.lookup sId (locals st) = some (DVALUE_Base (DVALUE_Pointer (as, some [said])))) :
    cpArgsW.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
      some ([DVALUE_Pointer (a, some [gaid]), DVALUE_Pointer (as, some [said]),
        DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
          (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8)))),
        DVALUE_I 1 Vellvm.Semantics.VellvmIntegers.zero].map .DVALUE_Base) := by
  simp only [List.mapM_cons, List.mapM_nil, Equiv.Sim.LocalsLive4.atomVal4, h1]
  rw [show Equiv.Sim.InstrF3.atomVal3 (locals st) (some ptrT) (EXP_Ident (ID_Local sId)) =
    Maps.lookup sId (locals st) from rfl, h2]
  rfl

theorem cp2Args_vals (st : FusedS) (a ha : Z) (gaid haid : N)
    (h1 : Maps.lookup gdId (globals st) = some (DVALUE_Base (DVALUE_Pointer (a, some [gaid]))))
    (h2 : Maps.lookup hId (locals st) = some (DVALUE_Base (DVALUE_Pointer (ha, some [haid])))) :
    cp2Args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
      some ([DVALUE_Pointer (ha, some [haid]), DVALUE_Pointer (a, some [gaid]),
        DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
          (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8)))),
        DVALUE_I 1 Vellvm.Semantics.VellvmIntegers.zero].map .DVALUE_Base) := by
  simp only [List.mapM_cons, List.mapM_nil, Equiv.Sim.LocalsLive4.atomVal4, h1]
  rw [show Equiv.Sim.InstrF3.atomVal3 (locals st) (some ptrT) (EXP_Ident (ID_Local hId)) =
    Maps.lookup hId (locals st) from rfl, h2]
  rfl

/-! ## The table -/

/-- **`@gd`'s slot**: `@gd` is bound to `(a, some [aid])`, in `(0, lowBound)`, its 8 bytes owned by
`aid`, which is no logged allocation and not above the provenance counter. -/
def GdA (st : FusedS) (log : N → Option LogE) (a : Z) (aid : N) : Prop :=
  Maps.lookup gdId (globals st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
  0 < a.toInt ∧ a.toInt + 8 ≤ (LBw : Nat) ∧
  (∀ i : Nat, i < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV st.1) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) ∧
  log aid = none ∧ aid.toNat ≤ st.1.state_provenance.toNat

/-- `@gd`'s 8 bytes are one pointer's bytes in order (after the first `memcpy`). -/
def GdB (st : FusedS) (a : Z) (aid : N) : Prop :=
  ∃ P, ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV st.1) (Z.ofInt (a.toInt + j)) =
    some (BYTE_Pointer P (N.ofNat j), some aid)

/-- `%h` is the `malloc`'s block: a logged allocation owning its 8 bytes. -/
def HOwn (x : VPos) : Prop :=
  ∃ ha haid, Maps.lookup hId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (ha, some [haid]))) ∧
    x.log haid ≠ none ∧
    ∀ j : Nat, j < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (ha.toInt + j)) = some (mb, some haid)

/-- `%h`'s 8 bytes are one pointer's bytes in order (after the second `memcpy`). -/
def HBytes (x : VPos) : Prop :=
  ∃ ha haid P, Maps.lookup hId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (ha, some [haid]))) ∧
    ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (ha.toInt + j)) =
      some (BYTE_Pointer P (N.ofNat j), some haid)

/-- **The table**: `LateJ`, and in the entry block `@gd`'s slot up to `k = 7` (its bytes `%s`'s from
`k = 6`), `%h`'s block at `k = 7` and `%h`'s bytes at `k = 8`. -/
def RestJ (b : block dtyp) (k : Nat) (x : VPos) : Prop :=
  LateJ b k x ∧ (b = g7wB0 → (k ≤ 7 → ∃ a aid, GdA x.st x.log a aid ∧ (6 ≤ k → GdB x.st a aid)) ∧
    (k = 7 → HOwn x) ∧ (k = 8 → HBytes x))

/-! ## `@gd`'s slot across the steps -/

section steps
open Equiv.Whole.RunHypF3Reach (RunsTo.det)
open Equiv.Whole.F6PtrMixRun (allocSt nkS npS read_allocSt_out read_setRange_in read_setRange_out baseBytes_ptr_get
  baseBytes_ptr_len)
open Equiv.Whole.F6Mutations (baseBytes ss_ptr hal8 ptrtoint_local_step inttoptr_step)
open Equiv.Whole.F6RunHypInst (alloca_res store_res)

theorem gdA_alloca {F : FTab} {id : raw_id} {t : dtyp} {anns : List (annotation dtyp)} {md : List (metadata dtyp)}
    {al : N} {s : FusedS} {log log' : N → Option LogE} {a : Z} {aid : N}
    (hla : logAfter F ((IId id, INSTR_Alloca t anns), md) s (allocSt s id t al) log log')
    (h : GdA s log a aid) : GdA (allocSt s id t al) log' a aid := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨n, v, base, aid', -, hlv, hpo, hlog⟩ := hla
  have e : Maps.lookup id (locals (allocSt s id t al)) = some _ := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  rw [e] at hlv; cases hlv
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpo
  obtain ⟨rfl, rfl⟩ := hpo
  have hp : s.1.state_provenance.toNat <
      (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance).toNat :=
    Equiv.Ops.next_provenance_toNat_gt s.1.state_provenance
  refine ⟨h1, h2, h3, fun i hi => ?_, ?_, ?_⟩
  · obtain ⟨mb, hb⟩ := h4 i hi
    exact ⟨mb, by rw [read_allocSt_out s id t al _ (lt_nk hb _)]; exact hb⟩
  · have hne : aid ≠ Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance := by
      intro e; subst e; omega
    rw [hlog]; simp only [hne, ↓reduceIte]; exact h5
  · show aid.toNat ≤ (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance).toNat; omega

theorem gdA_setRange {s : FusedS} {log : N → Option LogE} {a : Z} {aid : N} (aid' : N) (b : Z)
    (bs : List Vellvm.Semantics.MemoryBytes.memory_byte)
    (hd : b.toInt + bs.length ≤ a.toInt ∨ a.toInt + 8 ≤ b.toInt) (h : GdA s log a aid) :
    GdA (Equiv.Ops.VState.setMem s.1 (Equiv.Ops.setRange (Equiv.Ops.memV s.1) aid' b.toInt bs), s.2) log a aid := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, fun i hi => ?_, h5, h6⟩
  obtain ⟨mb, hb⟩ := h4 i hi
  exact ⟨mb, by rw [read_setRange_out s.1 aid' b bs _ (by rw [Z.toInt_ofInt]; omega)]; exact hb⟩

theorem gdB_setRange {s : FusedS} {a : Z} {aid : N} (aid' : N) (b : Z)
    (bs : List Vellvm.Semantics.MemoryBytes.memory_byte)
    (hd : b.toInt + bs.length ≤ a.toInt ∨ a.toInt + 8 ≤ b.toInt) (h : GdB s a aid) :
    GdB (Equiv.Ops.VState.setMem s.1 (Equiv.Ops.setRange (Equiv.Ops.memV s.1) aid' b.toInt bs), s.2) a aid := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P, fun j hj => by rw [read_setRange_out s.1 aid' b bs _ (by rw [Z.toInt_ofInt]; omega)]; exact hP j hj⟩

end steps

/-! ## The entry: `@gd`'s slot from the global environment -/

set_option maxRecDepth 100000 in
/-- **`@gd`'s slot at `@main`'s entry**: `interpreter_main_entry_runs6`'s allocation table `AInv` binds
`@gd` to a positive address whose 8 bytes its id owns, below `lowBound` (`EntryPin4.bounds`); the
varargs block keeps the owners (`F6Mutations.ownPres_va`) and `AidBound` (`aidBound_va`), and the
entry log is empty. -/
theorem gd_entry (F : FTab) (fv : dvalue) (a : List (dtyp × dvalue)) (s0 : FusedS) (x0 : VPos)
    (he : VMainEntry (lower g7wP) F fv a s0 x0) (hP : GlueF4.PinF4 (lower g7wP) F s0 a) :
    ∃ ga gaid, GdA x0.st x0.log ga gaid := by
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 g7wP inF6_g7w
  have hnd := Equiv.Whole.EntryF6.nodup_of_F6 inF6_g7w
  have hal := Equiv.Whole.EntryF6PtrLeaves.alias_of_F6 inF6_g7w
  have hv : ∀ g ∈ (lower g7wP).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Whole.EntryF6PtrA.dtyp_eqb_void_of_memTyD6
      (Equiv.Whole.EntryF6PtrLow.globalOkD6 g7wP inF6_g7w g hg).2
  have hgi := Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 inF6_g7w corrP_g7w
  have hni := Equiv.Whole.HniFX.hni_of_F6 g7wP inF6_g7w
  have hmain : g7wDf ∈ (lower g7wP).m_definitions := by
    rw [lower_g7w, g7w_facts.1]; exact List.mem_singleton_self _
  obtain ⟨F1, fv1, a1, s0', -, -, -, -, -, -, -, -, -, -, -, -, hA, s1, ra, rb⟩ :=
    Equiv.Whole.EntryF6VEntry.interpreter_main_entry_runs6 (link_all [g7wP] []) (lower g7wP) g7wDf rfl
      hba hnd hni hal hv hgi hmain (by rw [Equiv.Sim.VMainF1.main_str]; unfold g7wDf g7wV; rfl)
  have hV' : Equiv.Ops.MemInvInitF4.VPre (lower g7wP) s0' := ⟨s1, a1, ra, rb⟩
  obtain rfl := GlueF4.vpre_det hV' hP.1
  have hK := (Equiv.Whole.EntryF6VEntryPin.entryPin4_F6 hnd hal hv hgi hba hP.1).bounds.1
  obtain ⟨g0, hglob, hty, -⟩ := RunHypG7wAddrF6.g7w_glob
  have hid : g0.g_ident = gdId := by
    have e : (lower g7wP).m_globals = [g0] := hglob
    rw [lower_g7w] at e
    have e2 := congrArg (fun l => (l.head? ).map global.g_ident) e
    simp only [List.head?_cons, Option.map_some] at e2
    exact (Option.some.inj e2).symm.trans rfl
  have hm : (g0.g_ident, g0.g_typ) ∈ Equiv.Ops.MainEntryF4.declTab ((lower g7wP).m_declarations ++
      (lower g7wP).m_definitions.map df_prototype) ++ Equiv.Ops.MainEntryF4.globTab (lower g7wP).m_globals := by
    apply List.mem_append_right
    rw [hglob]; exact List.mem_singleton_self _
  obtain ⟨ga, gaid, hl, hpos, -, hle, how⟩ := hA.2.2.1 _ hm
  simp only at hl hle how
  rw [hid] at hl
  rw [hty, ss_ptr8'] at how
  have hAB := hA.2.1
  -- the varargs block
  have hargs := g7w_facts.2.2.1
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, -, -, hb, hcomb, hVa, hVs, rfl⟩ := he
  rw [lower_g7w, g7w_facts.1] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm
  have ha' := hP.2.2.2
  subst ha'
  have e : combine_lists_varargs (df_args g7wDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [e] at hcomb; cases hcomb
  obtain ⟨hkeep, -⟩ := Equiv.Whole.F6Mutations.ownPres_va _ hVa hVs
  have hAB2 := Equiv.Whole.F6CoverageCexRun.aidBound_va _ hAB hVa hVs
  have hown : ∀ i : Nat, i < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ2) (Z.ofInt (ga.toInt + i)) =
      some (mb, some gaid) := by
    intro i hi
    obtain ⟨mb, h⟩ := how i hi
    have := hkeep _ _ h
    cases h2 : read_byte_raw_mem (Equiv.Ops.memV σ2) (Z.ofInt (ga.toInt + i)) with
    | none => rw [h2] at this; cases this
    | some q =>
      rw [h2] at this
      obtain ⟨q1, q2⟩ := q
      simp only [Option.map_some, Option.some.injEq] at this
      subst this
      exact ⟨q1, rfl⟩
  obtain ⟨mb7, h7⟩ := how 7 (by omega)
  have hlt := (hK _ _ h7).2
  simp only [Z.toInt_ofInt] at hlt
  obtain ⟨mb0, h0⟩ := hown 0 (by omega)
  refine ⟨ga, gaid, hl, hpos, by omega, hown, rfl, hAB2 _ _ _ h0⟩

/-! ## The template's obligations -/

section obl
open Equiv.Whole.RunHypF3Reach (RunsTo.det)
open Equiv.Whole.F6PtrMixRun (allocSt nkS npS read_allocSt_out read_setRange_in read_setRange_out baseBytes_ptr_get
  baseBytes_ptr_len)
open Equiv.Whole.F6Mutations (baseBytes ss_ptr hal8 ptrtoint_local_step inttoptr_step)
open Equiv.Whole.F6RunHypInst (alloca_res store_res)

theorem rest_entry : TplEntry g7wLayout RestJ := fun F fv a s0 x0 he ha hP =>
  ⟨late_entry F fv a s0 x0 he ha hP, fun _ => by
    obtain ⟨ga, gaid, hG⟩ := gd_entry F fv a s0 x0 he hP
    exact ⟨fun _ => ⟨ga, gaid, hG, fun h => absurd h (by omega)⟩, fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩⟩

set_option maxRecDepth 10000 in
theorem rest_instr : TplInstrN g7wLayout RestJ := by
  intro F b k x i c s' log' hb hcs hc hd hnc hI hr hla hg
  refine ⟨late_instr F b k x i c s' log' hb hcs hc hd hnc hI.1 hr hla hg, fun hb0 => ?_⟩
  subst hb0
  obtain ⟨⟨⟨-, hW⟩, -⟩, hE⟩ := hI
  have hE := hE rfl
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hblk⟩ := g7w_code
  rw [hblk] at hd
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨ga, gaid, hG, -⟩ := hE.1 (by omega)
    have hs := alloca_res (al := 4) rfl rfl rfl hr
    subst hs
    exact ⟨fun _ => ⟨ga, gaid, gdA_alloca hla hG, fun h => absurd h (by omega)⟩, fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨ga, gaid, hG, -⟩ := hE.1 (by omega)
    have hs := alloca_res (al := 8) rfl rfl rfl hr
    subst hs
    exact ⟨fun _ => ⟨ga, gaid, gdA_alloca hla hG, fun h => absurd h (by omega)⟩, fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨ga, gaid, hG, -⟩ := hE.1 (by omega)
    have hl : log' = x.log := hla
    obtain ⟨a, ha⟩ := (hW rfl (by omega)).2.1 (by omega)
    obtain ⟨iv, r⟩ := ptrtoint_local_step F xId aId _ x.top.va x.st a ha
    have hs := (RunsTo.det hr r).2
    subst hs; subst hl
    exact ⟨fun _ => ⟨ga, gaid, hG, fun h => absurd h (by omega)⟩, fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨ga, gaid, hG, -⟩ := hE.1 (by omega)
    have hl : log' = x.log := hla
    obtain ⟨as, aid, -, hx⟩ := (hW rfl (by omega)).2.2 (by omega)
    obtain ⟨iv, hx, -⟩ := hx (Nat.le_refl _)
    have hs := (RunsTo.det hr (inttoptr_step F pId (locE xId) _ x.top.va x.st iv hx)).2
    subst hs; subst hl
    exact ⟨fun _ => ⟨ga, gaid, hG, fun h => absurd h (by omega)⟩, fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨ga, gaid, hG, -⟩ := hE.1 (by omega)
    have hl : log' = x.log := hla
    obtain ⟨as, said, ⟨hls, hdv, -, -, hown, hlg⟩, hx⟩ := (hW rfl (by omega)).2.2 (by omega)
    obtain ⟨iv, -, hpl, -⟩ := hx (by omega)
    have hpl := hpl (Nat.le_refl _)
    have hs := store_res (dtb := DTYPE_Pointer) (ve := locE pId) hpl hls (hal8 as said hdv)
      (fun j hj => hown j (by rw [ss_ptr] at hj; exact hj)) hr
    have hne : said ≠ gaid := by intro e; subst e; rw [hG.2.2.2.2.1] at hlg; cases hlg
    have hdis := disj8 hne hown hG.2.2.2.1
    subst hs; subst hl
    exact ⟨fun _ => ⟨ga, gaid, gdA_setRange said as _ (by rw [baseBytes_ptr_len]; omega) hG,
      fun h => absurd h (by omega)⟩, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  all_goals first
    | exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    | (simp only [List.drop, List.cons.injEq] at hd
       obtain ⟨rfl, -⟩ := hd
       simp [isCall] at hnc)

set_option maxRecDepth 10000 in
/-- **The `malloc` step's state and log** (as `malloc_hslot`). -/
theorem malloc_res {F : FTab} {m : List (metadata dtyp)} {x : VPos} {s' : FusedS} {log' : N → Option LogE}
    (hmd : metadata_range m = none)
    (hr : RunsTo F (denote_instr (mallocI, m) x.top.va) x.st () s')
    (hla : GlueF4.logAfterLib F (mallocI, m) x.st s' x.log log') :
    s' = malloc8St x.st hId ∧ ∃ le, log' = fun a => if a = np8 x.st then some le else x.log a := by
  have hs := (RunsTo.det hr (Equiv.Whole.F6Mutations.malloc8_step F hId m hmd x.top.va x.st)).2
  subst hs
  have hM : GlueF4.isMallocExp mallocE = true := by decide +kernel
  unfold GlueF4.logAfterLib at hla
  simp only at hla
  simp only [hM, ↓reduceIte] at hla
  obtain ⟨v, vb, w, base, aid, -, -, hw, hpo, hlog⟩ := hla
  have hlk : Maps.lookup hId (locals (malloc8St x.st hId)) =
      some (DVALUE_Base (DVALUE_Pointer (nk8 x.st, some [np8 x.st]))) :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  rw [hlk] at hw; cases hw
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpo
  obtain ⟨rfl, rfl⟩ := hpo
  exact ⟨rfl, _, hlog⟩

set_option maxRecDepth 10000 in
theorem rest_lib : TplLib g7wLayout RestJ := by
  intro F b k x i c n s' log' hb hcs hc hd hI hn hr hla hg
  refine ⟨late_lib F b k x i c n s' log' hb hcs hc hd hI.1 hn hr hla hg, fun hb0 => ?_⟩
  subst hb0
  have hmd : metadata_range i.2 = none := g7w_md i (List.mem_of_mem_drop (by rw [hd]; exact List.mem_cons_self))
  obtain ⟨⟨⟨-, hW⟩, -⟩, hE⟩ := hI
  have hE := hE rfl
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hblk⟩ := g7w_code
  rw [hblk] at hd
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first
    | exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    | (simp only [List.drop, List.cons.injEq] at hd
       obtain ⟨rfl, -⟩ := hd
       simp [GlueF4.libIntr?] at hn
       done)
    | skip
  · -- k = 5: `memcpy(@gd, %s, 8)`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    have hl : log' = x.log := hla
    obtain ⟨ga, gaid, hG, -⟩ := hE.1 (by omega)
    obtain ⟨as, said, ⟨hls, -, -, -, hown, hlg⟩, hx⟩ := (hW rfl (Nat.le_refl _)).2.2 (by omega)
    obtain ⟨iv, -, -, hby⟩ := hx (by omega)
    have hby := hby (Nat.le_refl _)
    have hne : gaid ≠ said := by intro e; subst e; rw [hG.2.2.2.2.1] at hlg; cases hlg
    have hdis := disj8 hne hG.2.2.2.1 hown
    obtain ⟨vbs, hlv, hv, hrun⟩ := memcpy8_runsTo F 1 cpArgsW m6 hmd x.top.va x.st ga as gaid said rfl
      (cpArgsW_vals x.st ga as gaid said hG.1 hls) rfl hown hG.2.2.2.1 hdis
    have hs := (RunsTo.det hr hrun).2
    subst hs; subst hl
    refine ⟨fun _ => ⟨ga, gaid, ⟨hG.1, hG.2.1, hG.2.2.1,
      fun j hj => ⟨_, read_setRange_in x.st.1 gaid ga vbs j (by omega)⟩, hG.2.2.2.2.1, hG.2.2.2.2.2⟩,
      fun _ => ⟨(dvalue_base_int_unsigned (DVALUE_I 64 iv), none), fun j hj => ?_⟩⟩, fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
    rw [read_setRange_in x.st.1 gaid ga vbs j (by omega)]
    have := (hv j hj).symm.trans (hby j hj)
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    rw [this.1]
  · -- k = 6: the `malloc`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨ga, gaid, hG, hB⟩ := hE.1 (by omega)
    have hB := hB (by omega)
    obtain ⟨hs, le, hl⟩ := malloc_res hmd hr hla
    subst hs; subst hl
    have hp : x.st.1.state_provenance.toNat < (np8 x.st).toNat :=
      Equiv.Ops.next_provenance_toNat_gt x.st.1.state_provenance
    have hne : gaid ≠ np8 x.st := by intro e; have := hG.2.2.2.2.2; rw [e] at this; omega
    refine ⟨fun _ => ⟨ga, gaid, ⟨hG.1, hG.2.1, hG.2.2.1, fun j hj => ?_, ?_, ?_⟩, fun _ => ?_⟩, fun _ => ?_,
      fun h => absurd h (by omega)⟩
    · obtain ⟨mb, h⟩ := hG.2.2.2.1 j hj
      exact ⟨mb, Equiv.Whole.FnF4AggI64RunHypMem7813.read_malloc8_old x.st hId _ _ h⟩
    · show (if gaid = np8 x.st then some le else x.log gaid) = none
      simp only [hne, ↓reduceIte]; exact hG.2.2.2.2.1
    · show gaid.toNat ≤ (np8 x.st).toNat; have := hG.2.2.2.2.2; omega
    · obtain ⟨P, hP⟩ := hB
      exact ⟨P, fun j hj => Equiv.Whole.FnF4AggI64RunHypMem7813.read_malloc8_old x.st hId _ _ (hP j hj)⟩
    · refine ⟨nk8 x.st, np8 x.st, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, by simp, fun j hj => ⟨_,
        Equiv.Bridge.read_allocHeap_in { x.st.1 with state_provenance := np8 x.st } (np8 x.st) (nk8 x.st) bytes8 j
          (by rw [Equiv.Whole.F6Mutations.bytes8_len]; omega)⟩⟩
  · -- k = 7: `memcpy(%h, @gd, 8)`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    have hl : log' = x.log := hla
    obtain ⟨ga, gaid, hG, hB⟩ := hE.1 (by omega)
    obtain ⟨P, hP⟩ := hB (by omega)
    obtain ⟨ha, haid, hlh, hlog, hown⟩ := hE.2.1 rfl
    have hne : haid ≠ gaid := by intro e; subst e; exact hlog hG.2.2.2.2.1
    have hdis := disj8 hne hown hG.2.2.2.1
    obtain ⟨vbs, hlv, hv, hrun⟩ := memcpy8_runsTo F 2 cp2Args m8 hmd x.top.va x.st ha ga haid gaid rfl
      (cp2Args_vals x.st ga ha gaid haid hG.1 hlh) rfl (fun j hj => ⟨_, hP j hj⟩) hown hdis
    have hs := (RunsTo.det hr hrun).2
    subst hs; subst hl
    refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => ⟨ha, haid, P, hlh, fun j hj => ?_⟩⟩
    rw [read_setRange_in x.st.1 haid ha vbs j (by omega)]
    have := (hv j hj).symm.trans (hP j hj)
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    rw [this.1]

set_option maxRecDepth 10000 in
theorem rest_jump : TplJump g7wLayout RestJ := by
  intro F b k x tgt b' s' s'' hb hcs hc hd hterm hbm hI ht hfind hp hg
  obtain ⟨hb', hJ⟩ := late_jump F b k x tgt b' s' s'' hb hcs hc hd hterm hbm hI.1 ht hfind hp hg
  refine ⟨hb', hJ, fun hb0 => ?_⟩
  exfalso
  have hid : b'.blk_id = tgt := by
    rw [Equiv.Whole.CallGlue.findBlock_ocfg_map] at hfind
    have := List.find?_some hfind
    simpa using this
  have hb : b ∈ [g7wB0, g7wB1, g7wB2] := hb
  obtain ⟨⟨i1, t1, e1, md1, hr1⟩, ⟨i2, t2, e2, md2, hr2⟩, hok, hsucc⟩ := g7w_terms
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hs := F6Typing.jump_succ (gl := []) hok ht
    subst hb0
    exact hsucc _ hs hid.symm
  · rw [hr1] at ht; exact Equiv.Whole.RunHypF3Reach.ret_term_not_jump _ _ _ _ _ _ _ ht
  · rw [hr2] at ht; exact Equiv.Whole.RunHypF3Reach.ret_term_not_jump _ _ _ _ _ _ _ ht

end obl

/-- **Every reached position of `g7w_memcpy.ll` satisfies the table.** -/
theorem reach_g7w_rest : ∀ F x, Reach6 g7wP F x → TInv g7wLayout RestJ x :=
  reach6_tplN g7wLayout RestJ rest_entry rest_instr rest_lib rest_jump

/-! ## `G7wLateRest` and `RunHypF6 g7wP` -/

theorem g7w_glob_gd : ∃ g0, (lower g7wP).m_globals = [g0] ∧ g0.g_ident = gdId ∧ g0.g_typ = ptrT := by
  rw [lower_g7w]; exact ⟨_, rfl, rfl, rfl⟩

theorem declAlign_ptr_nil : (declAlign ptrT []).toNat = 8 := by decide +kernel

/-- **`@gd`'s `Slot8`**: its log entry is `globalLogE`'s (`x.log` has none), of size 8 and align 8. -/
theorem slot8_gd {x : VPos} {a : Z} {aid : N} (h : GdA x.st x.log a aid) : Slot8 x a aid := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  have hlb := lowBound_g7w_lt
  obtain ⟨mb, hb⟩ := h4 0 (by omega)
  obtain ⟨g0, hglob, hid, hty⟩ := g7w_glob_gd
  refine ⟨by omega, by omega, ⟨_, mb, hb⟩, ⟨a, Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT,
    declAlign ptrT []⟩, ?_, rfl, by rw [ss_ptr8']; exact Nat.le_refl _,
    by rw [declAlign_ptr_nil]; exact Nat.dvd_refl _⟩
  unfold GlueF4.logG GlueF4.globalLogE
  rw [h5, hglob]
  simp only [List.findSome?_cons, List.findSome?_nil, Option.none_or, hid]
  rw [show Maps.lookup gdId (globals x.st) = _ from h1]
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, ↓reduceIte, hty]

set_option maxRecDepth 10000 in
/-- **`G7wLateRest` from the table.** -/
theorem g7wLateRest_of_tinv {x : VPos} (hx : TInv g7wLayout RestJ x) : G7wLateRest x := by
  obtain ⟨-, -, b, hb, k', -, hcode', hI⟩ := hx
  intro k hk
  have hl := RunHypG7wLateF6.g7w_len
  have hlen : (g7wB0.blk_code.drop k).length = 11 - k := by rw [List.length_drop, hl]
  have hb : b ∈ [g7wB0, g7wB1, g7wB2] := hb
  obtain ⟨-, hc1, hc2⟩ := g7w_blks
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hlen' : (g7wB0.blk_code.drop k').length = 11 - k' := by rw [List.length_drop, hl]
    have hkk : k ≤ 8 → k' = k := by
      intro h8
      have e : (g7wB0.blk_code.drop k).length = (g7wB0.blk_code.drop k').length := by rw [← hk, ← hcode']
      rw [hlen, hlen'] at e
      omega
    obtain ⟨-, hE⟩ := hI
    have hE := hE rfl
    refine ⟨fun h57 => ?_, fun h8 => ?_⟩
    · have := hkk (by omega); subst this
      obtain ⟨a, aid, hG, -⟩ := hE.1 (by omega)
      exact ⟨a, aid, hG.1, slot8_gd hG⟩
    · have := hkk (by omega); subst this
      obtain ⟨ha, haid, P, hlh, hby⟩ := hE.2.2 h8
      exact ⟨ha, haid, P, some haid, hlh, hby⟩
  · rw [hcode', List.drop_eq_nil_of_le (by rw [hc1]; exact Nat.zero_le _)] at hk
    have := congrArg List.length hk
    rw [hlen] at this; simp at this
    exact ⟨fun h => (by omega : False).elim, fun h => (by omega : False).elim⟩
  · rw [hcode', List.drop_eq_nil_of_le (by rw [hc2]; exact Nat.zero_le _)] at hk
    have := congrArg List.length hk
    rw [hlen] at this; simp at this
    exact ⟨fun h => (by omega : False).elim, fun h => (by omega : False).elim⟩

/-- **`G7wLateRest` at every reached position.** -/
theorem g7wLateRest_reach : ∀ F x, Reach6 g7wP F x → G7wLateRest x :=
  fun F x h => g7wLateRest_of_tinv (reach_g7w_rest F x h)

/-- **`RunHypF6 g7wP`, with no premise.** -/
theorem runHypF6_g7w : RunHypF6 g7wP :=
  runHypF6_g7w_rest g7wLateRest_reach

end Equiv.Whole.RunHypG7wLateRestF6
