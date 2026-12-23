import Equiv.Whole.AARelocObsLogged
import Equiv.Whole.LocalsInLogGExamples
import Equiv.Whole.AASinkExamples
import Equiv.Whole.PutsByteOwnerF6Examples

/-!
# rule 6 for "the observed id is logged"

`AARelocObsLogged`'s per-head lemmas conclude `∃ le, x.log aid = some le` for the id of a pointer a
head observes, from the guard `LogClosedAt q x` and `RNotGlobal q R x`. Each premise is shown to be
needed, at positions given by their locals, log, globals and memory (the style of
`LocalsInLogGExamples`):

* **Instances** (`freeObs_logged_inst`, `opd_logG_inst`, `putsObs_logged_inst`): a free head, a
  `ptrtoint` head and a scanned pointer byte, with logged ids and no globals. The guard holds
  (`logClosedAt_none`) and the conclusion follows.
* **Mutation: a dangling pointer** (`freeObs_unlogged_not_closed`, `putsObs_unlogged_not_closed`): a
  freed local or a scanned byte (in a logged block) holds an id that is neither logged nor a
  global's. `RNotGlobal` holds and the conclusion fails, so the guard fails: it is what excludes the
  dangling id.
* **Mutation: a global's id** (`freeObs_global_not_RNotGlobal`): a freed local holds the id of the
  module's only global, which Vellvm never logs. The guard holds through the globals' overlay
  (`LocalsInLogGExamples.localsInLogG_global`) and the conclusion fails, so `RNotGlobal` fails: it
  cannot be dropped.
* **Mutation: the scanned byte's owner** (`putsObs_unowned_closed`): a pointer byte in a block that
  is neither logged nor a global's, holding an unlogged id. The guard holds (`MemInLogG` asks
  nothing of an unlogged block) and the conclusion fails. This is why `putsObs_logged` takes `hown`
  and `PutsByteOwned` (the lemma `putsByteOwned_of_single`) carries it.
* **Mutation: the wildcard owner** (`hown_needed_wild`, why `PutsScanOk`/`RelocLinkPuts` take
  `hown`): on `PutsByteOwnerF6Examples.stOwn none`, the scanned byte at `8` has owner
  `none`. Vellvm's `access_allowed` lets `(8, some [5])` read it, so the `i8` load runs (`hk` holds),
  while `hown` fails and `strByteLoad_owner`'s disjunction is at its `none` side. Without `hown`,
  `putsByte_owned_single` would have to conclude `∃ a0, none = some a0`.

All proofs use the three standard axioms.
-/

namespace Equiv.Whole.AARelocObsLoggedExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.AALogClosed (LogClosedAt)
open Equiv.Whole.AARelocObsLogged

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- The guard with no excluded local. -/
theorem logClosedAt_none {q : mcfg dtyp} {x : VPos} (hLG : Equiv.Whole.RelF4.LocalsInLogG q x none)
    (hMIL : Equiv.Whole.GlueF4.MemInLogG q x) : LogClosedAt q x :=
  ⟨none, (fun _ hy => nomatch hy), hLG, hMIL⟩

/-- With no globals, `RNotGlobal` holds at every set. -/
theorem rNotGlobal_nil {q : mcfg dtyp} (hq : q.m_globals = []) (R : N → Prop) (x : VPos) :
    RNotGlobal q R x := fun _ _ => by simp [Equiv.Whole.GlueF4.globalLogE, hq]

/-- **Instance (b)**: a free head of a local holding a logged id, every local's ids logged, no
pointer byte in memory and no globals. The guard and `RNotGlobal` hold, and so does the
conclusion. -/
theorem freeObs_logged_inst (q : mcfg dtyp) (x : VPos) (hq : q.m_globals = [])
    {t : dtyp} {y : local_id} {addr : Z} {aid : N}
    (hhf : Equiv.Whole.GlueF4.headFree x = some (t, .EXP_Ident (.ID_Local y)))
    (hly : Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hlog : ∀ i v, Maps.lookup i (locals x.st) = some v → ∀ a ∈ Equiv.Whole.RelF3.dvAids v,
      (x.log a).isSome = true)
    (hmem : ∀ a mb aid0, read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a =
      some (mb, some aid0) → Equiv.Whole.GlueF4.mbAids mb = []) :
    LogClosedAt q x ∧ RNotGlobal q (· = aid) x ∧ ∃ le, x.log aid = some le := by
  have hLC := logClosedAt_none (LocalsInLogGExamples.localsInLogG_of_log q x none hlog)
    (LocalsInLogGExamples.memInLogG_noPtr q x hmem)
  have hNG := rNotGlobal_nil hq (· = aid) x
  exact ⟨hLC, hNG, freeObs_logged hLC hNG hhf hly rfl⟩

/-- **Mutation (b), a dangling pointer**: the freed local's id is neither logged nor a global's.
`RNotGlobal` holds and the conclusion fails, so the guard fails. -/
theorem freeObs_unlogged_not_closed (q : mcfg dtyp) (x : VPos) (hq : q.m_globals = [])
    {t : dtyp} {y : local_id} {addr : Z} {aid : N}
    (hhf : Equiv.Whole.GlueF4.headFree x = some (t, .EXP_Ident (.ID_Local y)))
    (hly : Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hlog : x.log aid = none) :
    RNotGlobal q (· = aid) x ∧ ¬ (∃ le, x.log aid = some le) ∧ ¬ LogClosedAt q x := by
  have hNG := rNotGlobal_nil hq (· = aid) x
  have hno : ¬ ∃ le, x.log aid = some le := fun ⟨le, h⟩ => by rw [hlog] at h; cases h
  exact ⟨hNG, hno, fun hLC => hno (freeObs_logged hLC hNG hhf hly rfl)⟩

/-- **Mutation (b), a global's id**: the module's only global `g` has id `aid`, which Vellvm never
logs, and every local (the freed one among them) points into `g`. The guard holds through the
globals' overlay and the conclusion fails, so `RNotGlobal` at `(· = aid)` fails. -/
theorem freeObs_global_not_RNotGlobal (q : mcfg dtyp) (x : VPos) (g : global dtyp)
    (hq : q.m_globals = [g]) (a0 : Z) {t : dtyp} {y : local_id} {addr : Z} {aid : N}
    (hg : Maps.lookup g.g_ident (globals x.st) = some (Equiv.Ops.vptr (a0, some [aid])))
    (hl : ∀ i v, Maps.lookup i (locals x.st) = some v → ∃ a', v = Equiv.Ops.vptr (a', some [aid]))
    (hmem : ∀ a mb aid0, read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a =
      some (mb, some aid0) → Equiv.Whole.GlueF4.mbAids mb = [])
    (hhf : Equiv.Whole.GlueF4.headFree x = some (t, .EXP_Ident (.ID_Local y)))
    (hly : Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hlog : x.log aid = none) :
    LogClosedAt q x ∧ ¬ (∃ le, x.log aid = some le) ∧ ¬ RNotGlobal q (· = aid) x := by
  have hLC := logClosedAt_none (LocalsInLogGExamples.localsInLogG_global q x none g hq a0 aid hg hl)
    (LocalsInLogGExamples.memInLogG_noPtr q x hmem)
  have hno : ¬ ∃ le, x.log aid = some le := fun ⟨le, h⟩ => by rw [hlog] at h; cases h
  exact ⟨hLC, hno, fun hNG => hno (freeObs_logged hLC hNG hhf hly rfl)⟩

/-- **Instance (a)**: at a `ptrtoint` head of a local holding `(a, some [aid])`, under the guard,
`aid` is in `logG` (`local_logG`, the step of `opd_logG` for a local operand); with `RNotGlobal`
(no globals), it is in `x.log`. -/
theorem opd_logG_inst (q : mcfg dtyp) (x : VPos) (hq : q.m_globals = [])
    (hLC : LogClosedAt q x) {d y : raw_id} {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = Equiv.Whole.AASinkExamples.p2i d y m :: c) {a : Z} {aid : N}
    (hly : Maps.lookup y (locals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (a, some [aid])))) :
    ∃ le, x.log aid = some le := by
  refine logged_of_logG (local_logG hLC hc ?_ hly ?_) (rNotGlobal_nil hq (· = aid) x aid rfl)
  · simp [Equiv.Corr.instrMentionsD, Equiv.Corr.mentionsD]
  · simp [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?]

/-- **Instance (c)/(d)**: a pointer byte in a logged block (`aid0`), holding a pointer of id `a`,
under the guard, with no globals: `a` is logged. (`loadObs_logged` and `putsObs_logged_own` reach
this through `MemInLogG` once the byte's owner is the observed pointer's own id.) -/
theorem putsObs_logged_inst (q : mcfg dtyp) (x : VPos) (hq : q.m_globals = [])
    (hLC : LogClosedAt q x) {z a' : Z} {idx a aid0 : N}
    (hrd : read_byte_raw_mem (Equiv.Whole.F6.vmem x.st.1) z =
      some (BYTE_Pointer (a', some [a]) idx, some aid0))
    (h0 : (x.log aid0).isSome = true) : ∃ le, x.log a = some le :=
  putsObs_logged hLC (rNotGlobal_nil hq (· = a) x) hrd
    ⟨aid0, rfl, by
      obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 h0
      simp [Equiv.Whole.GlueF4.logG, hle]⟩
    (by simp [Equiv.Whole.GlueF4.mbAids, Equiv.Bridge.VPtr.aid?]) rfl

/-- **Mutation (c)/(d), a dangling pointer byte**: a logged block holds a pointer whose id is neither
logged nor a global's. The conclusion fails, so the guard fails (its `MemInLogG` half). -/
theorem putsObs_unlogged_not_closed (q : mcfg dtyp) (x : VPos) (hq : q.m_globals = [])
    {z a' : Z} {idx a aid0 : N}
    (hrd : read_byte_raw_mem (Equiv.Whole.F6.vmem x.st.1) z =
      some (BYTE_Pointer (a', some [a]) idx, some aid0))
    (h0 : (x.log aid0).isSome = true) (hlog : x.log a = none) :
    ¬ (∃ le, x.log a = some le) ∧ ¬ LogClosedAt q x := by
  have hno : ¬ ∃ le, x.log a = some le := fun ⟨le, h⟩ => by rw [hlog] at h; cases h
  exact ⟨hno, fun hLC => hno (putsObs_logged_inst q x hq hLC hrd h0)⟩

/-- **Mutation (d), the byte's owner** (why `putsObs_logged` takes `hown`): a pointer byte in a block
`aid0` that is neither logged nor a global's, holding an unlogged id `a`. With every local's ids
logged and this the only pointer byte's owner, the guard holds (`MemInLogG` asks nothing of an
unlogged block), `RNotGlobal` holds, and the conclusion fails. -/
theorem putsObs_unowned_closed (q : mcfg dtyp) (x : VPos) (hq : q.m_globals = [])
    {a : N} (hloc : ∀ i v, Maps.lookup i (locals x.st) = some v → ∀ b ∈ Equiv.Whole.RelF3.dvAids v,
      (x.log b).isSome = true)
    (hmem : ∀ z mb aid0, read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory z =
      some (mb, some aid0) → Equiv.Whole.GlueF4.mbAids mb ≠ [] → x.log aid0 = none)
    (hlog : x.log a = none) :
    LogClosedAt q x ∧ RNotGlobal q (· = a) x ∧ ¬ (∃ le, x.log a = some le) := by
  refine ⟨logClosedAt_none (LocalsInLogGExamples.localsInLogG_of_log q x none hloc) ?_,
    rNotGlobal_nil hq _ x, fun ⟨le, h⟩ => by rw [hlog] at h; cases h⟩
  intro z mb aid0 hr hl b hb
  have hne : Equiv.Whole.GlueF4.mbAids mb ≠ [] := by
    intro h; rw [h] at hb; cases hb
  have h0 := hmem z mb aid0 hr hne
  simp [Equiv.Whole.GlueF4.logG, h0, Equiv.Whole.GlueF4.globalLogE, hq] at hl

/-- Vellvm's `Read_byte` through `(a, some [aid])` of a wildcard-owned byte returns it. -/
theorem read_byte_wild (σ : Equiv.Bridge.VState) (a : Z) (aid : N) (mb : Vellvm.Semantics.MemoryBytes.memory_byte)
    (h : read_byte_raw_mem (Equiv.Ops.memV σ) a = some (mb, none)) :
    Equiv.Ops.runMemE (Read_byte (a, some [aid])) σ = .raise_ret (σ, mb) := by
  simp only [read_byte_raw_mem] at h
  simp [Read_byte, read_byte_raw, read_byte_raw_mem, Equiv.Ops.runMemE, h,
    Vellvm.Semantics.Interfaces.Memory.get, bind, pure,
    Vellvm.Semantics.Interfaces.Memory.state_get_memory, Vellvm.Semantics.Interfaces.Pointer.ptr_provenance,
    Vellvm.Semantics.Interfaces.Provenance.access_allowed,
    Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z]

/-- **Mutation, the wildcard owner**: at `stOwn none` the `i8` load of `(8, some [5])` at offset `0`
runs, yet the byte's owner is `none`, so `hown` fails there. -/
theorem hown_needed_wild (F : Equiv.Whole.RunHypF3.FTab) :
    (∃ d, Equiv.Whole.RunHypF3.RunsTo F
      (Equiv.Whole.GlueF4.strByteLoad (Z.ofInt 8, some [N.ofNat 5]) (Z.of_nat 0))
      (PutsByteOwnerF6Examples.stOwn none) d (PutsByteOwnerF6Examples.stOwn none)) ∧
    ¬ (∀ mb aid', read_byte_raw_mem (Equiv.Whole.F6.vmem (PutsByteOwnerF6Examples.stOwn none).1)
      (Z.ofInt ((Z.ofInt 8).toInt + ((0 : Nat) : Int))) = some (mb, aid') → aid'.isSome) := by
  refine ⟨?_, fun h => by simpa using h _ _ (PutsByteOwnerF6Examples.read8 none)⟩
  obtain ⟨d, hd⟩ := Equiv.Whole.FnF4AggI64RunHypMem912.load_i8_total PutsByteOwnerF6Examples.ib
  refine ⟨d, Equiv.Whole.PutsStrF4.strByteLoad_runsTo F _ _ 0 _ d ?_⟩
  have e : Z.ofInt ((Z.ofInt 8).toInt + ((0 : Nat) : Int)) = Z.ofInt 8 := by
    simp [Equiv.Bridge.Num.Z_ofInt_toInt]
  have hb : read_byte_raw_mem (Equiv.Ops.memV (PutsByteOwnerF6Examples.stOwn none).1)
      (Z.ofInt ((Z.ofInt 8).toInt + ((0 : Nat) : Int))) = some (PutsByteOwnerF6Examples.ib, none) :=
    PutsByteOwnerF6Examples.read8 none
  rw [e] at hb ⊢
  have hs : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 8)) =
      N.ofNat 1 := by with_unfolding_all rfl
  have hp1 : Equiv.Bridge.allocPtrs (N.ofNat 5) (Z.ofInt 8) (N.ofNat 1).toNat =
      [(Z.ofInt 8, some [N.ofNat 5])] := by
    rw [show (N.ofNat 1).toNat = 1 from rfl]
    simp [Equiv.Bridge.allocPtrs, Equiv.Bridge.Num.Z_ofInt_toInt]
  have hr := read_byte_wild (PutsByteOwnerF6Examples.stOwn none).1 (Z.ofInt 8) (N.ofNat 5) _ hb
  have hrb : Equiv.Ops.runMemE (read_bytes (Z.ofInt 8, some [N.ofNat 5]) (N.ofNat 1))
      (PutsByteOwnerF6Examples.stOwn none).1 =
      .raise_ret ((PutsByteOwnerF6Examples.stOwn none).1, [PutsByteOwnerF6Examples.ib]) := by
    simp only [read_bytes, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift,
      Equiv.Bridge.get_consecutive_ptrs_eq, hp1]
    show Equiv.Ops.runMemE (Vellvm.Utils.ListUtil.map_monad_acc.loop _ [] _) _ = _
    show Equiv.Ops.runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind
      (Vellvm.Semantics.Interfaces.Memory.read_byte _) _) _ = _
    rw [Equiv.Ops.runMemE_bind, show Vellvm.Semantics.Interfaces.Memory.read_byte
      (Z.ofInt 8, some [N.ofNat 5]) = Read_byte (Z.ofInt 8, some [N.ofNat 5]) from rfl, hr]
    rfl
  rw [Equiv.Ops.memM_interp_eq_runMemE, Equiv.Ops.load_run, hs, hrb]
  show Vellvm.Semantics.LLVMEvents.EOU_to_itree ((fun v => ((PutsByteOwnerF6Examples.stOwn none).1, v)) <$>
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue [PutsByteOwnerF6Examples.ib]
      (DTYPE_Base (DTYPE_I 8))) = _
  rw [hd]; rfl

end Equiv.Whole.AARelocObsLoggedExamples
