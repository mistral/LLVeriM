import Equiv.Whole.EntryLogF4
import Equiv.Whole.MemF6InitF6Cover
import Equiv.Whole.PtrBytesInitF6
import Equiv.Whole.RelF6Entry
import Equiv.Whole.RelF6EntryProof

/-!
# `MemF6` at `@main`'s entry

`GlueF6.EntryMain0F6` asks for `MemF6 μ0 σ2 s1.mem.pushFrame` at the same map `μ0` as `PadG`,
`GlobalsInv`, `GlobalsLive4`, `GlobalsLogInv`, `ConstGlobals` and `μ0.pad = padF4 m`.
`memF6_init_main0` is `EntryLogF4.memF3_init_F4_main0_log4` with `MemF6` for `MemF3`:

* the map is `MemInvInitF4.post_initG_back`'s (`memInv_init_F4_main0_back`), which also says that
  every mapped allocation is a global's (block `j + 1`); `@main`'s varargs push only adds a
  Vellvm-only id (`main_varargs_F3`, `μ'.ι = μ.ι`);
* `lock`: `PtrBytesOk` from `PtrBytesInitF6.PtrBytesP` along Vellvm's run (`argv`'s string pointer,
  the initialisers' pointer leaves `hini`, the varargs value's `hleaf`; `alloca` adds no pointer
  byte), `FragsIn` from `Mem.Wf`, and `PtrBytesFrag` (`ptrBytesFrag_of_P`): `PtrOk` also
  excludes the empty provenance `some []`, so `MemRel`'s `ByteRel.noprov` arm cannot relate a mapped
  Vellvm pointer byte to LLVM2Lean `.bits`, and every mapped block is a global's or `argv`'s (not a
  function's), so the byte has a cell;
* `addr` and `live`: `RelF6Entry.addrLive_entry`, with `hmap` from `GlobalsBlk` and the back map,
  and `hsz` from the globals' positive store sizes (`hpos`; a zero-size global such as `{}` has
  no Vellvm byte, so its liveness is not visible);
* `owned`: no stack block (`NoStack`);
* `vcover`: Vellvm's frames at the entry (`MemF6InitF6Cover.vFrameCover_main`: one frame listing
  every byte before `Mempush`).

`memF6_init_argc` is the same for `i32 @main(i32, ptr)` (`EntryLogF4.memF3_init_F4_argc_log4`), at
`s0.1` with no push: the map is `argv_pair_mapped_eq`'s (globals, then `argv`'s ids 1/2), `addr`
excludes `argv` (`RelF6Entry.addrLive_entry_argv`, `initModule`'s run split off `mainSetupL`'s by
`mainSetupL_split`).
-/

namespace Equiv.Whole.MemF6InitF6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemEntryMain Equiv.Ops.MemF3InitF4
open Equiv.Ops.MemF3InitF4Live Equiv.Ops.MemF3InitF4Const
open Equiv.Whole.RelF6 Equiv.Whole.PtrBytesInitF6
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **The pointers the entry's lock allows**: in range, with a provenance that is neither the
wildcard (`none`) nor empty (`some []`). The first two conjuncts are `PtrBytesOk`'s. The third gives
`PtrBytesFrag` (`ptrBytesFrag_of_P`): `ByteRel.noprov`, the only arm that puts LLVM2Lean `.bits`
against a Vellvm `BYTE_Pointer`, needs empty or wildcard provenance (`PtrRel.noprovNil`/`noprovWild`).
`argv`'s string pointer has provenance `some [2]` (`ptrOk_argv`), and `ModF4`'s initialisers have no
pointer leaf, so neither side loses an instance. -/
def PtrOk (p : VPtr) : Prop := InRange64 p ∧ p.2 ≠ none ∧ p.2 ≠ some []

/-- `argv`'s string pointer is `PtrOk`. -/
theorem ptrOk_argv : PtrOk (Z.ofInt 16, some [N.ofNat 2]) := by
  refine ⟨⟨?_, ?_⟩, by simp, by simp⟩ <;> simp [Z.toInt_ofInt]

/-- **`PtrBytesFrag` from `PtrBytesP PtrOk`**: under `MemRel`, a Vellvm pointer byte owned by a
mapped allocation at an alive block faces a `CellRel` cell (`bytesV`) when the block is not a
function's (`hnf`). Its `ByteRel` is `.frag`: the `.noprov` arm needs empty or wildcard provenance,
which `PtrOk` excludes, and the padding arm relates the byte to `Byte.poison`, whose poison mask no
`.noprov` byte has. -/
theorem ptrBytesFrag_of_P {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (hP : PtrBytesP PtrOk (memV s))
    (hnf : ∀ aid b base k, μ.ι.blockOf aid = some (b, base) → m.meta? b = some k → k.kind ≠ .func) :
    PtrBytesFrag μ s m := by
  intro x p i aid b base k hr hb hk hal
  obtain ⟨aid0, b0, base0, k0, e0, hb0, hk0, -, -, hcell, -, -⟩ :=
    hmem.bytesV' _ _ _ hr (VOnly.not_mapped hb)
  cases e0
  rw [hb] at hb0; cases hb0
  rw [hk] at hk0; cases hk0
  have hcell := hcell hal
  split at hcell
  · generalize m.byteAt b (x.toInt - base.toInt).toNat = y at hcell ⊢
    rcases hcell with h | ⟨-, -, h, -⟩
    · cases h with
      | frag _ q _ _ _ => exact ⟨_, _, _, rfl⟩
      | noprov _ a res sole _ _ hp =>
        obtain ⟨-, h1, h2⟩ := hP x p i _ hr
        cases hp
        · exact absurd rfl h2
        · exact absurd rfl h1
    · generalize hy : (Byte.poison : Byte) = y' at h
      cases h with
      | noprov _ a res sole _ _ _ =>
        simp only [Byte.poison, Byte.bits.injEq] at hy
        exact absurd hy.2 (by decide)
      | _ => cases hy
  · exact absurd hcell (hnf _ _ _ _ hb hk)

/-- **`¬ BadPlaceInit`'s size clause**: global `j` has the same size on both sides (D-0026). -/
theorem allocSize_eq_SS {q : mcfg dtyp} {m : Module} (hM : ModF4 q m) {s0 : FusedS}
    (hbad : ¬ Equiv.Whole.F6.BadPlaceInit q s0) (hGP : Equiv.Whole.GlueF4.GenvPin q s0)
    {j : Nat} (hj : j < q.m_globals.length) {gl : Global} (hgl : m.globals.toList[j]? = some gl) :
    gl.ty.allocSize = SS q.m_globals[j].g_typ := by
  have hr := MemInvInitF4.forall2_getElem? hM.globals (List.getElem?_eq_getElem hj) hgl
  have ht := Equiv.Bridge.toTy?_complete hr.2.1
  have hsplit : q.m_globals = q.m_globals.take j ++ q.m_globals[j] :: q.m_globals.drop (j + 1) := by
    simp
  obtain ⟨a, aid, hlk, -, -⟩ := hGP _ (List.getElem_mem hj)
  refine Classical.byContradiction fun hne => ?_
  exact hbad (.inl ⟨_, _, _, _, _, a, aid, hsplit, ht, hlk, by
    simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Ops.vptr, Equiv.Bridge.VPtr.aid?], .inl hne⟩)

/-- **`PlaceSize` from the back map**: every mapped block outside `argv` is global `j`'s, whose
LLVM2Lean size is its store size (`allocSize_eq_SS`). -/
theorem placeSize_of_back {q : mcfg dtyp} {m : Module} (hM : ModF4 q m) {s0 : FusedS}
    (hbad : ¬ Equiv.Whole.F6.BadPlaceInit q s0) (hGP : Equiv.Whole.GlueF4.GenvPin q s0)
    {μ : MemMap} {mem : Mem} (hinj : ∀ a1 a2 b o1 o2, μ.ι.blockOf a1 = some (b, o1) →
      μ.ι.blockOf a2 = some (b, o2) → a1 = a2)
    (hB : GlobalsBlk μ q m s0.2.2 mem)
    (hback : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ¬ RelF6.ArgvAid aid →
      ∃ j, j < q.m_globals.length ∧ b = j + 1) :
    RelF6.PlaceSize μ mem := by
  intro aid b base k hA hb hk _
  obtain ⟨j, hj, rfl⟩ := hback _ _ _ hb hA
  obtain ⟨aid', base', k', gl, -, hb', hs, hgl, hk', -, hks⟩ := hB j _ (List.getElem?_eq_getElem hj)
  obtain rfl := hinj aid aid' _ _ _ hb hb'
  rw [hk] at hk'; cases hk'
  rw [hks, hs, allocSize_eq_SS hM hbad hGP hj hgl]; exact Nat.le_refl _

/-- **`memInv_init_F4_main0_pad` with the back map** (`post_initG_back`'s last conjunct): every
allocation the map sends somewhere is a global's, at block `j + 1`. -/
theorem memInv_init_F4_main0_back {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL)) :
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsBlk μ0 q m s0.2.2 sL.mem ∧
      μ0.pad = padF4 m ∧
      (∀ aid b base, μ0.ι.blockOf aid = some (b, base) → ∃ j, j < q.m_globals.length ∧ b = j + 1) ∧
      (∀ aid, RelF6.ArgvAid aid → VOnly μ0.ι μ0.vo aid) := by
  obtain ⟨ps, mG, mC, hGc, hF, hps, hI⟩ := initModule_run_inv (heval_of hM) hrun
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := vpre_split hM hba hV
  obtain ⟨μ0, h0, hun0, hpad0, hv01, hv02, g0, hg0⟩ := entry_a4 (padF4 m)
  obtain ⟨μ, h1, h2, h3, h4, -, h6, h7, h8, h9, hvo, -, hB, hP, hback⟩ :=
    post_initG_back hM h0 hun0 hpad0 hg0 hS.toVSplitG hlow hGc hF hI
  refine ⟨μ, h1, h2, h3, h6, h7, h4, h8, fun i g hg => ?_, hB, hP, hback, fun aid ha => ?_⟩
  rotate_left
  · rcases ha with rfl | rfl
    · exact hvo _ hv01
    · exact hvo _ hv02
  obtain ⟨pv, pl, e, hp, hr⟩ := h9 i g hg
  exact ⟨pv, pl, e, by rw [← Array.getElem?_toList, hps]; exact hp, hr⟩

/-- **`i32 @main()`'s entry map, F6**: `EntryLogF4.memF3_init_F4_main0_log4`'s conclusion with
`MemF6` for `MemF3`, at the same `μ0` (module docstring). -/
theorem memF6_init_main0_ext {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (hnp : NoInitPad m)
    (hna : ∀ g ∈ q.m_globals,
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none)
    (hnt : GlobalsNoTail q)
    (hbad : ¬ Equiv.Whole.F6.BadPlaceInit q s0) (hGP : Equiv.Whole.GlueF4.GenvPin q s0)
    (hpos : ∀ g ∈ q.m_globals, 0 < SS g.g_typ)
    (hini : ∀ g ∈ q.m_globals, LeafP PtrOk (Equiv.Ops.GInitF4.iniOf g).1)
    (o : Orc)
    (ho : ∀ j (hj : j < (Equiv.Whole.F6.initAns6 m s0).length),
      o.int j = (Equiv.Whole.F6.initAns6 m s0)[j])
    (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL))
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {σ1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) (VState.push s0.1) = .raise_ret (σ1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) (hleaf : LeafP PtrOk v) {σ2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) σ1 = .raise_ret (σ2, u)) :
    ∃ μ0, MemF6 μ0 σ2 sL.mem.pushFrame ∧ sL.accessFree = true ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsLiveE μ0 m s0.2.2 sL ∧
      μ0.pad = padF4 m ∧ GlueF4.GlobalsLogInv μ0 q s0.2.2 sL.mem ∧
      GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem ∧
      μ0.ι.Injective ∧ GlobalsBlk μ0 q m s0.2.2 sL.mem ∧
      (∀ aid b base, μ0.ι.blockOf aid = some (b, base) → ∃ j, j < q.m_globals.length ∧ b = j + 1) ∧
      (∀ aid, RelF6.ArgvAid aid → VOnly μ0.ι μ0.vo aid) ∧
      (∀ p aid, va = vptr p → VPtr.aid? p = some aid → VOnly μ0.ι μ0.vo aid) := by
  obtain ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, hB, hP, hback, hnA⟩ :=
    memInv_init_F4_main0_back hM hba hV hlow o sL hrun
  obtain ⟨ps, mG, mC, hGc, hF, -, hI⟩ := initModule_run_inv (heval_of hM) hrun
  have hL := globalsLive_of_blk hM h8 hB (globalsMeta_init hGc hF hI) hP hnp
  have hK := constBlocksGlobal_of_init hM h1.rel.inj hB (const_init hGc hF hI)
  have hLog : GlueF4.GlobalsLogInv μ q s0.2.2 sL.mem :=
    ⟨globalsLog_of_blk hM hna hnt hB, globalsAligned_of_vpre hM hba hV, globalsAidInj_of_blk hB⟩
  obtain ⟨μ', hle, hι, i1, i2, i3, i4, hvva⟩ := main_varargs_F3_vo h1 h2 h4 h5 dt n align hv hr1 v hr2
  have hP' : PadG μ' sL.mem := by
    intro b o' hp; rw [hle.pad] at hp; exact h7 b o' hp
  have hMF3 : MemF3 μ' σ2 sL.mem.pushFrame :=
    ⟨i1, i2, NoCopy.push h3, i3, i4, (NoStack.push h6).nofrag, PadG.push h7 hle⟩
  -- the lock
  have hPB : PtrBytesP PtrOk (memV σ2) := by
    obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := vpre_split hM hba hV
    have hs0 := ptrBytesP_vsplit_globals hS ptrOk_argv hini
    have hs1 : PtrBytesP PtrOk (memV σ1) := fun z p i o' hz =>
      hs0 z p i o' ((alloca_bytes_back dt n align hv hr1).1 z p i o' hz)
    exact ptrBytesP_store σ1 dt va v hleaf hr2 hs1
  -- addresses and liveness
  have hmap : ∀ aid b base, μ'.ι.blockOf aid = some (b, base) → ∃ j, ∃ hj : j < q.m_globals.length,
      b = j + 1 ∧ Maps.lookup q.m_globals[j].g_ident s0.2.2 = some (vptr (base, some [aid])) := by
    intro aid b base hb
    rw [hι] at hb
    obtain ⟨j, hj, rfl⟩ := hback _ _ _ hb
    obtain ⟨aid', base', k, gl, e, hb', -⟩ := hB j _ (List.getElem?_eq_getElem hj)
    obtain rfl := h1.rel.inj.2 aid aid' _ _ _ hb hb'
    rw [hb] at hb'; cases hb'
    exact ⟨j, hj, rfl, e⟩
  have hsz : ∀ aid e, μ'.ι.blockOf aid = some e → 0 < μ'.size aid := by
    intro aid e he
    rw [hι] at he
    rw [hle.size aid e he]
    obtain ⟨b, base⟩ := e
    obtain ⟨j, hj, rfl⟩ := hback _ _ _ he
    obtain ⟨aid', base', k, gl, -, hb', hs, -⟩ := hB j _ (List.getElem?_eq_getElem hj)
    obtain rfl := h1.rel.inj.2 aid aid' _ _ _ he hb'
    rw [hs]; exact hpos _ (List.getElem_mem hj)
  obtain ⟨hA, hLA⟩ := RelF6Entry.addrLive_entry hM.globals hbad hGP ho (heval_of hM) hrun
    (mem := sL.mem.pushFrame) (fun _ => rfl) i1.rel hmap hsz
  have hvc : VFrameCover σ2 := by
    obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := vpre_split hM hba hV
    open MemF6InitF6Cover in
    exact vFrameCover_main (AllListed.stores hS.stores (AllListed.vallocs hS.allocsG
      (AllListed.vallocs hS.allocsD allListed_a4))) h1 dt n align hv hr1 v hr2
  -- the placement invariant: globals at their store sizes, and no `argv` block
  have hPS : RelF6.PlaceSize μ sL.mem :=
    placeSize_of_back hM hbad hGP h1.rel.inj.2 hB fun aid b base hb _ => hback aid b base hb
  have hpl : RelF6.PlaceInv μ' sL.mem.pushFrame := by
    refine ⟨fun aid b base k hna hb hk hl => ?_, fun aid b base k ha hb _ => ?_⟩
    · rw [hι] at hb
      rw [hle.size aid _ hb]
      exact hPS aid b base k hna hb (by simpa using hk) hl
    · rw [hι, (hnA aid ha).2] at hb; cases hb
  -- the glue invariant, no heap block, no stack block
  have hgl : GlueF6NullBlk.GlueInvF6 μ' sL.mem.pushFrame := by
    have hmk : ∀ aid b base, μ'.ι.blockOf aid = some (b, base) →
        ∃ k, sL.mem.meta? b = some k ∧ k.kind ≠ .func := by
      intro aid b base hb
      obtain ⟨j, hj, rfl, -⟩ := hmap aid b base hb
      obtain ⟨-, -, -, gl, -, -, -, hgl, -⟩ := hB j _ (List.getElem?_eq_getElem hj)
      obtain ⟨k, hk, hkk, -⟩ := globalsMeta_init hGc hF hI j gl hgl
      exact ⟨k, hk, by rcases hkk with h | h <;> rw [h] <;> decide⟩
    have h0 := GlueF6NullBlk.glueInvF6_initModule (heval_of hM) hrun hmk
    exact ⟨GlueF6NullBlk.nullBlk_pushFrame h0.1, h0.2.fixedKept
      (fun aid b base hb => (hmk aid b base hb).imp fun _ h => h.1)
      fun b k hk => ⟨k, by simpa [Mem.pushFrame, Mem.meta?] using hk, rfl⟩⟩
  -- the lock: `PtrBytesFrag` because every mapped block is a global's, not a function's
  have hk : LockF6 μ' σ2 sL.mem.pushFrame := by
    refine ⟨ptrBytesOk_of_P (fun _ h => ⟨h.1, h.2.1⟩) μ' hPB, FragsIn.of_wf i1.wf,
      ptrBytesFrag_of_P i1.rel hPB fun aid b base k hb hk => ?_⟩
    obtain ⟨j, hj, rfl, -⟩ := hmap aid b base hb
    obtain ⟨-, -, -, gl, -, -, -, hgl, -⟩ := hB j _ (List.getElem?_eq_getElem hj)
    obtain ⟨k', hk', hkk, -⟩ := globalsMeta_init hGc hF hI j gl hgl
    have : sL.mem.meta? (j + 1) = some k := by simpa [Mem.pushFrame, Mem.meta?] using hk
    rw [hk'] at this; cases this
    rcases hkk with h | h <;> rw [h] <;> decide
  have hNH := (noHeap_initModule_run m hrun).2
  have hhp : HeapMalloc sL.mem.pushFrame :=
    HeapMalloc.pushFrame fun b k fam hk hh => absurd hh (hNH b k fam hk)
  have hss : StackSized μ' sL.mem.pushFrame :=
    fun _ b _ k _ hk hs => absurd hs (NoStack.push h6 b k hk)
  exact ⟨μ', MemF6.of_memF3 hMF3 hk (AddrAgreeNoArgv.of_addrAgree hA) hLA
      (RelF6EntryProof.stackOwned_pushFrame (RelF6EntryProof.stackOwned_of_noStack h6)) hvc hpl
      hgl hhp hss,
    initModule_accessFree (heval_of hM) hrun, h6, hP', GlobalsRel.of_ι h8 hι,
    hL.of_ι_pad hι hle.pad, hle.pad.trans hP, GlueF4.globalsLogInv_mono hle hLog,
    EntryConjF4.constGlobals_of_cbgE (hK.of_ι hι), i1.rel.inj,
    fun i g hg => by
      obtain ⟨aid, base, k, gl, e, hb, hs, hgl, hk, ha, hks⟩ := hB i g hg
      exact ⟨aid, base, k, gl, e, hle.ι _ _ hb, by rw [hle.size _ _ hb, hs], hgl, hk, ha, hks⟩,
    fun aid b base hb => (hmap aid b base hb).imp fun j ⟨hj, e, _⟩ => ⟨hj, e⟩,
    fun aid ha => hle.vo _ (hnA aid ha), hvva⟩

/-- **`i32 @main()`'s entry map, F6**: `memF6_init_main0_ext` without the map's shape. -/
theorem memF6_init_main0 {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (hnp : NoInitPad m)
    (hna : ∀ g ∈ q.m_globals,
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none)
    (hnt : GlobalsNoTail q)
    (hbad : ¬ Equiv.Whole.F6.BadPlaceInit q s0) (hGP : Equiv.Whole.GlueF4.GenvPin q s0)
    (hpos : ∀ g ∈ q.m_globals, 0 < SS g.g_typ)
    (hini : ∀ g ∈ q.m_globals, LeafP PtrOk (Equiv.Ops.GInitF4.iniOf g).1)
    (o : Orc)
    (ho : ∀ j (hj : j < (Equiv.Whole.F6.initAns6 m s0).length),
      o.int j = (Equiv.Whole.F6.initAns6 m s0)[j])
    (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL))
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {σ1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) (VState.push s0.1) = .raise_ret (σ1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) (hleaf : LeafP PtrOk v) {σ2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) σ1 = .raise_ret (σ2, u)) :
    ∃ μ0, MemF6 μ0 σ2 sL.mem.pushFrame ∧ sL.accessFree = true ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsLiveE μ0 m s0.2.2 sL ∧
      μ0.pad = padF4 m ∧ GlueF4.GlobalsLogInv μ0 q s0.2.2 sL.mem ∧
      GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem := by
  obtain ⟨μ0, a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := memF6_init_main0_ext hM hba hV hlow hnp hna
    hnt hbad hGP hpos hini o ho sL hrun dt n align hv hr1 v hleaf hr2
  exact ⟨μ0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

/-! ## `i32 @main(i32, ptr)` -/

/-- `mainSetupL`'s run is `initModule`'s run, then `argvSetupL`'s. -/
theorem mainSetupL_split {m : Module} {f : FnId} {file : String} {o : Orc} {sL : St} {pl : Ptr}
    (hrun : (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    ∃ s1, (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), s1) ∧
      (letI : Who := Who.main; (Equiv.Sim.L.argvSetupL file : M Val)).run o s1 =
        .ret [] (.ok (.ptr (.val pl)), sL) := by
  letI : Who := Who.main
  unfold Equiv.Sim.L.mainSetupL at hrun
  rw [SemM.run_bind] at hrun
  rcases h1 : (IR.initModule m : M Unit).run o St.init with ⟨l1, ⟨r1, s1⟩⟩ | d
  · rw [h1] at hrun
    cases r1 with
    | error e => simp at hrun
    | ok u =>
      simp only [T.ret_bind] at hrun
      rw [bind_assoc, SemM.run_bind] at hrun
      rcases h2 : (Equiv.Sim.L.argvSetupL file : M Val).run o s1 with ⟨l2, ⟨r2, s2⟩⟩ | d2
      · rw [h2] at hrun
        cases r2 with
        | error e => simp at hrun
        | ok v =>
          simp at hrun
          obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hrun
          exact ⟨s1, rfl, h2⟩
      · rw [h2] at hrun; simp at hrun
  · rw [h1] at hrun; simp at hrun

/-- **`argv`'s two blocks are high**: the last two blocks of `mem` (`mainSetupL`'s string and
array blocks, `argvSetupL`) lie at or above `F6.argvLow`. At the witness oracle this holds because
`initAns6` answers `argv`'s two reads with `argvLow` and `argvLow + 2^33` when `main` is
`i32 (i32, ptr)`, and `¬ BadPlaceInit` keeps every earlier alive range below `argvLow`, so
`Mem.place` keeps both answers. It is a named premise of `memF6_init_argc(_str)`; its proof from the
run is the follow-up `argvBlocksHigh_of_run`. -/
def ArgvBlocksHigh (mem : Mem) : Prop :=
  ∀ b k, mem.blocks.size ≤ b + 2 → mem.meta? b = some k → Equiv.Whole.F6.argvLow ≤ k.addr.toNat

/-- **`memInv_init_F4_argc_back` with the string block's place** (the `sb` link): the map sends
`argv`'s string (Vellvm id 2) to the block two below `sL`'s newest, at base 16. L's `argvSetupL`
allocates the string first and the pointer array second, so the string is block `size - 2` and the
array `size - 1`; Vellvm's `allocate_args` allocates the array first (id 1) and the string second
(id 2). -/
theorem memInv_init_F4_argc_back' {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2)
    (f : FnId) (o : Orc) (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsBlk μ0 q m s0.2.2 sL.mem ∧
      μ0.pad = padF4 m ∧
      (∀ aid b base, μ0.ι.blockOf aid = some (b, base) →
        (∃ j, j < q.m_globals.length ∧ b = j + 1 ∧ ¬ RelF6.ArgvAid aid) ∨
        (RelF6.ArgvAid aid ∧ sL.mem.blocks.size ≤ b + 2 ∧
          ∃ k, sL.mem.meta? b = some k ∧ k.live = .alive ∧ k.kind = .global ∧ k.unnamed = false)) ∧
      (∀ aid, RelF6.ArgvAid aid → 0 < μ0.size aid) ∧
      (∃ b r k, μ0.ι.blockOf (N.ofNat 2) = some (b, r) ∧ sL.mem.meta? b = some k ∧
        (k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false) ∧
      (∃ b, μ0.ι.blockOf (N.ofNat 2) = some (b, Z.ofInt 16) ∧ b + 2 = sL.mem.blocks.size) := by
  obtain ⟨ps, mG, mC, mI, hG, hF, hps, hI, c, c2, str, m1, mB, e1, e2, e3⟩ :=
    mainSetupL_run_inv (heval_of hM) hrun
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := vpre_split hM hba hV
  obtain ⟨μs, h0, hun0, hpad0, hv01, hv02, g0, hg0⟩ := entry_a4 (padF4 m)
  obtain ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, h9, hvo, hst, hB, hP, hback⟩ :=
    post_initG_back hM h0 hun0 hpad0 hg0 hS.toVSplitG hlow hG hF hI
  obtain ⟨μ0, rfl, hkeep, hsize, hpad0', i1, i2, i3, i4, i5, i6, i7, i8⟩ :=
    argv_pair_mapped_eq h1 h3 h4 h5 h2 h7 h8 hst (hvo _ hv01) (hvo _ hv02) hS.args e1 e2
  have hOld := fun {b : BlockId} (hb : b < mI.blocks.size) =>
    argv_old (bs2 := encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0)) e1 e2 hb
  rw [← e3] at i1 i2 i3 i4 i6 i7 i8 hOld
  refine ⟨_, i1, i2, i3, i5, i6, i7, i4, i8, fun i g hg => ?_, fun i g hg => ?_, hpad0'.trans hP, ?_, ?_,
    ?_, ?_⟩
  · obtain ⟨pv, pl', e, hp, hr⟩ := h9 i g hg
    refine ⟨pv, pl', e, by rw [← Array.getElem?_toList, hps]; exact hp, ?_⟩
    cases hr with
    | alloc a aid b base hb => exact .alloc a aid b base (hkeep _ _ hb)
    | nullBlock a => exact .nullBlock a
    | nullBlockWild a => exact .nullBlockWild a
  · obtain ⟨aid, base, k, gl, e, hb, hs, hgl, hk, ha, hks⟩ := hB i g hg
    exact ⟨aid, base, k, gl, e, hkeep _ _ hb, (hsize _ _ hb).trans hs, hgl,
      (hOld (lt_of_meta hk)).1.trans hk, ha, hks⟩
  · intro aid b base hb
    obtain ⟨x1, -, hstr, hm1⟩ := Mem.alloc_eq_ok e1
    obtain ⟨x2, -, harr, hmB⟩ := Mem.alloc_eq_ok e2
    simp only [MemMap.extend] at hb
    by_cases a1 : aid = N.ofNat 1
    · rw [if_pos a1] at hb; cases hb
      refine Or.inr ⟨Or.inl a1, by
        rw [e3, LLVM2Lean.IR.Mem.blocks_writeBytes, hmB, harr]; simp, ?_⟩
      rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes, hmB, Mem.meta?_push, if_pos (by rw [harr])]
      exact ⟨_, rfl, rfl, rfl, rfl⟩
    · rw [if_neg a1] at hb
      by_cases a2 : aid = N.ofNat 2
      · rw [if_pos a2] at hb; cases hb
        refine Or.inr ⟨Or.inr a2, by
          rw [e3, LLVM2Lean.IR.Mem.blocks_writeBytes, hmB, LLVM2Lean.IR.Mem.blocks_writeBytes, hm1,
            hstr]; simp, ?_⟩
        have hne : str.blk ≠ (m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo")).blocks.size := by
          rw [LLVM2Lean.IR.Mem.blocks_writeBytes, hm1, hstr]; simp
        rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes, hmB, Mem.meta?_push, if_neg hne,
          LLVM2Lean.IR.Mem.meta?_writeBytes, hm1, Mem.meta?_push, if_pos (by rw [hstr])]
        exact ⟨_, rfl, rfl, rfl, rfl⟩
      · rw [if_neg a2] at hb
        obtain ⟨j, hj, rfl⟩ := hback _ _ _ hb
        exact Or.inl ⟨j, hj, rfl, by rintro (h | h) <;> contradiction⟩
  · rintro aid (rfl | rfl) <;> simp [MemMap.extend] <;> decide
  · obtain ⟨hstr, hsz1, -, x, hx⟩ := allocGlobal_eq e1
    obtain ⟨-, -, hold2, -⟩ := allocGlobal_eq e2
    have hm : sL.mem.meta? str.blk = some
        { size := "todo".toUTF8.toList.length + 1, align := 8, addr := BitVec.ofNat 64 x,
          kind := (if false then .const else .global), space := 0, region := .all, unnamed := false,
          label := false, copy := false, startsDead := false, live := .alive } := by
      rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes,
        hold2 _ (by rw [LLVM2Lean.IR.Mem.blocks_writeBytes, hsz1, hstr]; simp),
        LLVM2Lean.IR.Mem.meta?_writeBytes, hstr]
      exact hx
    refine ⟨str.blk, Z.ofInt 16, _, ?_, hm, Or.inl rfl, rfl, rfl⟩
    simp only [MemMap.extend]; rw [if_neg (by decide)]; simp
  · obtain ⟨hstr, hsz1, -, -⟩ := allocGlobal_eq e1
    obtain ⟨-, hsz2, -, -⟩ := allocGlobal_eq e2
    refine ⟨str.blk, ?_, ?_⟩
    · simp only [MemMap.extend]; rw [if_neg (by decide)]; simp
    · rw [e3, LLVM2Lean.IR.Mem.blocks_writeBytes, hsz2, LLVM2Lean.IR.Mem.blocks_writeBytes, hsz1, hstr]

/-- **`memInv_init_F4_argc_pad` with the back map**: every allocation the map sends somewhere is
a global's (block `j + 1`) or `argv`'s (ids 1/2, at a live block). -/
theorem memInv_init_F4_argc_back {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2)
    (f : FnId) (o : Orc) (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsBlk μ0 q m s0.2.2 sL.mem ∧
      μ0.pad = padF4 m ∧
      (∀ aid b base, μ0.ι.blockOf aid = some (b, base) →
        (∃ j, j < q.m_globals.length ∧ b = j + 1 ∧ ¬ RelF6.ArgvAid aid) ∨
        (RelF6.ArgvAid aid ∧ sL.mem.blocks.size ≤ b + 2 ∧
          ∃ k, sL.mem.meta? b = some k ∧ k.live = .alive ∧ k.kind = .global ∧ k.unnamed = false)) ∧
      (∀ aid, RelF6.ArgvAid aid → 0 < μ0.size aid) ∧
      (∃ b r k, μ0.ι.blockOf (N.ofNat 2) = some (b, r) ∧ sL.mem.meta? b = some k ∧
        (k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false) := by
  obtain ⟨μ0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, -⟩ :=
    memInv_init_F4_argc_back' hM hba hV hlow f o pl sL hrun
  exact ⟨μ0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩

/-- **`memF6_init_argc_ext` with the string block's place** (the `sb` link): the same `μ0` also sends
`argv`'s string (Vellvm id 2) to block `sL.mem.blocks.size - 2` at base 16
(`memInv_init_F4_argc_back'`). -/
theorem memF6_init_argc_ext' {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (hnp : NoInitPad m)
    (hna : ∀ g ∈ q.m_globals,
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none)
    (hnt : GlobalsNoTail q)
    (hbad : ¬ Equiv.Whole.F6.BadPlaceInit q s0) (hGP : Equiv.Whole.GlueF4.GenvPin q s0)
    (hpos : ∀ g ∈ q.m_globals, 0 < SS g.g_typ)
    (hini : ∀ g ∈ q.m_globals, LeafP PtrOk (Equiv.Ops.GInitF4.iniOf g).1)
    (f : FnId) (file : String) (hfile : file = "todo") (o : Orc)
    (ho : ∀ j (hj : j < (Equiv.Whole.F6.initAns6 m s0).length),
      o.int j = (Equiv.Whole.F6.initAns6 m s0)[j])
    (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL))
    (hAH : ArgvBlocksHigh sL.mem) :
    ∃ μ0, MemF6 μ0 s0.1 sL.mem ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      sL.accessFree = true ∧ NoStack sL.mem ∧ PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧
      GlobalsLiveE μ0 m s0.2.2 sL ∧
      (sL.mem.meta? pl.blk).isSome = true ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.kind = .global) ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
      pl.tags = [] ∧ (∀ o, μ0.pad pl.blk o = false) ∧ μ0.pad = padF4 m ∧
      GlueF4.GlobalsLogInv μ0 q s0.2.2 sL.mem ∧ GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem ∧
      (∃ b r k, μ0.ι.blockOf (N.ofNat 2) = some (b, r) ∧ sL.mem.meta? b = some k ∧
        (k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false ∧
        ∀ o, μ0.pad b o = false) ∧
      μ0.ι.Injective ∧ GlobalsBlk μ0 q m s0.2.2 sL.mem ∧
      (∀ aid b base, μ0.ι.blockOf aid = some (b, base) → sL.mem.unnamedAt b = true →
        ∃ j, j < q.m_globals.length ∧ b = j + 1) ∧
      (∃ b, μ0.ι.blockOf (N.ofNat 2) = some (b, Z.ofInt 16) ∧ b + 2 = sL.mem.blocks.size) := by
  subst hfile
  obtain ⟨μ, h1, h2, h3, hp, h4, h5, h6, h7, h8, hB, hP, hback, hszA, ⟨b2, r2, k2, hb2, hk2, hg2⟩, hsb⟩ :=
    memInv_init_F4_argc_back' hM hba hV hlow f o pl sL hrun
  -- `memF3_init_F4_argc_log4`'s proof, at this map
  have haf := mainSetupL_accessFree (heval_of hM) hrun
  obtain ⟨ps, mG, mC, mI, hG, hF, -, hI, c, c2, str, m1, mB, e1, e2, e3⟩ :=
    mainSetupL_run_inv (heval_of hM) hrun
  have hOld := fun {b : BlockId} (hb : b < mI.blocks.size) =>
    argv_old (bs2 := encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0)) e1 e2 hb
  rw [← e3] at hOld
  have hKm : GlobalsMeta m sL.mem := by
    intro i gl hgl
    obtain ⟨k, hk, hr⟩ := globalsMeta_init hG hF hI i gl hgl
    exact ⟨k, (hOld (lt_of_meta hk)).1.trans hk, hr⟩
  have hc := const_init hG hF hI
  have hconst : ∀ b k, sL.mem.meta? b = some k → k.kind = .const → b ≠ 0 →
      ∃ j gl, b = j + 1 ∧ m.globals.toList[j]? = some gl ∧ gl.isConst = true := by
    intro b k hk hck hb0
    rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
    have hk2 := allocGlobal_rw_const e2 b k hk hck
    rw [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk2
    exact hc b k (allocGlobal_rw_const e1 b k hk2 hck) hck hb0
  obtain ⟨hstr, hsz1, -, -⟩ := allocGlobal_eq e1
  obtain ⟨hpl, -, -, x, hx⟩ := allocGlobal_eq e2
  have hm : sL.mem.meta? pl.blk = some
      { size := 16, align := 8, addr := BitVec.ofNat 64 x, kind := .global, space := 0,
        region := .all, unnamed := false, label := false, copy := false, startsDead := false,
        live := .alive } := by
    rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes, hpl]; simpa using hx
  -- the lock
  -- addresses and liveness
  obtain ⟨s1, hi1, ha1⟩ := mainSetupL_split hrun
  have hmeta : ∀ b, b < s1.mem.blocks.size → sL.mem.meta? b = s1.mem.meta? b := by
    letI : Who := Who.main
    have := (argvSetupL_inv s1.mem s1.addrs).run (o := o) (s := s1) ⟨rfl, rfl⟩
    rw [ha1] at this
    obtain ⟨-, pl', c', c2', str', m1', mB', -, e1', e2', e3'⟩ := this
    intro b hb
    rw [e3']
    exact (argv_old e1' e2' hb).1
  have hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) →
      (∃ j, ∃ hj : j < q.m_globals.length, b = j + 1 ∧
        Maps.lookup q.m_globals[j].g_ident s0.2.2 = some (vptr (base, some [aid]))) ∨
      (RelF6.ArgvAid aid ∧ ∃ k, sL.mem.meta? b = some k ∧ k.live = .alive) := by
    intro aid b base hb
    rcases hback _ _ _ hb with ⟨j, hj, rfl, -⟩ | hA
    · obtain ⟨aid', base', k, gl, e, hb', -⟩ := hB j _ (List.getElem?_eq_getElem hj)
      obtain rfl := h1.rel.inj.2 aid aid' _ _ _ hb hb'
      rw [hb] at hb'; cases hb'
      exact Or.inl ⟨j, hj, rfl, e⟩
    · exact Or.inr ⟨hA.1, hA.2.2.imp fun _ h => ⟨h.1, h.2.1⟩⟩
  have hsz : ∀ aid e, μ.ι.blockOf aid = some e → 0 < μ.size aid := by
    intro aid e he
    obtain ⟨b, base⟩ := e
    rcases hback _ _ _ he with ⟨j, hj, rfl, -⟩ | ⟨hA, -⟩
    · obtain ⟨aid', base', k, gl, -, hb', hs, -⟩ := hB j _ (List.getElem?_eq_getElem hj)
      obtain rfl := h1.rel.inj.2 aid aid' _ _ _ he hb'
      rw [hs]; exact hpos _ (List.getElem_mem hj)
    · exact hszA aid hA
  obtain ⟨hA, hLA⟩ := RelF6Entry.addrLive_entry_argv hM.globals hbad hGP ho (heval_of hM) hi1
    hmeta h1.rel hmap hsz
  -- the frames
  have hvc : VFrameCover s0.1 := by
    obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := vpre_split hM hba hV
    open MemF6InitF6Cover in
    exact (AllListed.stores hS.stores (AllListed.vallocs hS.allocsG
      (AllListed.vallocs hS.allocsD allListed_a4))).vFrameCover
  -- the glue invariant, no heap block, no stack block
  have hgl : GlueF6NullBlk.GlueInvF6 μ sL.mem := by
    refine GlueF6NullBlk.glueInvF6_mainSetupL (heval_of hM) hrun fun aid b base hb => ?_
    rcases hback _ _ _ hb with ⟨j, hj, rfl, -⟩ | ⟨hA, -, k, hk, -, hkg, -⟩
    · obtain ⟨-, -, -, gl, -, -, -, hgl, -⟩ := hB j _ (List.getElem?_eq_getElem hj)
      obtain ⟨k, hk, hkk, -⟩ := hKm j gl hgl
      exact ⟨k, hk, by rcases hkk with h | h <;> rw [h] <;> decide⟩
    · exact ⟨k, hk, by rw [hkg]; decide⟩
  -- the lock: `PtrBytesFrag` because every mapped block is a global's or `argv`'s, not a function's
  have hk : LockF6 μ s0.1 sL.mem := by
    obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := vpre_split hM hba hV
    have hPB := ptrBytesP_vsplit_globals hS ptrOk_argv hini
    refine ⟨ptrBytesOk_of_P (fun _ h => ⟨h.1, h.2.1⟩) μ hPB, FragsIn.of_wf h1.wf,
      ptrBytesFrag_of_P h1.rel hPB fun aid b base k hb hk => ?_⟩
    rcases hback _ _ _ hb with ⟨j, hj, rfl, -⟩ | ⟨-, -, k', hk', -, hkg⟩
    · obtain ⟨-, -, -, gl, -, -, -, hgl, -⟩ := hB j _ (List.getElem?_eq_getElem hj)
      obtain ⟨k', hk', hkk, -⟩ := hKm j gl hgl
      rw [hk'] at hk; cases hk
      rcases hkk with h | h <;> rw [h] <;> decide
    · rw [hk'] at hk; cases hk
      rw [hkg.1]; decide
  have hhp : HeapMalloc sL.mem :=
    fun b k fam hk hh => absurd hh (noHeap_mainSetupL_run m hrun b k fam hk)
  have hss : StackSized μ sL.mem := fun _ b _ k _ hk hs => absurd hs (h6 b k hk)
  -- the placement invariant: globals at their store sizes, `argv` high
  have hplc : RelF6.PlaceInv μ sL.mem := by
    refine ⟨placeSize_of_back hM hbad hGP h1.rel.inj.2 hB fun aid b base hb hn => ?_,
      fun aid b base k ha hb hk => ?_⟩
    · rcases hback _ _ _ hb with ⟨j, hj, h, -⟩ | ⟨ha, -⟩
      · exact ⟨j, hj, h⟩
      · exact absurd ha hn
    · rcases hback _ _ _ hb with ⟨-, -, -, hn⟩ | ⟨-, hs, -⟩
      · exact absurd ha hn
      · exact hAH _ k hs hk
  refine ⟨μ, MemF6.of_memF3 (memF3_of_initF4 h1 h2 h3 h4 h5 h6 h7) hk hA hLA
      (RelF6EntryProof.stackOwned_of_noStack h6) hvc hplc hgl hhp hss, hp, haf, h6, h7, h8,
    globalsLive_of_blk hM h8 hB hKm hP hnp, by rw [hm]; rfl, fun k hk => ?_, fun k hk => ?_,
    by rw [hpl], fun o => by rw [hP]; exact padF4_false hnp _ o, hP,
    ⟨globalsLog_of_blk hM hna hnt hB, globalsAligned_of_vpre hM hba hV, globalsAidInj_of_blk hB⟩,
    EntryConjF4.constGlobals_of_cbgE (constBlocksGlobal_of_init hM h1.rel.inj hB hconst),
    ⟨b2, r2, k2, hb2, hk2, hg2.1, hg2.2.1, hg2.2.2, fun o => by rw [hP]; exact padF4_false hnp _ o⟩,
    h1.rel.inj, hB, fun aid b base hb hu => ?_, hsb⟩
  · rw [hm] at hk; cases hk; rfl
  · rw [hm] at hk; cases hk; exact ⟨rfl, rfl⟩
  · rcases hback _ _ _ hb with ⟨j, hj, h, -⟩ | ⟨-, -, k, hk, -, -, hun⟩
    · exact ⟨j, hj, h⟩
    · simp [Mem.unnamedAt, hk, hun] at hu

/-- **`i32 @main(i32, ptr)`'s entry map, F6**: `EntryLogF4.memF3_init_F4_argc_log4`'s conclusion
with `MemF6` for `MemF3`, at the same `μ0`. `MemF6.addr` excludes `argv`'s ids (`AddrAgreeNoArgv`,
`RelF6Entry.addrLive_entry_argv`); `VFrameCover` at `s0.1` is `AllListed`'s (one frame). The last
conjunct is `argv`'s string (id 2): a mapped, alive, visible, unpadded global block, which is
`MemPtrsEntryF6.memPtrsLive6_entry_argc`'s `hA`. -/
theorem memF6_init_argc_ext {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (hnp : NoInitPad m)
    (hna : ∀ g ∈ q.m_globals,
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none)
    (hnt : GlobalsNoTail q)
    (hbad : ¬ Equiv.Whole.F6.BadPlaceInit q s0) (hGP : Equiv.Whole.GlueF4.GenvPin q s0)
    (hpos : ∀ g ∈ q.m_globals, 0 < SS g.g_typ)
    (hini : ∀ g ∈ q.m_globals, LeafP PtrOk (Equiv.Ops.GInitF4.iniOf g).1)
    (f : FnId) (file : String) (hfile : file = "todo") (o : Orc)
    (ho : ∀ j (hj : j < (Equiv.Whole.F6.initAns6 m s0).length),
      o.int j = (Equiv.Whole.F6.initAns6 m s0)[j])
    (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL))
    (hAH : ArgvBlocksHigh sL.mem) :
    ∃ μ0, MemF6 μ0 s0.1 sL.mem ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      sL.accessFree = true ∧ NoStack sL.mem ∧ PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧
      GlobalsLiveE μ0 m s0.2.2 sL ∧
      (sL.mem.meta? pl.blk).isSome = true ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.kind = .global) ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
      pl.tags = [] ∧ (∀ o, μ0.pad pl.blk o = false) ∧ μ0.pad = padF4 m ∧
      GlueF4.GlobalsLogInv μ0 q s0.2.2 sL.mem ∧ GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem ∧
      (∃ b r k, μ0.ι.blockOf (N.ofNat 2) = some (b, r) ∧ sL.mem.meta? b = some k ∧
        (k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false ∧
        ∀ o, μ0.pad b o = false) ∧
      μ0.ι.Injective ∧ GlobalsBlk μ0 q m s0.2.2 sL.mem ∧
      (∀ aid b base, μ0.ι.blockOf aid = some (b, base) → sL.mem.unnamedAt b = true →
        ∃ j, j < q.m_globals.length ∧ b = j + 1) := by
  obtain ⟨μ0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, -⟩ :=
    memF6_init_argc_ext' hM hba hV hlow hnp hna hnt hbad hGP hpos hini f file hfile o ho pl sL hrun hAH
  exact ⟨μ0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩

/-- `memF6_init_argc_ext` without the map's shape. -/
theorem memF6_init_argc_str {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (hnp : NoInitPad m)
    (hna : ∀ g ∈ q.m_globals,
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none)
    (hnt : GlobalsNoTail q)
    (hbad : ¬ Equiv.Whole.F6.BadPlaceInit q s0) (hGP : Equiv.Whole.GlueF4.GenvPin q s0)
    (hpos : ∀ g ∈ q.m_globals, 0 < SS g.g_typ)
    (hini : ∀ g ∈ q.m_globals, LeafP PtrOk (Equiv.Ops.GInitF4.iniOf g).1)
    (f : FnId) (file : String) (hfile : file = "todo") (o : Orc)
    (ho : ∀ j (hj : j < (Equiv.Whole.F6.initAns6 m s0).length),
      o.int j = (Equiv.Whole.F6.initAns6 m s0)[j])
    (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL))
    (hAH : ArgvBlocksHigh sL.mem) :
    ∃ μ0, MemF6 μ0 s0.1 sL.mem ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      sL.accessFree = true ∧ NoStack sL.mem ∧ PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧
      GlobalsLiveE μ0 m s0.2.2 sL ∧
      (sL.mem.meta? pl.blk).isSome = true ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.kind = .global) ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
      pl.tags = [] ∧ (∀ o, μ0.pad pl.blk o = false) ∧ μ0.pad = padF4 m ∧
      GlueF4.GlobalsLogInv μ0 q s0.2.2 sL.mem ∧ GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem ∧
      (∃ b r k, μ0.ι.blockOf (N.ofNat 2) = some (b, r) ∧ sL.mem.meta? b = some k ∧
        (k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false ∧
        ∀ o, μ0.pad b o = false) := by
  obtain ⟨μ0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, -⟩ :=
    memF6_init_argc_ext hM hba hV hlow hnp hna hnt hbad hGP hpos hini f file hfile o ho pl sL hrun hAH
  exact ⟨μ0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩

/-- `memF6_init_argc_str` without `argv`'s string block. -/
theorem memF6_init_argc {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (hnp : NoInitPad m)
    (hna : ∀ g ∈ q.m_globals,
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none)
    (hnt : GlobalsNoTail q)
    (hbad : ¬ Equiv.Whole.F6.BadPlaceInit q s0) (hGP : Equiv.Whole.GlueF4.GenvPin q s0)
    (hpos : ∀ g ∈ q.m_globals, 0 < SS g.g_typ)
    (hini : ∀ g ∈ q.m_globals, LeafP PtrOk (Equiv.Ops.GInitF4.iniOf g).1)
    (f : FnId) (file : String) (hfile : file = "todo") (o : Orc)
    (ho : ∀ j (hj : j < (Equiv.Whole.F6.initAns6 m s0).length),
      o.int j = (Equiv.Whole.F6.initAns6 m s0)[j])
    (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL))
    (hAH : ArgvBlocksHigh sL.mem) :
    ∃ μ0, MemF6 μ0 s0.1 sL.mem ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      sL.accessFree = true ∧ NoStack sL.mem ∧ PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧
      GlobalsLiveE μ0 m s0.2.2 sL ∧
      (sL.mem.meta? pl.blk).isSome = true ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.kind = .global) ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
      pl.tags = [] ∧ (∀ o, μ0.pad pl.blk o = false) ∧ μ0.pad = padF4 m ∧
      GlueF4.GlobalsLogInv μ0 q s0.2.2 sL.mem ∧ GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem := by
  obtain ⟨μ0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, -⟩ :=
    memF6_init_argc_str hM hba hV hlow hnp hna hnt hbad hGP hpos hini f file hfile o ho pl sL hrun hAH
  exact ⟨μ0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩

end Equiv.Whole.MemF6InitF6
