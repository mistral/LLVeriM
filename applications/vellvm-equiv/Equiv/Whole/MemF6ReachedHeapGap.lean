import Equiv.Whole.OtherIntrMallocAA
import Equiv.Whole.F6FullAAExamples
import Equiv.Whole.GlueF6GeneralAssembly
import Equiv.Whole.RelocSet

/-!
# The full AA relation at a reached state

The generic pieces (any `InF6` program with `CorrP` and no globals):

* `memF6AA_entry0`: at `i32 @main()`'s entry, `MemF6InitF6Ext6.memF6_init_main0_ext6`'s `MemF6` (default
  `Ad`) lifts to `AdAA R relocK` for every `R` (no allocation is mapped), with `PlaceInvR R`.
* `memF6AA_malloc8`: a `malloc(8)` keeps `MemF6 … (AdAA R relocK)` and `PlaceInvR R`
  (`RelF6.Reloc.memF6_mallocAA` at Vellvm's state `malloc8St st y`), split on `nk8 st % 16 = 8`.

On heap_gap.ll, `heap_gap_entryAA` is the reached entry of `@main` with `MemF6 … (AdAA R relocK)`
and `PlaceInvR R` for every `R`; its `¬ BadPlaceInit` premise is proved, not assumed. Then
`heap_gap_reachedAA`: at the `Reach6` position after both `malloc(8)`s, with
`R := (· = aidR)` the relocated block's id, `MemF6 … (AdAA R relocK)`, `PlaceInvR R`,
`F6FullAA.RelocAid x2 aidR`, and `RelocSet μ m = (· = aidR)`. The mutation
(`heap_gap_reached_default_fails`): the same `(μ, m)` pairing is not `MemF6` at the default `Ad`
(`AddrAgreeNoArgv`), since the relocated block's address is Vellvm's plus `relocK`.

LLVM2Lean's memory `m` here is `initModule`'s, `pushFrame`d, then two `Mem.malloc`s at
`Rq6AA`'s answers (the memory of `RelF6.Reloc.memF6_mallocAA`), not a `Module.call` run: only
Vellvm's side is reached ("Vellvm-reached, LLVM2Lean memory constructed").
The `HeapLogAlign` conjunct is not stated here; it is added on top of
`heap_gap_reachedAA`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Equiv.Bridge (MemMap PtrMap VState ValRel)
open Equiv.Corr (CorrP lower)
open Equiv.Fragment (InF6)
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.RelF6 (MemF6 AdAA ArgvAid AddrAgreeNoArgv)
open Equiv.Whole.F6 (Reach6 Entry6 BadPlaceInit)
open Equiv.Whole.GlueF6 (StartsInit6)
open Equiv.Whole.RelF6.Reloc (relocK relocK_eq relocK_lt RelocOk PlaceInvR RelocSet)
open Equiv.Whole.F6Mutations (pId qId mallocI8 nk8 np8 malloc8St bytes8)
open LLVM2Lean.IR (Mem Module St Who M)
open FVM (Orc)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.MemF6ReachedHeapGap

/-! ## Generic: entry and `malloc(8)` at `AdAA` -/

/-- **`MemF6 … (AdAA R relocK)` at `i32 @main()`'s entry**, for every `R`, on an `InF6` program
with `CorrP` and no globals: `memF6_init_main0_ext6`'s `μ0` maps no allocation, so `AdAA`'s
relocated and region conjuncts are vacuous (`RelF6.adAA_of_noArgv`, `RegionsR.of_empty`). -/
theorem memF6AA_entry0 (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p) (hc : CorrP p m)
    (hg : (lower p).m_globals = []) (R : N → Prop)
    (e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos) (he : Entry6 p e)
    (hbad : ¬ BadPlaceInit (lower p) e.2.2.2.1) (o : Orc) (hs : StartsInit6 m e.2.2.2.1 o)
    (sL : St) (hrun : (letI : Who := Who.main; (LLVM2Lean.IR.initModule m : M Unit)).run o St.init =
      .ret [] (.ok (), sL))
    (σ1 σ2 : state) (va : ptr)
    (hal : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Alloca Equiv.Sim.VInstr.mainVaT 1 none))
        (mkState (Equiv.Sim.VInstr.pushMS e.2.2.2.1.1.state_memory_stack) e.2.2.2.1.1.state_provenance) =
          Ret (σ1, DVALUE_Base (DVALUE_Pointer va)))
    (hst : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Store Equiv.Sim.VInstr.mainVaT
        (DVALUE_Base (DVALUE_Pointer va))
        (canonicalize_agg Equiv.Sim.VInstr.mainVaT (List.map Prod.snd e.2.2.1)))) σ1 = Ret (σ2, ())) :
    ∃ μ0 : MemMap, MemF6 μ0 σ2 sL.mem.pushFrame false (AdAA R relocK) ∧
      PlaceInvR R μ0 sL.mem.pushFrame ∧ (∀ aid, μ0.ι.blockOf aid = none) ∧
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m := by
  obtain ⟨μ0, hM, -, -, -, -, -, hpad, -, -, -, -, hblk, -, -⟩ :=
    Equiv.Whole.MemF6InitF6Ext6.memF6_init_main0_ext6 p m hp hc
      Equiv.Whole.GlueF6GeneralAssembly.back0_leaf
      (Equiv.Whole.GlueF6GeneralAssembly.null0_leaf p m hp hc) e he hbad o hs sL hrun σ1 σ2 va hal hst
  have hι : ∀ aid, μ0.ι.blockOf aid = none := by
    intro aid
    cases h : μ0.ι.blockOf aid with
    | none => rfl
    | some e =>
      obtain ⟨j, hj, -⟩ := hblk aid e.1 e.2 h
      rw [hg] at hj; exact absurd hj (Nat.not_lt_zero _)
  have hA : AdAA R relocK μ0.ι sL.mem.pushFrame :=
    Equiv.Whole.RelF6.adAA_of_noArgv (fun aid e hb => by rw [hι aid] at hb; cases hb) hM.addr
      (Equiv.Whole.RelF6.Reloc.RegionsR.of_empty hι)
  exact ⟨μ0, { hM with addr := hA }, Equiv.Whole.RelF6.AdAA.placeInvR hA hM.place, hι, hpad⟩

/-- `malloc(8)`'s Vellvm argument. -/
abbrev x8 : Vellvm.Numeric.Integers.bit_int 64 :=
  Vellvm.Semantics.VellvmIntegers.repr
    (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8)))

/-- **A `malloc(8)` keeps `MemF6 … (AdAA R relocK)` and `PlaceInvR R`**, at Vellvm's post-state
`(malloc8St st y).1`, LLVM2Lean's `malloc` answered `mallocAnsAA c` (`Rq6AA`'s answer at the head,
`c = nk8 st`). `RelF6.Reloc.memF6_mallocAA` at size 8. -/
theorem memF6AA_malloc8 {R : N → Prop} {μ : MemMap} {st : FusedS} {m : Mem} (y : raw_id)
    (hM : MemF6 μ st.1 m false (AdAA R relocK)) (hP : PlaceInvR R μ m)
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) (hpad : μ.PadOf gs)
    (hRc : R (np8 st) ↔ (nk8 st).toInt % 16 = 8)
    (hok : if (nk8 st).toInt % 16 = 8 then RelocOk st.1 8 (nk8 st).toInt
      else Equiv.Whole.F6.PlaceOk st.1 8 Equiv.Whole.F6.mallocAlignL (nk8 st).toInt)
    (hna : ¬ ArgvAid (np8 st)) :
    ∃ (m' : Mem) (q : LLVM2Lean.IR.Ptr),
      m.malloc .malloc 8 Equiv.Whole.F6.mallocAlignL true
        (Equiv.Whole.F6OracleAA.mallocAnsAA (nk8 st).toInt) = .ok (q, m') ∧
      μ.ι.blockOf (np8 st) = none ∧ q ≠ LLVM2Lean.IR.Ptr.null ∧
      μ.Le (μ.extend (np8 st) q.blk (nk8 st) 8) ∧
      MemF6 (μ.extend (np8 st) q.blk (nk8 st) 8) (malloc8St st y).1 m' false (AdAA R relocK) ∧
      PlaceInvR R (μ.extend (np8 st) q.blk (nk8 st) 8) m' ∧
      (∃ k, m'.meta? q.blk = some k ∧ k.kind = .heap .malloc) ∧
      q = ⟨m.blocks.size, 0, []⟩ ∧ (∀ b, b ≠ m.blocks.size → m'.meta? b = m.meta? b) ∧
      ValRel (μ.extend (np8 st) q.blk (nk8 st) 8).ι Equiv.Ops.ptrT
        (Equiv.Ops.vptr (nk8 st, some [np8 st])) (.ptr (.val q)) := by
  have hr : Equiv.Ops.runMemE (handle_malloc [.DVALUE_I 64 x8] 8) st.1 =
      .raise_ret ((malloc8St st y).1, (nk8 st, some [np8 st])) := by
    rw [Equiv.Ops.handle_malloc_I, Equiv.Ops.runMemE_malloc_bytes]; rfl
  have hn : (8 : Nat) = (Vellvm.Numeric.Integers.unsigned 64 x8).toInt.toNat := by
    with_unfolding_all decide
  have hmax : (8 : Nat) < Mem.maxAlloc := by decide
  have hkL : ∃ m' k, m.malloc .malloc 8 Equiv.Whole.F6.mallocAlignL true
      (if (nk8 st).toInt % 16 = 8 then (nk8 st).toInt.toNat + relocK else (nk8 st).toInt.toNat) =
        .ok (⟨m.blocks.size, 0, []⟩, m') ∧ m'.meta? m.blocks.size = some k ∧ k.kind = .heap .malloc ∧
        (∀ b, b ≠ m.blocks.size → m'.meta? b = m.meta? b) := by
    by_cases h8 : (nk8 st).toInt % 16 = 8
    · rw [ite_eq_left h8] at hok; rw [ite_eq_left h8]
      obtain ⟨m', k, hL, hk, -, -, -, hkind, hpres, -⟩ := Equiv.Whole.RelF6.Reloc.malloc_eq_reloc
        (hP.toRelocHyp hM.inv hM.nc hM.vab hM.addr.1 hM.addr.2.1) hok hmax
      exact ⟨m', k, hL, hk, hkind, hpres⟩
    · rw [ite_eq_right h8] at hok; rw [ite_eq_right h8]
      obtain ⟨m', k, hL, hk, -, -, -, hkind, hpres, -⟩ :=
        Equiv.Whole.RelF6.Reloc.malloc_eq_vellvmAA hM hP hok hmax
      exact ⟨m', k, hL, hk, hkind, hpres⟩
  obtain ⟨m', k, hL, hk, hkind, hpres⟩ := hkL
  obtain ⟨aid, addr, haid, hv, hqn, hle, hM', hP', hval⟩ :=
    Equiv.Whole.RelF6.Reloc.memF6_mallocAA hM hP gs hpad 64 x8 8 hn (by decide) hmax rfl hRc hok hna
      hr hL
  cases hv
  exact ⟨m', _, by unfold Equiv.Whole.F6OracleAA.mallocAnsAA; exact hL, haid, hqn, hle, hM', hP',
    ⟨k, hk, hkind⟩, rfl, hpres, hval⟩

/-! ## heap_gap.ll -/

section heapgap
open Equiv.Whole.F6Corpus (heap_gapP heap_gapM heap_gapV lower_heap_gap inF6_heap_gap corrP_heap_gap)
open Equiv.Whole.F6Mutations (hg_facts hgDf hgB0 modF4_hg)
open Equiv.Sim.VInstr (mainArgs)

set_option maxRecDepth 100000 in
/-- **heap_gap.ll's `@main` entry at `AdAA`**: a `Reach6` entry position `x` (code `hgB0`'s), and
LLVM2Lean's memory `m0` after `initModule` and `@main`'s frame at an oracle starting with
`initAns6`, with `MemF6 … (AdAA R relocK)` and `PlaceInvR R` for every `R` (`memF6AA_entry0`).
AddrAdmissible's initialisation arm (`¬ BadPlaceInit`) is proved here: no global, `@main`'s address
is below `lowBound`, and the `malloc` declaration is an intrinsic, absent from the environment. -/
theorem heap_gap_entryAA : ∃ (F : FTab) (x : VPos) (m0 : Mem),
    Reach6 heap_gapP F x ∧ x.top.code = hgB0.blk_code ∧ x.top.va.isSome ∧
    Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1)
      (Equiv.Ops.MemInvInitF4.lowBound (lower heap_gapP) + 13) ∧
    ∀ R : N → Prop, ∃ μ0 : MemMap, MemF6 μ0 x.st.1 m0 false (AdAA R relocK) ∧ PlaceInvR R μ0 m0 ∧
      (∀ aid, μ0.ι.blockOf aid = none) ∧ μ0.pad = Equiv.Ops.MemInvInitF4.padF4 heap_gapM := by
  obtain ⟨hdf, hgl, hfind, hargs, -⟩ := hg_facts
  have hM := modF4_hg
  have hba : mcfg_block_addresses (lower heap_gapP) = [] := by rw [lower_heap_gap]; decide +kernel
  have hni : ∀ d ∈ (lower heap_gapP).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false := by
    rw [lower_heap_gap]; decide +kernel
  have hdin : ∀ d ∈ (lower heap_gapP).m_declarations,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true := by
    rw [lower_heap_gap]; decide +kernel
  have hglob : (lower heap_gapP).m_globals = [] := by rw [lower_heap_gap, hgl]
  have hdefs : (lower heap_gapP).m_definitions = [hgDf] := by rw [lower_heap_gap, hdf]
  have hmain : hgDf ∈ (lower heap_gapP).m_definitions := by rw [hdefs]; exact List.mem_singleton_self _
  have hn : dc_name (df_prototype hgDf) = Name (string.ofString "main") := by
    rw [Equiv.Sim.VMainF1.main_str]; unfold hgDf heap_gapV; rfl
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, hintr, -, -, hA, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [heap_gapP] []) (lower heap_gapP) hgDf
      rfl hba hM.nodup hni (by rw [hglob]; decide) (by rw [hglob]; decide) Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := Equiv.Sim.VInstr.va_ok
    (mkState (Equiv.Sim.VInstr.pushMS s0.1.state_memory_stack) s0.1.state_provenance)
    (Z.ofInt 8, some [N.ofNat 1]) s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : Equiv.Whole.runV heap_gapP = interpreter [string.ofString "todo"] (link_all [heap_gapP] []) :=
    congrArg (fun a => interpreter [a] (link_all [heap_gapP] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args hgDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  let x0 : VPos := ⟨Equiv.Whole.RunHypF3.entryFrm hgDf hgB0 (some va), [],
    Equiv.Sim.VInstr.callStV s0 σ2 [], fun _ => none⟩
  have he : Equiv.Whole.RunHypF3.VMainEntry (lower heap_gapP) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨hgDf, hgB0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain, hn, hfv, hfind, hcomb,
      hal', hst, rfl⟩
  have hG : Equiv.Whole.GlueF4.GenvPin (lower heap_gapP) s0 := Equiv.Whole.GlueF4.genvPin_F4 hM hba hV
  have hP4 : Equiv.Whole.GlueF4.PinF4 (lower heap_gapP) F s0 (mainArgs (Z.ofInt 8, some [N.ofNat 1])) :=
    ⟨hV, ⟨hnull_, htab_⟩, hlib_, rfl⟩
  have hE : Entry6 heap_gapP (F, fv, mainArgs (Z.ofInt 8, some [N.ofNat 1]), s0, x0) :=
    ⟨hrv ▸ h1, he, .inr ⟨Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV, hV⟩, hG, ⟨_, rfl⟩, hP4⟩
  have hR : Reach6 heap_gapP F x0 :=
    ⟨fv, _, s0, x0, hrv ▸ h1, he, .refl _, .inr ⟨Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV, hV⟩, hG,
      ⟨_, rfl⟩, hP4⟩
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre hM hba hV
  have hlb : Equiv.Ops.MemInvInitF4.lowBound (lower heap_gapP) < 2 ^ 20 := by
    rw [lower_heap_gap]; decide +kernel
  -- AddrAdmissible's initialisation arm
  have hbad : ¬ BadPlaceInit (lower heap_gapP) s0 := by
    rintro (⟨pre, g, post, -, -, -, -, hg, -⟩ | ⟨f, fv', c, aid, hf, hl, hp, hbad⟩)
    · rw [hglob] at hg; simp at hg
    · rcases hf with hf | hf
      · rw [hdefs] at hf
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hf
        subst hf
        have hi := hni _ hmain
        have hm : (dc_name (df_prototype hgDf), DTYPE_Base DTYPE_Pointer) ∈
            Equiv.Ops.MainEntryF4.declTab ((lower heap_gapP).m_declarations ++
              (lower heap_gapP).m_definitions.map df_prototype) ++
            Equiv.Ops.MainEntryF4.globTab (lower heap_gapP).m_globals := by
          apply List.mem_append_left
          unfold Equiv.Ops.MainEntryF4.declTab
          exact List.mem_map.2 ⟨df_prototype hgDf, List.mem_filter.2
            ⟨List.mem_append_right _ (List.mem_map.2 ⟨hgDf, hmain, rfl⟩), by rw [hi]; rfl⟩, rfl⟩
        obtain ⟨c', aid', hl', hpos, -, -, how⟩ := hA.2.2.1 _ hm
        rw [hl'] at hl
        cases hl
        simp only [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        obtain ⟨mb, hmb⟩ := how 0 (by decide +kernel)
        have hlt := (hK _ _ hmb).2
        simp only [Z.toInt_ofInt] at hlt
        have htop : LLVM2Lean.IR.Mem.layout.top = 2 ^ 47 := by decide
        rcases hbad with h | h
        · unfold Equiv.Whole.F6.argvLow at h; omega
        · exact h ⟨by omega, Nat.mod_one _, by rw [htop]; omega⟩
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hf
        rw [hintr d hd (hdin d hd)] at hl
        cases hl
  let o : Orc := ⟨fun j => (Equiv.Whole.F6.initAns6 heap_gapM s0).getD j 0, fun _ => 0⟩
  have hs : StartsInit6 heap_gapM s0 o := fun j hj => by simp [o, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  obtain ⟨sL, hrun⟩ :=
    (Equiv.Whole.GlueF6GeneralAssembly.lRet6_leaf heap_gapP heap_gapM inF6_heap_gap corrP_heap_gap).1 o
  refine ⟨F, x0, sL.mem.pushFrame, hR, rfl, rfl,
    Equiv.Whole.F6Mutations.keysBelow_va (by unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _ hK hal' hst,
    fun R => ?_⟩
  have hg : (lower heap_gapP).m_globals = [] := hglob
  exact memF6AA_entry0 heap_gapP heap_gapM inF6_heap_gap corrP_heap_gap hg R _ hE hbad o hs sL hrun
    σ1 σ2 va hal' hst

/-- heap_gap.ll has no global, so `padF4` allows no padding. -/
theorem padF4_hg (b : LLVM2Lean.IR.BlockId) (o : Nat) :
    Equiv.Ops.MemInvInitF4.padF4 heap_gapM b o = false := by
  have h : heap_gapM.globals.toList = [] := by decide +kernel
  cases b with
  | zero => rfl
  | succ j => unfold Equiv.Ops.MemInvInitF4.padF4; rw [h]; rfl

theorem padOf_hg {μ : MemMap} (h : μ.pad = Equiv.Ops.MemInvInitF4.padF4 heap_gapM) : μ.PadOf [] := by
  intro b o hb; rw [h, padF4_hg] at hb; cases hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **The full AA relation at a reached state of heap_gap.ll**.
At the `Reach6` position `x` after both `malloc(8)`s (code `ptrtoint %p :: ptrtoint %q :: …`),
with `R := (· = aidR)`, `aidR` the relocated block's id (`8 mod 16`; the first block if Vellvm's
first address is `8 mod 16`, else the second, `nk8_after`): `MemF6 μ x.st.1 m false (AdAA R relocK)`,
`PlaceInvR R μ m`, `F6FullAA.RelocAid x aidR`, `aidR` mapped at a `heap .malloc` block, and
`RelocSet μ m` is exactly `R`. `m` is `initModule`'s memory, `pushFrame`d, then two `Mem.malloc`s
answered `mallocAnsAA` (the `Rq6AA` answers). Only Vellvm's side is reached: `m` is constructed and
existential, and this statement does not tie it to an LLVM2Lean run of heap_gap. Cite it as
"Vellvm-reached, LLVM2Lean memory constructed", not as a reached pair. -/
theorem heap_gap_reachedAA : ∃ (F : FTab) (x : VPos) (aidR : N) (μ : MemMap) (m : Mem)
    (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta),
    Reach6 heap_gapP F x ∧
    (∃ m3 m4 c, x.top.code = Equiv.Whole.AASinkExamples.p2i Equiv.Whole.AASinkExamples.aId pId m3 ::
      Equiv.Whole.AASinkExamples.p2i Equiv.Whole.AASinkExamples.bId qId m4 :: c) ∧
    MemF6 μ x.st.1 m false (AdAA (· = aidR) relocK) ∧ PlaceInvR (· = aidR) μ m ∧
    Equiv.Whole.F6FullAA.RelocAid x aidR ∧ ¬ ArgvAid aidR ∧
    μ.ι.blockOf aidR = some (b, base) ∧ base.toInt % 16 = 8 ∧ m.meta? b = some k ∧
    k.kind = .heap .malloc ∧ (∀ aid, RelocSet μ m aid ↔ aid = aidR) := by
  obtain ⟨F, x, m0, hR, hx, -, hK, hAA⟩ := heap_gap_entryAA
  obtain ⟨m1, m2, m3, m4, c, hcode, hm1, hm2⟩ := Equiv.Whole.AASinkExamples.hg_code
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 ::
      Equiv.Whole.AASinkExamples.p2i Equiv.Whole.AASinkExamples.aId pId m3 ::
      Equiv.Whole.AASinkExamples.p2i Equiv.Whole.AASinkExamples.bId qId m4 :: c := by rw [hx, hcode]
  have st1 := Equiv.Whole.AASinkExamples.vstep6_malloc8 (lower heap_gapP) F x pId m1 hm1 _ hxc
  let x1 := Equiv.Whole.AASinkExamples.mallocPos x pId (mallocI8 qId m2 ::
    Equiv.Whole.AASinkExamples.p2i Equiv.Whole.AASinkExamples.aId pId m3 ::
    Equiv.Whole.AASinkExamples.p2i Equiv.Whole.AASinkExamples.bId qId m4 :: c)
  have st2 := Equiv.Whole.AASinkExamples.vstep6_malloc8 (lower heap_gapP) F x1 qId m2 hm2 _ rfl
  let x2 := Equiv.Whole.AASinkExamples.mallocPos x1 qId
    (Equiv.Whole.AASinkExamples.p2i Equiv.Whole.AASinkExamples.aId pId m3 ::
      Equiv.Whole.AASinkExamples.p2i Equiv.Whole.AASinkExamples.bId qId m4 :: c)
  have hR1 : Reach6 heap_gapP F x1 := Equiv.Whole.F6Mutations.Reach6.steps hR (.step st1 (.refl _))
  have hR2 : Reach6 heap_gapP F x2 := Equiv.Whole.F6Mutations.Reach6.steps hR1 (.step st2 (.refl _))
  have hna0 : ¬ ArgvAid (np8 x.st) :=
    Equiv.Whole.AllocaSimGlueF6.not_argvAid_next (Equiv.Whole.AllocaSimGlueF6.provGe2_reach6 hR)
  have hna1 : ¬ ArgvAid (np8 x1.st) :=
    Equiv.Whole.AllocaSimGlueF6.not_argvAid_next (Equiv.Whole.AllocaSimGlueF6.provGe2_reach6 hR1)
  have hne : np8 x1.st ≠ np8 x.st := Equiv.Whole.AASinkExamples.np8_malloc8 x.st pId
  have ha : (nk8 x1.st).toInt = (nk8 x.st).toInt + 8 := Equiv.Whole.F6Mutations.nk8_after x.st pId
  have hd : (8 : Int) ∣ (nk8 x.st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  have hlb : Equiv.Ops.MemInvInitF4.lowBound (lower heap_gapP) < 2 ^ 20 := by
    rw [lower_heap_gap]; decide +kernel
  have hnk := (Equiv.Ops.MemInvInitF4.nextKey_le (by omega) hK 8).2
  have h8 : (8 : N).toNat = 8 := rfl
  rw [h8] at hnk
  have hnk' : (nk8 x.st).toInt ≤ (Equiv.Ops.MemInvInitF4.lowBound (lower heap_gapP) + 13 : Nat) + 8 := hnk
  have hk := relocK_eq
  have hA : Equiv.Whole.F6.argvLow = 2 ^ 46 := rfl
  have h0 : 0 ≤ (nk8 x.st).toInt := Int.le_of_lt (Equiv.Sim.VMainF1.next_key_pos _ _)
  -- the two `malloc(8)`s, at `R := (· = aidR)`
  have two : ∀ aidR : N, (aidR = np8 x.st ∨ aidR = np8 x1.st) →
      ((np8 x.st = aidR) ↔ (nk8 x.st).toInt % 16 = 8) →
      ((np8 x1.st = aidR) ↔ (nk8 x1.st).toInt % 16 = 8) →
      (if (nk8 x.st).toInt % 16 = 8 then RelocOk x.st.1 8 (nk8 x.st).toInt
        else Equiv.Whole.F6.PlaceOk x.st.1 8 Equiv.Whole.F6.mallocAlignL (nk8 x.st).toInt) →
      (if (nk8 x1.st).toInt % 16 = 8 then RelocOk x1.st.1 8 (nk8 x1.st).toInt
        else Equiv.Whole.F6.PlaceOk x1.st.1 8 Equiv.Whole.F6.mallocAlignL (nk8 x1.st).toInt) →
      ∃ (μ : MemMap) (m : Mem) (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta),
        MemF6 μ x2.st.1 m false (AdAA (· = aidR) relocK) ∧ PlaceInvR (· = aidR) μ m ∧
        μ.ι.blockOf aidR = some (b, base) ∧ base.toInt % 16 = 8 ∧ m.meta? b = some k ∧
        k.kind = .heap .malloc ∧ (∀ aid, RelocSet μ m aid ↔ aid = aidR) := by
    intro aidR hR01 hRc0 hRc1 hok0 hok1
    obtain ⟨μ0, hM0, hP0, hι0, hpad0⟩ := hAA (· = aidR)
    obtain ⟨mA, qA, -, -, -, -, hMA, hPA, ⟨kA, hkA, hkindA⟩, hqA, -, -⟩ :=
      memF6AA_malloc8 pId hM0 hP0 [] (padOf_hg hpad0) hRc0 hok0 hna0
    obtain ⟨mB, qB, -, -, -, -, hMB, hPB, ⟨kB, hkB, hkindB⟩, hqB, hpresB, -⟩ :=
      memF6AA_malloc8 (st := x1.st) qId hMA hPA [] (padOf_hg hpad0) hRc1 hok1 hna1
    have hAB : qA.blk ≠ mA.blocks.size := by
      intro h; rw [h, LLVM2Lean.IR.MemInst.meta?_size_none] at hkA; cases hkA
    have hkA' : mB.meta? qA.blk = some kA := by rw [hpresB _ hAB]; exact hkA
    have hkB' : mB.meta? qB.blk = some kB := hkB
    let μ2 := (μ0.extend (np8 x.st) qA.blk (nk8 x.st) 8).extend (np8 x1.st) qB.blk (nk8 x1.st) 8
    have hRS : ∀ aid, RelocSet μ2 mB aid ↔ aid = aidR := by
      intro aid
      constructor
      · rintro ⟨b, base, k, hb, hk, -, h8⟩
        simp only [μ2, Equiv.Bridge.MemMap.extend] at hb
        split at hb
        · rename_i he; subst he
          simp only [Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨-, rfl⟩ := hb
          exact hRc1.2 h8
        · split at hb
          · rename_i _ he; subst he
            simp only [Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨-, rfl⟩ := hb
            exact hRc0.2 h8
          · rw [hι0] at hb; cases hb
      · rintro rfl
        rcases hR01 with he | he
        · refine ⟨qA.blk, nk8 x.st, kA, ?_, hkA', hkindA, hRc0.1 he.symm⟩
          simp only [μ2, Equiv.Bridge.MemMap.extend]
          rw [ite_eq_right (by rw [he]; exact fun h => hne h.symm), ite_eq_left he]
        · refine ⟨qB.blk, nk8 x1.st, kB, ?_, hkB', hkindB, hRc1.1 he.symm⟩
          simp only [μ2, Equiv.Bridge.MemMap.extend]
          rw [ite_eq_left he]
    rcases hR01 with he | he
    · refine ⟨μ2, mB, qA.blk, nk8 x.st, kA, hMB, hPB, ?_, hRc0.1 he.symm, hkA', hkindA, hRS⟩
      simp only [μ2, Equiv.Bridge.MemMap.extend]
      rw [ite_eq_right (by rw [he]; exact fun h => hne h.symm), ite_eq_left he]
    · refine ⟨μ2, mB, qB.blk, nk8 x1.st, kB, hMB, hPB, ?_, hRc1.1 he.symm, hkB', hkindB, hRS⟩
      simp only [μ2, Equiv.Bridge.MemMap.extend]
      rw [ite_eq_left he]
  by_cases h16 : (16 : Int) ∣ (nk8 x.st).toInt
  · -- the second block is relocated
    have hr1 : (nk8 x1.st).toInt % 16 = 8 := by rw [ha]; omega
    have hr0 : ¬ (nk8 x.st).toInt % 16 = 8 := by omega
    have hp0 := Equiv.Whole.OtherIntrMallocAA.placeOk_nk8 x.st (by omega) (by rw [hA]; omega)
    have hp1 := Equiv.Whole.OtherIntrMallocAA.relocOk_nk8 x1.st hr1 (by rw [ha]; omega)
    obtain ⟨μ, m, b, base, k, hM, hP, hb, hbase, hk, hkind, hRS⟩ := two (np8 x1.st) (.inr rfl)
      ⟨fun h => absurd h hne.symm, fun h => absurd h hr0⟩ ⟨fun _ => hr1, fun _ => rfl⟩
      (by rw [ite_eq_right hr0]; exact hp0) (by rw [ite_eq_left hr1]; exact hp1)
    refine ⟨F, x2, np8 x1.st, μ, m, b, base, k, hR2, ⟨m3, m4, c, rfl⟩, hM, hP, ?_, hna1, hb, hbase,
      hk, hkind, hRS⟩
    refine Equiv.Whole.F6FullAAExamples.relocAid_mLog _ _ (nk8 x1.st) ?_ (by rw [ha]; omega)
      (by rw [ha]; omega)
    show (if np8 x1.st = np8 x1.st then _ else _) = _
    rw [ite_eq_left rfl]
  · -- the first block is relocated
    have hr0 : (nk8 x.st).toInt % 16 = 8 := by omega
    have hr1 : ¬ (nk8 x1.st).toInt % 16 = 8 := by rw [ha]; omega
    have hp0 := Equiv.Whole.OtherIntrMallocAA.relocOk_nk8 x.st hr0 (by omega)
    have hp1 := Equiv.Whole.OtherIntrMallocAA.placeOk_nk8 x1.st (by rw [ha]; omega) (by rw [ha, hA]; omega)
    obtain ⟨μ, m, b, base, k, hM, hP, hb, hbase, hk, hkind, hRS⟩ := two (np8 x.st) (.inl rfl)
      ⟨fun _ => hr0, fun _ => rfl⟩ ⟨fun h => absurd h hne, fun h => absurd h hr1⟩
      (by rw [ite_eq_left hr0]; exact hp0) (by rw [ite_eq_right hr1]; exact hp1)
    refine ⟨F, x2, np8 x.st, μ, m, b, base, k, hR2, ⟨m3, m4, c, rfl⟩, hM, hP, ?_, hna0, hb, hbase,
      hk, hkind, hRS⟩
    refine Equiv.Whole.F6FullAAExamples.relocAid_mLog _ _ (nk8 x.st) ?_ hd h16
    show (if np8 x.st = np8 x1.st then _ else if np8 x.st = np8 x.st then _ else _) = _
    rw [ite_eq_right (Ne.symm hne), ite_eq_left rfl]

/-- **Mutation** (the default `Ad`): at a relocated block (`RelocAgree`'s `base + relocK`), the
default address agreement `AddrAgreeNoArgv` fails: it would put the block at Vellvm's `base`, and
`relocK` is not `0` modulo `2^64`. -/
theorem not_addrAgreeNoArgv_of_reloc {R : N → Prop} {ι : PtrMap} {m : Mem} {aid : N}
    {b : LLVM2Lean.IR.BlockId} {base : Z} {k : LLVM2Lean.IR.BlockMeta}
    (hA : AdAA R relocK ι m) (hR : R aid) (hna : ¬ ArgvAid aid) (hb : ι.blockOf aid = some (b, base))
    (hk : m.meta? b = some k) : ¬ AddrAgreeNoArgv ι m := fun h => by
  have h1 := hA.2.1 aid b base k hR hb hk
  have h2 := h aid b base k hna hb hk
  rw [h1] at h2
  have h4 := congrArg BitVec.toNat h2
  simp only [BitVec.toNat_ofInt] at h4
  have hK : relocK = 70385924046856 := by rw [relocK_eq]
  rw [hK] at h4
  omega

/-- **Mutation of `heap_gap_reachedAA`**: the same `(μ, m)` pairing is not `MemF6` at the default
`Ad` (`AddrAgreeNoArgv`, `MemF6`'s default), since LLVM2Lean's relocated block is at Vellvm's
address plus `relocK`. This is about the given `μ`, not about every `μ'`. -/
theorem heap_gap_reached_default_fails : ∃ (F : FTab) (x : VPos) (aidR : N) (μ : MemMap) (m : Mem),
    Reach6 heap_gapP F x ∧ MemF6 μ x.st.1 m false (AdAA (· = aidR) relocK) ∧
    Equiv.Whole.F6FullAA.RelocAid x aidR ∧ ¬ MemF6 μ x.st.1 m false := by
  obtain ⟨F, x, aidR, μ, m, b, base, k, hR, -, hM, -, hRA, hna, hb, -, hk, -, -⟩ := heap_gap_reachedAA
  exact ⟨F, x, aidR, μ, m, hR, hM, hRA, fun h =>
    not_addrAgreeNoArgv_of_reloc hM.addr rfl hna hb hk h.addr⟩

end heapgap

end Equiv.Whole.MemF6ReachedHeapGap
