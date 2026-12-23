import Equiv.Ops.MemInvInitF4V
import Equiv.Ops.MemInvInitF4A
import Equiv.Ops.MemInvInitF4N
import Equiv.Ops.MemInvInitF4R

/-!
# `MemInv` at `@main`'s entry for F4 modules

F4 modules have globals (with F2-atom initialisers at byte-sized memory types, `GInitF4`) and
declarations. At `@main`'s call the two sides have allocated:

* **Vellvm** (`interpreter ["todo"]`, from `initial_state`): `build_main_args ["todo"]` (ids 1 and
  2, `MemInvInitMain.ArgsBytes`), then `build_global_environment q`
  (`MainEntryF4Main.build_env_split`): one pointer-sized slot per non-intrinsic declaration and
  definition, one block per global (`VAllocs`), then one initialiser store per global (`VStores`).
* **LLVM2Lean** (`St.init`): `initModule` — one `allocGlobal` per global, code blocks for the
  functions, declarations and block labels (size 0), the address table, then one `initGlobal` per
  global; for `i32 @main(i32, ptr)` then `argvSetup`'s two blocks (`Sim/LCfg.argvSetupL`).

The pairing:
* the declaration and definition slots stay **Vellvm-only** (`MemInv.alloca_vonly_global`) and
  LLVM2Lean's code blocks unmapped (`MemInv.alloc_func_unmapped`), as in F3 (function pointers are
  not related at the entry; D-0041);
* the globals' blocks are paired in order (`memInv_loops` on the globals' suffix of Vellvm's
  `VAllocs` against `GAllocs`, the identity permutation), `μ.size` the store size, the block
  `allocSize` (`allocSize_le_two_mul_storeSize` gives `SizeBound`);
* the initialiser stores are paired one by one (`MemInv.init_store` along `VStores`); `μ.pad` is
  chosen up front as the globals' types' padding at their blocks (its `hpad`);
* `argv` and its string, for the argc form, are paired late (`MemInvInitMain.argv_pair`) after
  `initModule`.

Premise **`GlobalsLow`**: each global's Vellvm address `a` has
`a + 2·store size < 2^63`, so the paired LLVM2Lean block stays below `2^63` (`VAddrBound`).

Parts: `MemInvInitF4V.vpre_split` (Vellvm's run cut into allocations and stores),
`MemInvInitF4A.memInv_core` (the pairing), `MemInvInitF4N` (initialisers; `NoCopy`/`NoStack`/`NoFrag`),
`MemInvInitF4R.argv_pair_mapped` (`argv` over a mapped memory); `post_init` assembles them at
`initModule`'s end memory.

Results (every oracle; conditional on the LLVM2Lean run, whose `allocGlobal`s can fail; `μ0`
existential):
* **`memInv_init_F4_main0`** (`i32 @main()`): Vellvm's state after `build_main_args` and
  `build_global_environment` (`s0`) against `initModule`'s end state `sL`:
  `MemInv ∧ SizeBound ∧ NoCopy ∧ PtrFragCanon ∧ VAddrBound ∧ NoStack ∧ PadG ∧ GlobalsRel`.
* **`memInv_init_F4_argc`** (`i32 @main(i32, ptr)`, file `"todo"`, H13): the same against
  `mainSetupL`'s end state, plus `PtrRel μ0.ι (8, some [1]) (.val pl)` for `argv`.

`memInv_init_F4_main0_blk`/`_argc_blk` add `GlobalsBlk` (each global's block, `μ.size` and
alignment), from which `MemInvInitF4Log` derives the globals' Bad-log entries (`GlobalsLog`).

The F4 lock (`GlueF4.e1ok_main0_F4`) takes the main0 form after `@main`'s push: the
glue gets it from `memInv_init_F4_main0` and `MemInvInitMain.main_varargs_F3` (as for F3); the
`@main` push slice is in `MemEntryMain.lean`.

Both locks (F3 and F4) also take `s1.accessFree = true`. It is not a conjunct here: it is
`MemInvInitF4Free.initModule_accessFree` (main0) and `mainSetupL_accessFree` (argc), from the
same run equation and `heval_of hM`.

`GlobalsRel` is a local copy of `GlueF4.GlobalsInv`; `PadG` is
`InstrF3.MemF3.padG`'s statement.
-/

namespace Equiv.Ops.MemInvInitF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Corr (atomD2)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-! ## Assembly helpers -/

theorem forall2_length {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : Equiv.Corr.Forall2 R as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem empty_blocks_size : Mem.empty.blocks.size = 1 := rfl

/-- Global `j`'s block after `initModule`: block `j + 1`, at offset 0, of its `allocSize`, not a
stack block. -/
theorem meta_glob {m : Module} {ps : List Ptr} {mG mC mI : Mem}
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain mC (m.globals.toList.zip ps) mI)) {j : Nat}
    (hj : j < m.globals.toList.length) :
    ∃ k, mI.meta? (j + 1) = some k ∧ k.size = (m.globals.toList[j]).ty.allocSize ∧
      k.kind ≠ .stack ∧ ps[j]? = some ⟨j + 1, 0, []⟩ := by
  letI : Who := Who.main
  obtain ⟨-, hsz, -, hi⟩ := hG.blocks
  obtain ⟨hp, x, hpj, hmeta⟩ := hi j hj
  rw [empty_blocks_size] at hpj hmeta hsz
  have hF' := hF.meta?_old.2 (1 + j) (by rw [hsz]; omega)
  refine ⟨_, by rw [hI.meta?, Nat.add_comm, hF', hmeta], rfl, ?_, ?_⟩
  · dsimp only; split <;> simp
  · rw [List.getElem?_eq_getElem hp, hpj, Nat.add_comm]

/-- The values of the initialisers are defined (`initModule_run_inv`'s `heval`). -/
theorem heval_of {q : mcfg dtyp} {m : Module} (hM : ModF4 q m) :
    ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v := by
  intro g hg c hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  have hlen := forall2_length hM.globals
  obtain ⟨c', w, hc', hw, -⟩ := global_init hM PtrMap.empty
    (List.getElem?_eq_getElem (hlen ▸ hj)) (List.getElem?_eq_getElem hj)
  rw [hc] at hc'; cases hc'
  exact ⟨w, hw⟩

/-- **Each global's block at the entry** (for `MemInvInitF4Log.GlobalsLog`): global `i`'s Vellvm
pointer `(base, some [aid])` in `genv`, `aid` mapped to block `i + 1` at `base` with `μ.size` its
store size, and the block's size and alignment are LLVM2Lean's `allocSize` and `Global.blockAlign`
of global `i`. -/
def GlobalsBlk (μ : MemMap) (q : mcfg dtyp) (m : Module) (genv : rmap dvalue) (mem : Mem) : Prop :=
  ∀ (i : Nat) (g : global dtyp), q.m_globals[i]? = some g → ∃ aid base k gl,
    RM.find g.g_ident genv = some (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) ∧
    μ.ι.blockOf aid = some (i + 1, base) ∧ μ.size aid = MainEntryF4.SS g.g_typ ∧
    m.globals.toList[i]? = some gl ∧ mem.meta? (i + 1) = some k ∧ k.align = gl.blockAlign ∧
    k.size = gl.ty.allocSize

/-- **Everything at `initModule`'s end memory `mI`, from a start state `σs`**:
`post_init` over `VSplitG`, with `σs` paired with the empty memory by `μs` (nothing mapped, padding
`padF4 m`) in place of `build_main_args`' state. -/
theorem post_initG_back {q : mcfg dtyp} {m : Module} (hM : ModF4 q m) {σs : VState} {μs : MemMap}
    (h0 : MemInv μs σs Mem.empty) (hun0 : ∀ aid, μs.ι.blockOf aid = none) (hpad0 : μs.pad = padF4 m)
    {g0} (hg0 : Memory_stack_frame_stack (state_memory_stack σs) = .Singleton g0)
    {s0 : FusedS} {sD sA : VState} {ysD ysG : List AllocE} {ws : List (dtyp × (Z × N) × dvalue)}
    (hS : VSplitG q σs s0 sD sA ysD ysG ws)
    (hlow : GlobalsLow q s0.2.2) {ps : List Ptr} {mG mC mI : Mem}
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain mC (m.globals.toList.zip ps) mI)) :
    ∃ μ, MemInv μ s0.1 mI ∧ SizeBound μ mI ∧ NoCopy mI ∧ NoStack mI ∧ NoFrag mI ∧
      PtrFragCanon μ s0.1 mI ∧ VAddrBound μ s0.1 mI ∧ PadG μ mI ∧
      (∀ (i : Nat) (g : global dtyp), q.m_globals[i]? = some g → ∃ pv pl,
        RM.find g.g_ident s0.2.2 = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
        ps[i]? = some pl ∧ PtrRel μ.ι pv (.val pl)) ∧
      (∀ aid, VOnly μs.ι μs.vo aid → VOnly μ.ι μ.vo aid) ∧
      (∃ g, Memory_stack_frame_stack (state_memory_stack s0.1) = .Singleton g) ∧
      GlobalsBlk μ q m s0.2.2 mI ∧ μ.pad = padF4 m ∧
      (∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ j, j < q.m_globals.length ∧ b = j + 1) := by
  obtain ⟨μ, hInv, hD, hpad, hvo⟩ := memInv_coreG hM h0 hun0 hpad0 hg0 hS hG hF hI
  obtain ⟨hnc, hns, hnf⟩ := side_L hM hG hF hI
  have hlen := forall2_length hM.globals
  -- global `j`'s facts, for a mapped id
  have key : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ j y k,
      j < q.m_globals.length ∧ ysG[j]? = some y ∧ aid = y.1 ∧ b = j + 1 ∧ base = y.2.1 ∧
      mI.meta? b = some k ∧ k.kind ≠ .stack ∧ k.size ≤ 2 * μ.size aid ∧
      0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63 := by
    intro aid b base hb
    obtain ⟨j, y, hj, hy, rfl, rfl, rfl⟩ := hD.back _ _ _ hb
    have hjl : j < m.globals.toList.length := hlen ▸ hj
    obtain ⟨k, hk, hks, hkk, -⟩ := meta_glob hG hF hI hjl
    obtain ⟨c, w, -, -, -, hgood, -⟩ := global_init hM μ.ι (List.getElem?_eq_getElem hj)
      (List.getElem?_eq_getElem hjl)
    obtain ⟨y', hy', hlk, hss, hpos⟩ := hS.glob j hj
    rw [hy] at hy'; cases hy'
    have h2 := allocSize_le_two_mul_storeSize (m.globals.toList[j]).ty
    have h3 := hgood.2.1.1
    have h4 := hlow _ (List.getElem_mem hj) _ _ hlk
    rw [(hD.fwd j y hy).2]
    refine ⟨j, y, k, hj, hy, rfl, rfl, rfl, hk, hkk, ?_, hpos, ?_⟩
    · rw [hks, hss]; simp only [MainEntryF4.SS] at *; omega
    · rw [hks]; simp only [MainEntryF4.SS] at *; omega
  refine ⟨μ, hInv, ?_, hnc, hns, hnf, ?_, ⟨?_, hS.zero⟩, ?_, ?_, hvo, hS.single, ?_, hpad,
    fun aid b base hb => ?_⟩
  · intro aid b base k hb hk _
    obtain ⟨j, y, k', -, -, -, -, -, hk', -, hs, -⟩ := key aid b base hb
    rw [hk'] at hk; cases hk; exact hs
  · rintro x1 x2 p1 p2 q' ⟨i, aid, b, base, k, j, as, -, -, -, -, hfr⟩
    exact absurd hfr (hnf _ _ _ _ _)
  · intro aid b base k hb hk
    obtain ⟨j, y, k', -, -, -, -, -, hk', -, -, h1, h2⟩ := key aid b base hb
    rw [hk'] at hk; cases hk; exact ⟨h1, h2⟩
  · intro b o hb
    rw [hpad] at hb
    match b, hb with
    | 0, hb => simp [padF4] at hb
    | j + 1, hb =>
      simp only [padF4] at hb
      split at hb
      · rename_i gl hgl
        obtain ⟨hjl, -⟩ := List.getElem?_eq_some_iff.1 hgl
        obtain ⟨k, hk, -, hkk, -⟩ := meta_glob hG hF hI hjl
        exact ⟨k, hk, hkk⟩
      · cases hb
  · intro i g hg
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hg
    obtain ⟨y, hy, hlk, -, -⟩ := hS.glob i hi
    obtain ⟨-, -, -, -, hpi⟩ := meta_glob hG hF hI (hlen ▸ hi)
    refine ⟨_, _, hlk, hpi, ?_⟩
    have := PtrRel.alloc y.2.1 y.1 (i + 1) y.2.1 (hD.fwd i y hy).1
    simpa using this
  · intro i g hg
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hg
    obtain ⟨y, hy, hlk, hss, -⟩ := hS.glob i hi
    have hil : i < m.globals.toList.length := hlen ▸ hi
    obtain ⟨-, x, hx⟩ := global_block hG hF (List.getElem?_eq_getElem hil)
    obtain ⟨hb, hsz⟩ := hD.fwd i y hy
    refine ⟨y.1, y.2.1, _, _, hlk, hb, hsz.trans hss, List.getElem?_eq_getElem hil,
      by letI : Who := Who.main; rw [hI.meta?]; exact hx, rfl, rfl⟩
  · obtain ⟨j, _y, _k, hj, -, -, hbj, -⟩ := key aid b base hb
    exact ⟨j, hj, hbj⟩

/-- **`post_initG`**: `post_initG_back` without the last conjunct (every mapped allocation is a
global's, block `j + 1`). -/
theorem post_initG {q : mcfg dtyp} {m : Module} (hM : ModF4 q m) {σs : VState} {μs : MemMap}
    (h0 : MemInv μs σs Mem.empty) (hun0 : ∀ aid, μs.ι.blockOf aid = none) (hpad0 : μs.pad = padF4 m)
    {g0} (hg0 : Memory_stack_frame_stack (state_memory_stack σs) = .Singleton g0)
    {s0 : FusedS} {sD sA : VState} {ysD ysG : List AllocE} {ws : List (dtyp × (Z × N) × dvalue)}
    (hS : VSplitG q σs s0 sD sA ysD ysG ws)
    (hlow : GlobalsLow q s0.2.2) {ps : List Ptr} {mG mC mI : Mem}
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain mC (m.globals.toList.zip ps) mI)) :
    ∃ μ, MemInv μ s0.1 mI ∧ SizeBound μ mI ∧ NoCopy mI ∧ NoStack mI ∧ NoFrag mI ∧
      PtrFragCanon μ s0.1 mI ∧ VAddrBound μ s0.1 mI ∧ PadG μ mI ∧
      (∀ (i : Nat) (g : global dtyp), q.m_globals[i]? = some g → ∃ pv pl,
        RM.find g.g_ident s0.2.2 = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
        ps[i]? = some pl ∧ PtrRel μ.ι pv (.val pl)) ∧
      (∀ aid, VOnly μs.ι μs.vo aid → VOnly μ.ι μ.vo aid) ∧
      (∃ g, Memory_stack_frame_stack (state_memory_stack s0.1) = .Singleton g) ∧
      GlobalsBlk μ q m s0.2.2 mI ∧ μ.pad = padF4 m := by
  obtain ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ :=
    post_initG_back hM h0 hun0 hpad0 hg0 hS hlow hG hF hI
  exact ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- **Everything at `initModule`'s end memory `mI`** (both forms): the map of `memInv_core`, with
the entry facts, the globals' pointers related to `ps`, and what `argv_pair_mapped` needs.
`post_initG` from `a4` (`entry_a4`). -/
theorem post_init {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) {ps : List Ptr} {mG mC mI : Mem}
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain mC (m.globals.toList.zip ps) mI)) :
    ∃ μ, MemInv μ s0.1 mI ∧ SizeBound μ mI ∧ NoCopy mI ∧ NoStack mI ∧ NoFrag mI ∧
      PtrFragCanon μ s0.1 mI ∧ VAddrBound μ s0.1 mI ∧ PadG μ mI ∧
      (∀ (i : Nat) (g : global dtyp), q.m_globals[i]? = some g → ∃ pv pl,
        RM.find g.g_ident s0.2.2 = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
        ps[i]? = some pl ∧ PtrRel μ.ι pv (.val pl)) ∧
      VOnly μ.ι μ.vo (N.ofNat 1) ∧ VOnly μ.ι μ.vo (N.ofNat 2) ∧ ArgsBytes s0.1 ∧
      (∃ g, Memory_stack_frame_stack (state_memory_stack s0.1) = .Singleton g) ∧
      GlobalsBlk μ q m s0.2.2 mI ∧ μ.pad = padF4 m := by
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := vpre_split hM hba hV
  obtain ⟨μ0, h0, hun0, hpad0, hv01, hv02, g0, hg0⟩ := entry_a4 (padF4 m)
  obtain ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, h9, hvo, h10, h11, h12⟩ :=
    post_initG hM h0 hun0 hpad0 hg0 hS.toVSplitG hlow hG hF hI
  exact ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, h9, hvo _ hv01, hvo _ hv02, hS.args, h10, h11, h12⟩

/-- **`memInv_init_F4_main0` with the globals' blocks and the map's padding** (`GlobalsBlk`, for
`MemInvInitF4Log.GlobalsLog`; `μ0.pad = padF4 m`, for `MemF3InitF4Live`'s `GlobalPtr`). -/
theorem memInv_init_F4_main0_pad {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL)) :
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsBlk μ0 q m s0.2.2 sL.mem ∧
      μ0.pad = padF4 m := by
  obtain ⟨ps, mG, mC, hG, hF, hps, hI⟩ := initModule_run_inv (heval_of hM) hrun
  obtain ⟨μ, h1, h2, h3, h4, -, h6, h7, h8, h9, -, -, -, -, hB, hP⟩ :=
    post_init hM hba hV hlow hG hF hI
  refine ⟨μ, h1, h2, h3, h6, h7, h4, h8, fun i g hg => ?_, hB, hP⟩
  obtain ⟨pv, pl, e, hp, hr⟩ := h9 i g hg
  exact ⟨pv, pl, e, by rw [← Array.getElem?_toList, hps]; exact hp, hr⟩

/-- **`memInv_init_F4_main0` with the globals' blocks** (`GlobalsBlk`, for
`MemInvInitF4Log.GlobalsLog`). -/
theorem memInv_init_F4_main0_blk {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL)) :
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsBlk μ0 q m s0.2.2 sL.mem := by
  obtain ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := memInv_init_F4_main0_pad hM hba hV hlow o sL hrun
  exact ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **`memInv_init` for F4, `i32 @main()`** (module docstring). -/
theorem memInv_init_F4_main0 {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL)) :
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL := by
  obtain ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := memInv_init_F4_main0_blk hM hba hV hlow o sL hrun
  exact ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **`memInv_init_F4_argc` with the globals' blocks and the map's padding** (`GlobalsBlk`;
`argvSetup`'s two blocks leave the globals' records, ids and sizes unchanged, and `μ0.pad` is still
`padF4 m`). -/
theorem memInv_init_F4_argc_pad {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2)
    (f : FnId) (file : String) (hfile : file = "todo") (o : Orc) (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsBlk μ0 q m s0.2.2 sL.mem ∧
      μ0.pad = padF4 m := by
  subst hfile
  obtain ⟨ps, mG, mC, mI, hG, hF, hps, hI, c, c2, str, m1, mB, e1, e2, e3⟩ :=
    mainSetupL_run_inv (heval_of hM) hrun
  obtain ⟨μ, h1, h2, h3, h4, h5, -, h6, h7, h8, hvo1, hvo2, hargs, hst, hB, hP⟩ :=
    post_init hM hba hV hlow hG hF hI
  obtain ⟨μ0, hkeep, hsize, hpad0, i1, i2, i3, i4, i5, i6, i7, i8⟩ :=
    argv_pair_mapped h1 h3 h4 h5 h2 h6 h7 hst hvo1 hvo2 hargs e1 e2
  have hOld := fun {b : BlockId} (hb : b < mI.blocks.size) =>
    argv_old (bs2 := encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0)) e1 e2 hb
  rw [← e3] at i1 i2 i3 i4 i6 i7 i8 hOld
  refine ⟨μ0, i1, i2, i3, i5, i6, i7, i4, i8, fun i g hg => ?_, fun i g hg => ?_, hpad0.trans hP⟩
  · obtain ⟨pv, pl', e, hp, hr⟩ := h8 i g hg
    refine ⟨pv, pl', e, by rw [← Array.getElem?_toList, hps]; exact hp, ?_⟩
    cases hr with
    | alloc a aid b base hb => exact .alloc a aid b base (hkeep _ _ hb)
    | nullBlock a => exact .nullBlock a
    | nullBlockWild a => exact .nullBlockWild a
  · obtain ⟨aid, base, k, gl, e, hb, hs, hgl, hk, ha, hks⟩ := hB i g hg
    exact ⟨aid, base, k, gl, e, hkeep _ _ hb, (hsize _ _ hb).trans hs, hgl,
      (hOld (lt_of_meta hk)).1.trans hk, ha, hks⟩

/-- **`memInv_init_F4_argc` with the globals' blocks** (`GlobalsBlk`; `argvSetup`'s two blocks
leave the globals' records, ids and sizes unchanged). -/
theorem memInv_init_F4_argc_blk {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2)
    (f : FnId) (file : String) (hfile : file = "todo") (o : Orc) (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsBlk μ0 q m s0.2.2 sL.mem := by
  obtain ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ :=
    memInv_init_F4_argc_pad hM hba hV hlow f file hfile o pl sL hrun
  exact ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- **`memInv_init` for F4, `i32 @main(i32, ptr)`**, file `"todo"` (H13; module docstring). -/
theorem memInv_init_F4_argc {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2)
    (f : FnId) (file : String) (hfile : file = "todo") (o : Orc) (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL := by
  obtain ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ :=
    memInv_init_F4_argc_blk hM hba hV hlow f file hfile o pl sL hrun
  exact ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end Equiv.Ops.MemInvInitF4
