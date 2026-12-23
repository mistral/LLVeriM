import Equiv.Ops.MemF3InitF4Live
import Equiv.Whole.RunHypF3

/-!
# F4's entry: every `.const` block is a constant global's

`RelF4Walk.memIntrExcusedI_bad` takes
`hK : RelF4.ConstBlocksGlobal q μ s.mem genv`: the aid of every `.const` block of LLVM2Lean's memory
that `μ` maps is the aid of the `genv` pointer of some `g ∈ q.m_globals` with `g_constant = true`.
This file proves it at F4's entry, for the same `μ0` as `MemF3InitF4Live`'s two results.

* **`ConstBlocksGlobalE`**: a verbatim copy of `RelF4.ConstBlocksGlobal` (`Whole/RelF4Walk.lean`,
  in a module this file cannot import; `Whole/ConstBlocksGlobalLink.lean` links them by `Iff.rfl`).
* **Where `.const` blocks come from** at the entry: `Mem.empty`'s null block 0, and global `j`'s
  block `j + 1` when `gl.isConst` (`GChain.const_block`); code blocks are `.func`
  (`FChain.meta?_const`), the initialisers write bytes only (`IChain.meta?`), and `argvSetupL`'s two
  blocks are `.global` (`allocGlobal_rw_const`).
* **`constBlocksGlobal_of_init`**: with `μ.ι.Injective` (`MemRel.inj`: no aid at block 0, one aid
  per block) and `GlobalsBlk` (global `j`'s `genv` aid is at block `j + 1`), a `.const` block's aid is
  global `j`'s, and `GlobalRel`'s `gl.isConst = g.g_constant` makes `g` constant.
* **`memF3_init_F4_main0_const`** / **`memF3_init_F4_argc_const`**: `memF3_init_F4_main0_live` /
  `memF3_init_F4_argc_live` with `ConstBlocksGlobalE μ0 q _ s0.2.2` added (main0 at
  `sL.mem.pushFrame`, the memory of `MemF3`; argc at `sL.mem`).

No new premise. Rule 6 is in `MemF3InitF4ConstExamples`.
-/

namespace Equiv.Ops.MemF3InitF4Const

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemEntryMain Equiv.Ops.MemF3InitF4 Equiv.Ops.MemF3InitF4Live
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **Every `.const` block is a constant global's** (verbatim copy of `RelF4.ConstBlocksGlobal`,
`Whole/RelF4Walk.lean`; linked by `Iff.rfl` in `Whole/ConstBlocksGlobalLink.lean`, and to
`GlueF4.ConstGlobals` by `EntryConjF4.constGlobals_iff_cbgE`). -/
def ConstBlocksGlobalE (q : mcfg dtyp) (μ : MemMap) (mem : Mem)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) : Prop :=
  ∀ (aid : N) (b : BlockId) (r : Z) (k : BlockMeta),
    μ.ι.blockOf aid = some (b, r) → mem.meta? b = some k → k.kind = .const →
    ∃ (g : global dtyp) (gv : dvalue) (gaddr : Z),
      g ∈ q.m_globals ∧ g.g_constant = true ∧ Maps.lookup g.g_ident genv = some gv ∧
      Equiv.Whole.RunHypF3.ptrOf gv = some (gaddr, aid)

/-- `ConstBlocksGlobalE` depends on `μ` only through `ι`. -/
theorem ConstBlocksGlobalE.of_ι {q : mcfg dtyp} {μ μ' : MemMap} {mem : Mem} {genv}
    (h : ConstBlocksGlobalE q μ mem genv) (hι : μ'.ι = μ.ι) : ConstBlocksGlobalE q μ' mem genv :=
  fun aid b r k hb => h aid b r k (hι ▸ hb)

/-- `ConstBlocksGlobalE` reads only the blocks' metadata. -/
theorem ConstBlocksGlobalE.of_meta {q : mcfg dtyp} {μ : MemMap} {mem mem' : Mem} {genv}
    (h : ConstBlocksGlobalE q μ mem genv) (hm : ∀ b, mem'.meta? b = mem.meta? b) :
    ConstBlocksGlobalE q μ mem' genv :=
  fun aid b r k hb hk => h aid b r k hb (by rw [← hm]; exact hk)

/-- Code blocks are `.func`: a `.const` block after an `FChain` was already there. -/
theorem FChain.meta?_const {m m' : Mem} (h : FChain m m') :
    ∀ b k, m'.meta? b = some k → k.kind = .const → m.meta? b = some k := by
  induction h with
  | refl => exact fun _ _ h _ => h
  | step c u l p e _ ih =>
    intro b k hk hc
    have h1 := ih b k hk hc
    unfold Mem.allocFunc at e
    obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok e
    rw [Mem.meta?_push] at h1
    split at h1
    · cases h1; simp at hc
    · exact h1

/-- A writable `allocGlobal` (`argvSetupL`'s) creates no `.const` block. -/
theorem allocGlobal_rw_const {m m' : Mem} {size al c : Nat} {u : Bool} {sp : AddrSpace}
    {r : Region} {p : Ptr} (h : m.allocGlobal size al false c u sp r = .ok (p, m')) :
    ∀ b k, m'.meta? b = some k → k.kind = .const → m.meta? b = some k := by
  intro b k hk hc
  obtain ⟨-, hsz, hold, x, hx⟩ := allocGlobal_eq h
  have hlt := lt_of_meta hk
  rw [hsz] at hlt
  rcases Nat.lt_or_ge b m.blocks.size with hb | hb
  · rw [← hold b hb]; exact hk
  · have : b = m.blocks.size := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hb
    subst this
    rw [hx] at hk; cases hk; simp at hc

/-- **The `.const` blocks of a `GChain` from `Mem.empty`**: block 0 (the null block), or global `j`'s
block `j + 1` with `isConst`. -/
theorem GChain.const_block {gs : List Global} {ps : List Ptr} {mG : Mem}
    (hG : GChain Mem.empty gs ps mG) {b : BlockId} {k : BlockMeta} (hk : mG.meta? b = some k)
    (hc : k.kind = .const) (hb0 : b ≠ 0) :
    ∃ j gl, b = j + 1 ∧ gs[j]? = some gl ∧ gl.isConst = true := by
  obtain ⟨-, hsz, -, hi⟩ := hG.blocks
  have hlt := lt_of_meta hk
  have h1 : Mem.empty.blocks.size = 1 := rfl
  rw [hsz, h1] at hlt
  obtain ⟨j, rfl⟩ : ∃ j : Nat, b = j + 1 :=
    ⟨b - 1, (Nat.succ_pred_eq_of_ne_zero hb0).symm⟩
  have hlt' : j + 1 < 1 + gs.length := hlt
  have hj : j < gs.length := by omega
  obtain ⟨-, x, -, hx⟩ := hi j hj
  rw [h1, Nat.add_comm] at hx
  rw [hx] at hk; cases hk
  refine ⟨j, gs[j], rfl, List.getElem?_eq_getElem hj, ?_⟩
  by_cases h : gs[j].isConst
  · exact h
  · simp [h] at hc

/-- **`ConstBlocksGlobalE` from the entry's facts** (module docstring). -/
theorem constBlocksGlobal_of_init {q : mcfg dtyp} {m : Module} {μ : MemMap} {genv : rmap dvalue}
    {mem : Mem} (hM : ModF4 q m) (hinj : μ.ι.Injective) (hB : GlobalsBlk μ q m genv mem)
    (hconst : ∀ b k, mem.meta? b = some k → k.kind = .const → b ≠ 0 →
      ∃ j gl, b = j + 1 ∧ m.globals.toList[j]? = some gl ∧ gl.isConst = true) :
    ConstBlocksGlobalE q μ mem genv := by
  intro aid b r k hb hk hc
  obtain ⟨j, gl, rfl, hgl, hcon⟩ := hconst _ k hk hc (hinj.1 _ _ _ hb)
  have hlen := forall2_length hM.globals
  have hj : j < q.m_globals.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hgl).1
  have hR := forall2_getElem? hM.globals (List.getElem?_eq_getElem hj) hgl
  obtain ⟨aid', base, -, -, hf, hb', -⟩ := hB j _ (List.getElem?_eq_getElem hj)
  obtain rfl := hinj.2 _ _ _ _ _ hb hb'
  exact ⟨q.m_globals[j], _, base, List.getElem_mem hj, hR.2.2.1 ▸ hcon, hf, rfl⟩

/-- The `.const` blocks after `initModule`'s chains (module docstring). -/
theorem const_init {m : Module} {ps : List Ptr} {mG mC mI : Mem}
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain mC (m.globals.toList.zip ps) mI)) :
    ∀ b k, mI.meta? b = some k → k.kind = .const → b ≠ 0 →
      ∃ j gl, b = j + 1 ∧ m.globals.toList[j]? = some gl ∧ gl.isConst = true := by
  intro b k hk hc hb0
  have hk' : mC.meta? b = some k := by letI : Who := Who.main; rw [← hI.meta?]; exact hk
  exact GChain.const_block hG (FChain.meta?_const hF b k hk' hc) hc hb0

/-- **`memF3_init_F4_main0_live` with `ConstBlocksGlobalE`** at `sL.mem.pushFrame`. -/
theorem memF3_init_F4_main0_const {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hs : globalsSmall q = true) (hnp : NoInitPad m) (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL))
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {σ1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) (VState.push s0.1) = .raise_ret (σ1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) {σ2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) σ1 = .raise_ret (σ2, u)) :
    ∃ μ0, MemF3 μ0 σ2 sL.mem.pushFrame ∧ sL.accessFree = true ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsLiveE μ0 m s0.2.2 sL ∧
      ConstBlocksGlobalE q μ0 sL.mem.pushFrame s0.2.2 := by
  obtain ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, hB, hP⟩ :=
    memInv_init_F4_main0_pad hM hba hV (globalsLow_of_small hM hba hV hs) o sL hrun
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ := initModule_run_inv (heval_of hM) hrun
  have hL := globalsLive_of_blk hM h8 hB (globalsMeta_init hG hF hI) hP hnp
  have hK := constBlocksGlobal_of_init hM h1.rel.inj hB (const_init hG hF hI)
  obtain ⟨μ', hle, hι, i1, i2, i3, i4⟩ := main_varargs_F3 h1 h2 h4 h5 dt n align hv hr1 v hr2
  have hP' : PadG μ' sL.mem := by
    intro b o' hp; rw [hle.pad] at hp; exact h7 b o' hp
  exact ⟨μ', ⟨i1, i2, NoCopy.push h3, i3, i4, (NoStack.push h6).nofrag, PadG.push h7 hle⟩,
    initModule_accessFree (heval_of hM) hrun, h6, hP', GlobalsRel.of_ι h8 hι,
    hL.of_ι_pad hι hle.pad, (hK.of_ι hι).of_meta (fun _ => rfl)⟩

/-- **`memF3_init_F4_argc_live` with `ConstBlocksGlobalE`** at `sL.mem`: `argvSetupL`'s two blocks
are `.global`. -/
theorem memF3_init_F4_argc_const {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hs : globalsSmall q = true) (hnp : NoInitPad m)
    (f : FnId) (file : String) (hfile : file = "todo") (o : Orc) (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    ∃ μ0, MemF3 μ0 s0.1 sL.mem ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      sL.accessFree = true ∧ NoStack sL.mem ∧ PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧
      GlobalsLiveE μ0 m s0.2.2 sL ∧
      (sL.mem.meta? pl.blk).isSome = true ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.kind = .global) ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
      pl.tags = [] ∧ (∀ o, μ0.pad pl.blk o = false) ∧
      ConstBlocksGlobalE q μ0 sL.mem s0.2.2 := by
  obtain ⟨μ, h1, h2, h3, hp, h4, h5, h6, h7, h8, hB, hP⟩ :=
    memInv_init_F4_argc_pad hM hba hV (globalsLow_of_small hM hba hV hs) f file hfile o pl sL hrun
  have haf := mainSetupL_accessFree (heval_of hM) hrun
  subst hfile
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
  refine ⟨μ, memF3_of_initF4 h1 h2 h3 h4 h5 h6 h7, hp, haf, h6, h7, h8,
    globalsLive_of_blk hM h8 hB hKm hP hnp, by rw [hm]; rfl, fun k hk => ?_, fun k hk => ?_,
    by rw [hpl], fun o => by rw [hP]; exact padF4_false hnp _ o,
    constBlocksGlobal_of_init hM h1.rel.inj hB hconst⟩
  · rw [hm] at hk; cases hk; rfl
  · rw [hm] at hk; cases hk; exact ⟨rfl, rfl⟩

end Equiv.Ops.MemF3InitF4Const
