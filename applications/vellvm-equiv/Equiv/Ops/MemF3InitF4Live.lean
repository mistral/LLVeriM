import Equiv.Ops.MemF3InitF4

/-!
# F4's entry: the globals are live global pointers, and `argv`'s block

`GlueF4.entry_main0_F4` / `entry_main_argc_F4` conclude, besides
`MemF3`, `PadG` and `GlobalsInv` (`MemF3InitF4`), the globals' liveness invariant
`LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1` and, for `argv`'s block `pl.blk`, that it exists, is a
live, visible `global` block, untagged, and unpadded in `μ0`. This file proves them at the entry:

* **`GlobalsMeta`**: global `i`'s block `i + 1` is of kind `global`/`const`, alive and not hidden
  (`global_block`, kept by the initialisers `IChain.meta?` and by `argvSetup`, `argv_old`).
* **`globalsLive_of_blk`**: `GlobalsRel`, `GlobalsBlk`, `GlobalsMeta` and `μ.pad = padF4 m` give
  `GlobalsLiveE` (the counterpart of `GlobalsLive4` in `Sim/LocalsLive4.lean`), under
  **`hnp : NoInitPad m`**: no global type has padding within its store size.
* **`memF3_init_F4_main0_live`** / **`memF3_init_F4_argc_live`**: `MemF3InitF4`'s two results with
  `GlobalsLiveE`, and for argc the `argv` block's facts (`argvSetupL`'s second `allocGlobal`, block
  `mI.blocks.size + 1`, past the globals, so `padF4 m` is false there).

**`hnp`'s cost.** `GlobalPtr`'s `∀ o, μ.pad b o = false` needs the global's type to be padding
free; `ModF4`'s `byteTy` admits `{i8, i32}`. `NoInitPad m` follows from `InF4 p`
(`FragX.globalOk`'s `padFree`, D-0027) through `TyRel`.
It excludes 0 programs beyond D-0027. Rule 6 is in
`MemF3InitF4LiveExamples`, with the mutation `{i8, i32}` (`not_noInitPad_pad`).
-/

namespace Equiv.Ops.MemF3InitF4Live

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemEntryMain Equiv.Ops.MemF3InitF4
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **A global's pointer** (`LocalsLive4.GlobalPtr`). -/
def GlobalPtrE (μ : MemMap) (m : LLVM2Lean.IR.Mem) (p : Equiv.Bridge.VPtr) : Prop :=
  ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta),
    p = (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) ∧ m.meta? b = some k ∧
    (k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false ∧
    ∀ o, μ.pad b o = false

/-- **The globals are live global pointers** (`LocalsLive4.GlobalsLive4`). -/
def GlobalsLiveE (μ : MemMap) (m : Module) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (s : St) : Prop :=
  ∀ (g : LLVM2Lean.IR.GlobalId) (gl : LLVM2Lean.IR.Global), m.globals[g]? = some gl →
    ∃ (pv : Equiv.Bridge.VPtr) (pl : LLVM2Lean.IR.Ptr),
      Maps.lookup (raw_id.Name (string.ofString gl.name)) genv =
        some (DVALUE_Base (DVALUE_Pointer pv)) ∧
      s.addrs.globals[g]? = some pl ∧ Equiv.Bridge.PtrRel μ.ι pv (.val pl) ∧ GlobalPtrE μ s.mem pv

/-- **No global type has padding** within its store size (module docstring, `hnp`). -/
def NoInitPad (m : Module) : Prop :=
  ∀ gl ∈ m.globals.toList, ∀ o, o < gl.ty.storeSize → gl.ty.isPad o = false

/-- **The globals' blocks are live, visible `global`/`const` blocks.** -/
def GlobalsMeta (m : Module) (mem : Mem) : Prop :=
  ∀ (i : Nat) (gl : Global), m.globals.toList[i]? = some gl → ∃ k, mem.meta? (i + 1) = some k ∧
    (k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false

theorem globalsMeta_init {m : Module} {ps : List Ptr} {mG mC mI : Mem}
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain mC (m.globals.toList.zip ps) mI)) : GlobalsMeta m mI := by
  intro i gl hgl
  obtain ⟨-, x, hx⟩ := global_block hG hF hgl
  refine ⟨_, by letI : Who := Who.main; rw [hI.meta?]; exact hx, ?_, rfl, rfl⟩
  by_cases hc : gl.isConst <;> simp [hc]

/-- `padF4 m` is false on every block of `m`'s globals under `NoInitPad`, and past them. -/
theorem padF4_false {m : Module} (hnp : NoInitPad m) (b o : Nat) : padF4 m b o = false := by
  match b with
  | 0 => rfl
  | j + 1 =>
    simp only [padF4]
    split
    · rename_i gl hgl
      by_cases ho : o < gl.ty.storeSize
      · rw [hnp gl (List.mem_of_getElem? hgl) o ho]; simp
      · simp [ho]
    · rfl

/-- **`GlobalsLiveE` from the entry's facts** (module docstring). -/
theorem globalsLive_of_blk {μ : MemMap} {q : mcfg dtyp} {m : Module} {genv : rmap dvalue} {s : St}
    (hM : ModF4 q m) (hR : GlobalsRel μ q genv s) (hB : GlobalsBlk μ q m genv s.mem)
    (hK : GlobalsMeta m s.mem) (hpad : μ.pad = padF4 m) (hnp : NoInitPad m) :
    GlobalsLiveE μ m genv s := by
  intro i gl hgl
  have hgl' : m.globals.toList[i]? = some gl := by rw [Array.getElem?_toList]; exact hgl
  have hlen := Forall2_length hM.globals
  have hi : i < q.m_globals.length := by
    rw [hlen]; exact (List.getElem?_eq_some_iff.1 hgl').1
  obtain ⟨hid, -⟩ := forall2_getElem? hM.globals (List.getElem?_eq_getElem hi) hgl'
  obtain ⟨pv, pl, hf, hpl, hr⟩ := hR i _ (List.getElem?_eq_getElem hi)
  obtain ⟨aid, base, k, gl', hf', hb, -, hgl'', hk, -⟩ := hB i _ (List.getElem?_eq_getElem hi)
  rw [hgl'] at hgl''; cases hgl''
  obtain ⟨k', hk', hkind, hlive, hhid⟩ := hK i gl hgl'
  rw [hf] at hf'; cases hf'
  refine ⟨_, pl, ?_, hpl, hr, base, aid, i + 1, base, k', rfl, hb, hk', hkind, hlive, hhid,
    fun o => by rw [hpad]; exact padF4_false hnp _ o⟩
  rw [← hid]; exact hf

/-- `GlobalsLiveE` depends on `μ` only through `ι` and `pad`. -/
theorem GlobalsLiveE.of_ι_pad {μ μ' : MemMap} {m : Module} {genv} {s : St}
    (h : GlobalsLiveE μ m genv s) (hι : μ'.ι = μ.ι) (hp : μ'.pad = μ.pad) :
    GlobalsLiveE μ' m genv s := by
  intro g gl hg
  obtain ⟨pv, pl, h1, h2, h3, addr, aid, b, base, k, e, hb, hk, h4, h5, h6, h7⟩ := h g gl hg
  exact ⟨pv, pl, h1, h2, hι ▸ h3, addr, aid, b, base, k, e, hι ▸ hb, hk, h4, h5, h6,
    fun o => hp ▸ h7 o⟩

/-- **`memF3_init_F4_main0_pushed` with the globals live** (`entry_main0_F4`'s memory). -/
theorem memF3_init_F4_main0_live {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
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
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsLiveE μ0 m s0.2.2 sL := by
  obtain ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, hB, hP⟩ :=
    memInv_init_F4_main0_pad hM hba hV (globalsLow_of_small hM hba hV hs) o sL hrun
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ := initModule_run_inv (heval_of hM) hrun
  have hL := globalsLive_of_blk hM h8 hB (globalsMeta_init hG hF hI) hP hnp
  obtain ⟨μ', hle, hι, i1, i2, i3, i4⟩ := main_varargs_F3 h1 h2 h4 h5 dt n align hv hr1 v hr2
  have hP' : PadG μ' sL.mem := by
    intro b o' hp; rw [hle.pad] at hp; exact h7 b o' hp
  exact ⟨μ', ⟨i1, i2, NoCopy.push h3, i3, i4, (NoStack.push h6).nofrag, PadG.push h7 hle⟩,
    initModule_accessFree (heval_of hM) hrun, h6, hP', GlobalsRel.of_ι h8 hι,
    hL.of_ι_pad hι hle.pad⟩

/-- **`memF3_init_F4_argc` with the globals live and `argv`'s block** (`entry_main_argc_F4`'s
memory and `argv` facts). -/
theorem memF3_init_F4_argc_live {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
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
      pl.tags = [] ∧ (∀ o, μ0.pad pl.blk o = false) := by
  obtain ⟨μ, h1, h2, h3, hp, h4, h5, h6, h7, h8, hB, hP⟩ :=
    memInv_init_F4_argc_pad hM hba hV (globalsLow_of_small hM hba hV hs) f file hfile o pl sL hrun
  have haf := mainSetupL_accessFree (heval_of hM) hrun
  subst hfile
  obtain ⟨ps, mG, mC, mI, hG, hF, -, hI, c, c2, str, m1, mB, e1, e2, e3⟩ :=
    mainSetupL_run_inv (heval_of hM) hrun
  have hOld := fun {b : BlockId} (hb : b < mI.blocks.size) =>
    argv_old (bs2 := encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0)) e1 e2 hb
  rw [← e3] at hOld
  have hK : GlobalsMeta m sL.mem := by
    intro i gl hgl
    obtain ⟨k, hk, hr⟩ := globalsMeta_init hG hF hI i gl hgl
    exact ⟨k, (hOld (lt_of_meta hk)).1.trans hk, hr⟩
  obtain ⟨hstr, hsz1, -, -⟩ := allocGlobal_eq e1
  obtain ⟨hpl, -, -, x, hx⟩ := allocGlobal_eq e2
  have hm : sL.mem.meta? pl.blk = some
      { size := 16, align := 8, addr := BitVec.ofNat 64 x, kind := .global, space := 0,
        region := .all, unnamed := false, label := false, copy := false, startsDead := false,
        live := .alive } := by
    rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes, hpl]; simpa using hx
  refine ⟨μ, memF3_of_initF4 h1 h2 h3 h4 h5 h6 h7, hp, haf, h6, h7, h8,
    globalsLive_of_blk hM h8 hB hK hP hnp, by rw [hm]; rfl, fun k hk => ?_, fun k hk => ?_,
    by rw [hpl], fun o => by rw [hP]; exact padF4_false hnp _ o⟩
  · rw [hm] at hk; cases hk; rfl
  · rw [hm] at hk; cases hk; exact ⟨rfl, rfl⟩

end Equiv.Ops.MemF3InitF4Live
