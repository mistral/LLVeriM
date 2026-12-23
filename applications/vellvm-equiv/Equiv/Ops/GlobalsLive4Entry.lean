import Equiv.Ops.MemEntryMain
import Equiv.Sim.LocalsLive4

/-!
# `GlobalsLive4` at `@main`'s entry

The F4 locks (`GlueF4.e1ok_main0_F4`/`e1ok_main_argc_F4`, `RelF4.lock_main0_F4`/`lock_main_argc_F4`)
take `GlobalsLive4 μ0 m s0.2.2 s1` at LLVM2Lean's state `s1` after `initModule` (or `mainSetupL`),
with the `μ0` of `MemEntryMain.memInv_init_F4_main0_pushed`/`argc_pushed`. This file proves it, for
the same `μ0`, as an extra conclusion of those two lemmas:

* `memInv_init_F4_main0_pushed4`, `memInv_init_F4_argc_pushed4`: the conclusions of
  `memInv_init_F4_main0_pushed`/`argc_pushed`, plus `GlobalsLive4 μ0 m s0.2.2 sL`.

Each global `j` of `m` is Vellvm's global `j` (`ModF4.globals`, `GlobalRel`: same name), bound in
`s0`'s global environment to a pointer related to `sL.addrs.globals[j]` (`post_init`'s
`GlobalsRel`), which is block `j + 1` (`meta_glob4`): an alive, not hidden `global` (or `const`)
block, as `GChain.blocks` records it, kept by the code blocks, the initialisers and `argvSetup`.

**Premise `NoPadF4 m`** (D-0027): no global's type has padding inside its store size. `μ0.pad` is
`padF4 m` (`post_init`), the globals' padding, and `GlobalPtr` requires `∀ o, μ.pad b o = false`.
`NoPadF4` is what F4's `FragmentX.globalOk`'s `padFree` gives on LLVM2Lean's side. `ModF4` does not
contain it, and neither does `InF4D`: D-0027's `padFree` stays with `InF4 p` (`FragmentF4`'s module
doc), whose `globalOk` (`FragmentX.lean`'s `padFree`) provides it through `lower`.

Rule 6 (`GlobalsLive4EntryExamples`): the instance on `argc_f4.ll`'s actual zero-oracle run, and
a mutation (`pad_global.ll`, `@s = global {i8, i32}`) where `NoPadF4` fails and so does `GlobalPtr`'s
padding clause at `μ.pad = padF4 m`.
-/

namespace Equiv.Ops.GlobalsLive4Entry

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemEntryMain
open Equiv.Sim.LocalsLive4 (GlobalsLive4 GlobalPtr)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **No global has padding** within its store size (D-0027; F4's `padFree` on LLVM2Lean's side). -/
def NoPadF4 (m : Module) : Prop :=
  ∀ gl ∈ m.globals.toList, ∀ i, i < gl.ty.storeSize → gl.ty.isPad i = false

/-- The decidable form of `NoPadF4`. -/
def noPadF4? (m : Module) : Bool :=
  m.globals.toList.all fun gl => (List.range gl.ty.storeSize).all fun i => !gl.ty.isPad i

theorem noPadF4_of (m : Module) (h : noPadF4? m = true) : NoPadF4 m := by
  intro gl hg i hi
  have := List.all_eq_true.1 h gl hg
  simpa using List.all_eq_true.1 this i (List.mem_range.2 hi)

/-- Under `NoPadF4`, `padF4 m` is nowhere true. -/
theorem padF4_false {m : Module} (h : NoPadF4 m) (b : BlockId) (o : Nat) : padF4 m b o = false := by
  match b with
  | 0 => rfl
  | j + 1 =>
    simp only [padF4]
    split
    · rename_i gl hgl
      by_cases ho : o < gl.ty.storeSize
      · rw [h gl (List.mem_of_getElem? hgl) o ho]; simp
      · simp [ho]
    · rfl

/-- Global `j`'s block after `initModule` is an alive, not hidden `global`/`const` block. -/
theorem meta_glob4 {m : Module} {ps : List Ptr} {mG mC mI : Mem}
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain mC (m.globals.toList.zip ps) mI)) {j : Nat}
    (hj : j < m.globals.toList.length) :
    ∃ k, mI.meta? (j + 1) = some k ∧ (k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧
      k.hidden = false := by
  letI : Who := Who.main
  obtain ⟨-, hsz, -, hi⟩ := hG.blocks
  obtain ⟨-, x, -, hmeta⟩ := hi j hj
  rw [empty_blocks_size] at hmeta hsz
  have hF' := hF.meta?_old.2 (1 + j) (by rw [hsz]; omega)
  refine ⟨_, by rw [hI.meta?, Nat.add_comm, hF', hmeta], ?_, rfl, rfl⟩
  dsimp only; split <;> simp

/-- **`GlobalsLive4` from `initModule`'s chains** (module docstring): at any map `μ` whose padding is
`padF4 m` and that relates Vellvm's globals to the chain's pointers `ps`, for any state `s` with
address table `ps` whose memory keeps `mI`'s records. -/
theorem globalsLive4_of_chain {q : mcfg dtyp} {m : Module} (hM : ModF4 q m) (hnp : NoPadF4 m)
    {ps : List Ptr} {mG mC mI : Mem}
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain mC (m.globals.toList.zip ps) mI))
    {μ : MemMap} (hpad : μ.pad = padF4 m) {genv : rmap dvalue}
    (hrel : ∀ (i : Nat) (g : global dtyp), q.m_globals[i]? = some g → ∃ pv pl,
      RM.find g.g_ident genv = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
      ps[i]? = some pl ∧ PtrRel μ.ι pv (.val pl))
    {s : St} (hps : s.addrs.globals.toList = ps)
    (hmem : ∀ b, b < mI.blocks.size → s.mem.meta? b = mI.meta? b) :
    GlobalsLive4 μ m genv s := by
  intro g gl hg
  have hgl : m.globals.toList[g]? = some gl := by rw [Array.getElem?_toList]; exact hg
  have hj : g < m.globals.toList.length := (List.getElem?_eq_some_iff.1 hgl).1
  have hlen := forall2_length hM.globals
  obtain ⟨vg, hvg⟩ : ∃ vg, q.m_globals[g]? = some vg :=
    ⟨_, List.getElem?_eq_getElem (hlen ▸ hj)⟩
  have hR := forall2_getElem? hM.globals hvg hgl
  obtain ⟨pv, pl, hfind, hpl, hpr⟩ := hrel g vg hvg
  obtain ⟨k, hk, hkind, hlive, hhid⟩ := meta_glob4 hG hF hI hj
  obtain ⟨-, -, -, -, hpj⟩ := meta_glob hG hF hI hj
  rw [hpl] at hpj
  have hblk : pl.blk = g + 1 := by cases hpj; rfl
  refine ⟨pv, pl, by rw [Equiv.Sim.rmap_lookup_eq, ← hR.1]; exact hfind,
    by rw [← Array.getElem?_toList, hps]; exact hpl, hpr, ?_⟩
  have hlt : g + 1 < mI.blocks.size := MemInvInitF4.lt_of_meta hk
  have hpad0 : ∀ b o, μ.pad b o = false := fun b o => by rw [hpad]; exact padF4_false hnp b o
  generalize hplv : PPtr.val pl = pp at hpr
  cases hpr with
  | alloc a aid b base hb =>
    cases hplv
    exact ⟨a, aid, g + 1, base, k, rfl, hblk ▸ hb, by rw [hmem _ hlt]; exact hk, hkind, hlive, hhid,
      hpad0 _⟩
  | nullBlock a => cases hplv; simp at hblk
  | nullBlockWild a => cases hplv; simp at hblk
  | noprovNil => cases hplv
  | noprovWild => cases hplv

/-- **`memInv_init_F4_main0_pushed` with `GlobalsLive4`** (module docstring), `i32 @main()`. -/
theorem memInv_init_F4_main0_pushed4 {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hnp : NoPadF4 m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL))
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {σ1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) (VState.push s0.1) = .raise_ret (σ1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) {σ2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) σ1 = .raise_ret (σ2, u)) :
    ∃ μ0, MemInv μ0 σ2 sL.mem.pushFrame ∧ SizeBound μ0 sL.mem.pushFrame ∧
      NoCopy sL.mem.pushFrame ∧ PtrFragCanon μ0 σ2 sL.mem.pushFrame ∧
      VAddrBound μ0 σ2 sL.mem.pushFrame ∧ NoStack sL.mem.pushFrame ∧
      PadG μ0 sL.mem.pushFrame ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsLive4 μ0 m s0.2.2 sL := by
  obtain ⟨ps, mG, mC, hG, hF, hps, hI⟩ := initModule_run_inv (heval_of hM) hrun
  obtain ⟨μ, h1, h2, h3, h4, -, h6, h7, h8, h9, -, -, -, -, -, hpad⟩ := post_init hM hba hV hlow hG hF hI
  have hGR : GlobalsRel μ q s0.2.2 sL := fun i g hg => by
    obtain ⟨pv, pl, e, hp, hr⟩ := h9 i g hg
    exact ⟨pv, pl, e, by rw [← Array.getElem?_toList, hps]; exact hp, hr⟩
  have hGL : GlobalsLive4 μ m s0.2.2 sL :=
    globalsLive4_of_chain hM hnp hG hF hI hpad h9 hps (fun _ _ => rfl)
  obtain ⟨μ', hle, hι, i1, i2, i3, i4⟩ := main_varargs_F3 h1 h2 h6 h7 dt n align hv hr1 v hr2
  exact ⟨μ', i1, i2, NoCopy.push h3, i3, i4, NoStack.push h4, PadG.push h8 hle, GlobalsRel.of_ι hGR hι,
    hGL.mono hle (Equiv.Sim.LocalsLive4.MetaKeep4.refl _) rfl⟩

/-- **`memInv_init_F4_argc_pushed` with `GlobalsLive4`** (module docstring), `i32 @main(i32, ptr)`,
file `"todo"`. -/
theorem memInv_init_F4_argc_pushed4 {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hnp : NoPadF4 m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (f : FnId) (file : String) (hfile : file = "todo") (o : Orc)
    (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL))
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {σ1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) (VState.push s0.1) = .raise_ret (σ1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) {σ2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) σ1 = .raise_ret (σ2, u)) :
    ∃ μ0, MemInv μ0 σ2 sL.mem.pushFrame ∧ SizeBound μ0 sL.mem.pushFrame ∧
      NoCopy sL.mem.pushFrame ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      PtrFragCanon μ0 σ2 sL.mem.pushFrame ∧ VAddrBound μ0 σ2 sL.mem.pushFrame ∧
      NoStack sL.mem.pushFrame ∧ PadG μ0 sL.mem.pushFrame ∧ GlobalsRel μ0 q s0.2.2 sL ∧
      GlobalsLive4 μ0 m s0.2.2 sL := by
  subst hfile
  obtain ⟨ps, mG, mC, mI, hG, hF, hps, hI, c, c2, str, m1, mB, e1, e2, e3⟩ :=
    mainSetupL_run_inv (heval_of hM) hrun
  obtain ⟨μ, h1, h2, h3, h4, h5, -, h6, h7, h8, hvo1, hvo2, hargs, hst, -, hpad⟩ :=
    post_init hM hba hV hlow hG hF hI
  obtain ⟨μ0, hkeep, -, hpad0, i1, i2, i3, i4, i5, i6, i7, i8⟩ :=
    argv_pair_mapped h1 h3 h4 h5 h2 h6 h7 hst hvo1 hvo2 hargs e1 e2
  rw [← e3] at i1 i2 i3 i4 i6 i7 i8
  have hrel0 : ∀ (i : Nat) (g : global dtyp), q.m_globals[i]? = some g → ∃ pv pl,
      RM.find g.g_ident s0.2.2 = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
      ps[i]? = some pl ∧ PtrRel μ0.ι pv (.val pl) := fun i g hg => by
    obtain ⟨pv, pl', e, hp, hr⟩ := h8 i g hg
    refine ⟨pv, pl', e, hp, ?_⟩
    cases hr with
    | alloc a aid b base hb => exact .alloc a aid b base (hkeep _ _ hb)
    | nullBlock a => exact .nullBlock a
    | nullBlockWild a => exact .nullBlockWild a
  have hGR : GlobalsRel μ0 q s0.2.2 sL := fun i g hg => by
    obtain ⟨pv, pl', e, hp, hr⟩ := hrel0 i g hg
    exact ⟨pv, pl', e, by rw [← Array.getElem?_toList, hps]; exact hp, hr⟩
  have hGL : GlobalsLive4 μ0 m s0.2.2 sL :=
    globalsLive4_of_chain hM hnp hG hF hI (hpad0.trans hpad) hrel0 hps
      (fun b hb => by rw [e3]; exact (argv_old e1 e2 hb).1)
  obtain ⟨μ', hle, hι, j1, j2, j3, j4⟩ := main_varargs_F3 i1 i2 i6 i7 dt n align hv hr1 v hr2
  exact ⟨μ', j1, j2, NoCopy.push i3, hι ▸ i5, j3, j4, NoStack.push i4, PadG.push i8 hle,
    GlobalsRel.of_ι hGR hι, hGL.mono hle (Equiv.Sim.LocalsLive4.MetaKeep4.refl _) rfl⟩

/-- **`GlobalsLive4` after `mainSetupL`**, before `@main`'s push, at `memInv_init_F4_argc`'s kind of
map (the instance's form). -/
theorem globalsLive4_init_F4_argc {q : mcfg dtyp} {m : Module} (hM : ModF4 q m) (hnp : NoPadF4 m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (f : FnId) (o : Orc) (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsLive4 μ0 m s0.2.2 sL := by
  obtain ⟨ps, mG, mC, mI, hG, hF, hps, hI, c, c2, str, m1, mB, e1, e2, e3⟩ :=
    mainSetupL_run_inv (heval_of hM) hrun
  obtain ⟨μ, h1, h2, h3, h4, h5, -, h6, h7, h8, hvo1, hvo2, hargs, hst, -, hpad⟩ :=
    post_init hM hba hV hlow hG hF hI
  obtain ⟨μ0, hkeep, -, hpad0, i1, -⟩ :=
    argv_pair_mapped h1 h3 h4 h5 h2 h6 h7 hst hvo1 hvo2 hargs e1 e2
  rw [← e3] at i1
  have hrel0 : ∀ (i : Nat) (g : global dtyp), q.m_globals[i]? = some g → ∃ pv pl,
      RM.find g.g_ident s0.2.2 = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
      ps[i]? = some pl ∧ PtrRel μ0.ι pv (.val pl) := fun i g hg => by
    obtain ⟨pv, pl', e, hp, hr⟩ := h8 i g hg
    refine ⟨pv, pl', e, hp, ?_⟩
    cases hr with
    | alloc a aid b base hb => exact .alloc a aid b base (hkeep _ _ hb)
    | nullBlock a => exact .nullBlock a
    | nullBlockWild a => exact .nullBlockWild a
  refine ⟨μ0, i1, fun i g hg => ?_, globalsLive4_of_chain hM hnp hG hF hI (hpad0.trans hpad) hrel0 hps
      (fun b hb => by rw [e3]; exact (argv_old e1 e2 hb).1)⟩
  obtain ⟨pv, pl', e, hp, hr⟩ := hrel0 i g hg
  exact ⟨pv, pl', e, by rw [← Array.getElem?_toList, hps]; exact hp, hr⟩

end Equiv.Ops.GlobalsLive4Entry
