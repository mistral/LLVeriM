import Equiv.Whole.EntryF6
import Equiv.Whole.EntryF6Defs
import Equiv.Whole.PtrBytesInitF6

/-!
# the F6 entry without `NoPtrGlob6` (statements)

`EntryF6.entry_of_F6` and the F4 entry chain behind (C)'s `EntryMain0F6`/`EntryArgcF6` take the
scope premise `NoPtrGlob6 p` (no global with a pointer leaf): under it the F6 globals are F5's and
`ModF4 (lower p) m` holds (`EntryF6.modF4_of_F6`). This file states the F6 entry for **every** `InF6`
program, pointer-initialised globals included, at the generalised module premise
`EntryF6Defs.ModF6`, and assembles it from four named statements, one per root cause of the
33 lemmas of the F4 chain that fail with pointer globals:

| root cause | statement here | the F4 lemmas it replaces |
|---|---|---|
| (a) `GInit` is genv-independent | `VEntry6Stmt` | `interpreter_main_entry_F4_pre`, `vpre_split(G)`, `keysGenv/keysBelow/genv/entryF4_of_vpre`, `entryPin4_F4`, `genvPin_F4`, `globalsLow_of_small`, `globalsAligned_of_vpre`, `memInv_coreG` |
| (d) the layout of `ptr` types | `LRet6Stmt` | `good_of_rel`, `initModule_ret_F4`, `mainSetupL_ret_F4` |
| (b) the initialiser `ValRel` | `LQuiet6Stmt` | `heval_of` (with it `initModule_quiet`, `mainSetupL_quiet`, `*_accessFree`) |
| (b)+(c) `ValRel` at `μ0.ι`; `NoFrag`/`side_L` false | (C)'s `MemF6InitMain0`/`MemF6InitArgc` with `GlueF6General.NoStack6Main0Stmt`/`Argc6BlocksStmt` | `global_init`, `post_init(_initG/_back)`, `side_L`, `memF3_init_F4_main0_log4`/`_argc_log4` |
| (b) `heval` in `allSane_*` | `AllSane6Stmt` | `BlockSane4Entry.allSane_initModule`/`allSane_mainSetupL` |
| (c) `side_L`'s `NoFrag` in the log | `MemInLogG6Stmt` | `EntryConjF4.memInLogG_entry_main0L`/`_argcL` |
| (a) the initialiser leaves | `InitLeaves6Stmt` | (new: `hini` at F6, from `GInit6`'s leaves) |

The other lemmas of the chain read only `ModF4`'s `.globals`, `.nodup` and `.noKernel`, which
`ModF6` has unchanged (`modF6_of_F6` below), so their F6 forms are generalisations, not ports.

**Proved here:** `memTyD6_of_memTyD5` and `modF6_of_F6` (`ModF6` for every `InF6` program);
`entry_of_F6p : EntryOfF6 p m` (`EntryF6.entry_of_F6` without `NoPtrGlob6`) and `entry_frames_F6p`
from `VEntry6Stmt`, and the glue plug `entryOf_scopedP` (`equiv_F6a_of_parts_scoped`'s `hOf` at
`S := fun _ => True`). The other two plugs and the headline are `GlueF6General`'s
(`entryMain0_scopedN`/`entryArgc_scopedN`, `equiv_F6a_of_general'`), over `Entry6GluePartsN`.

**Where each statement stands**: `VEntry6Stmt`, `LRet6Stmt`, `LQuiet6Stmt`, `AllSane6Stmt`,
`MemInLogG6Stmt` and `GlobalOkD6Stmt` are proved, and `GlueF6GeneralAssembly.equiv_F6a_general` uses them.
`InitLeaves6Stmt` stays premise-conditional: it is
`initLeaves6_of_gi` under the `CorrP`-free `hgi`, which is unsatisfiable, and the per-program form
is `EntryF6PtrInit.initLeaves6_F6` under `CorrP`.

**Shared facts**: the initial `LockF6` /
`PtrBytesOk` of F6's memory use `PtrBytesInitF6.ptrBytesP_vsplit`, consumed through
`ginit6`'s leaves over `VSplit`'s `ws`). (b)'s pointer
constant `ValRel` is stated at `μ0.ι` (`heval_of`'s `PtrMap.empty` becomes `μ0.ι`).

Rule 6: `ModF6` holds on `entry_f4_ptrinit.ll` (`@p = global ptr @g`), where `ModF4` fails
(`EntryF6PtrExamples`).
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open Equiv.Whole.GlueF1 (FunTable)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable EntryPin4 GenvPin GlobalsLogInv ConstGlobals)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)

namespace Equiv.Whole.EntryF6Ptr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

open Equiv.Corr (CorrP lower)
open Equiv.Fragment (InF6)
open Equiv.FragX (globals)
open Equiv.Whole.EntryF6Defs (ModF6 OkF6 OkF4G memTyD6 memTyD6L)
open Equiv.Whole.EntryF6 (nodup_of_F6 entry_shape_F6)

/-! ## `ModF6` for every `InF6` program -/

mutual
/-- An F5 memory type is an F6 memory type. -/
theorem memTyD6_of_memTyD5 : (t : dtyp) → Equiv.Corr.memTyD5 t = true → memTyD6 t = true
  | t, h => by
    unfold Equiv.Corr.memTyD5 at h
    split at h
    · simpa [memTyD6] using h
    · rfl
    · rfl
    · simpa [memTyD6] using h
    · rename_i n u
      simp only [memTyD6, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, memTyD6_of_memTyD5 u h.2⟩
    · rename_i ts
      simp only [memTyD6, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, memTyD6L_of_memTyD5L ts h.2⟩
    · contradiction
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)
/-- `memTyD6_of_memTyD5` on each type of a list. -/
theorem memTyD6L_of_memTyD5L : (ts : List dtyp) → Equiv.Corr.memTyD5L ts = true → memTyD6L ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Equiv.Corr.memTyD5L, memTyD6L, Bool.and_eq_true] at h ⊢
    exact ⟨memTyD6_of_memTyD5 t h.1, memTyD6L_of_memTyD5L ts h.2⟩
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

/-- **The lowered F6 global clause** (`Corr.global_ok5` at F6): an F6 global of `p` lowers to an
F6 atom at an F6 memory type. Statement only; its proof is `FragmentF5.memTyD5_ft`'s at
`memTyOk 6` (a `ptr` case), with `FactsF6.atomX`'s lowering. -/
def GlobalOkD6Stmt : Prop :=
  ∀ p : Equiv.Fragment.Prog, InF6 p → ∀ g ∈ (lower p).m_globals,
    OkF6 ((lower p).m_globals.map (·.g_ident)) g

/-- **`ModF6` for every `InF6` program** (`EntryF6.modF4_of_F6` without `NoPtrGlob6`). -/
theorem modF6_of_F6 (hok : GlobalOkD6Stmt) {p : Equiv.Fragment.Prog} {m : Module} (hp : InF6 p)
    (hc : CorrP p m) : ModF6 (lower p) m := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  exact ⟨hw.globals, fun g hg => .inr (hok p hp g hg), nodup_of_F6 hp, hw.kernels⟩

/-! ## The entry statements -/

/-- **(a) Vellvm's entry at F6** (`MemInvInitF4.interpreter_main_entry_F4_pre` with
`GlueF4.entryPin4_F4`/`genvPin_F4`, at `ModF6`): the interpreter reaches `@main`'s call at `s0`, the
state after `build_main_args` and `build_global_environment` (`VPre`), with the function and library
tables, the pins and the singleton frame stack. Its proof is `build_env_split6` (the initialiser
table `iniOf6 genv` indexed by the final global environment, `GInit6`), and the re-proofs of
`vpre_split(G)`, `keysGenv/keysBelow/genv/entryF4_of_vpre`, `entryPin4_F4`, `genvPin_F4` over it. -/
def VEntry6Stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module), InF6 p → CorrP p m →
    ∀ df : definition dtyp (cfg dtyp), df ∈ (lower p).m_definitions →
    dc_name (df_prototype df) = Name (string.ofString "main") →
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (s0 : FusedS),
      TauTo (Equiv.Whole.runV p)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv
          (mainArgs (Z.ofInt 8, some [N.ofNat 1]))) s0) mainK) ∧
      lookup_defn fv F = some (denote_function df) ∧
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () ∧
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = [] ∧
      Equiv.Ops.MemInvInitF4.VPre (lower p) s0 ∧ FunTable (lower p) F s0.2.2 ∧
      LibTable (lower p) F s0.2.2 ∧ EntryPin4 (lower p) s0 ∧ GenvPin (lower p) s0

/-- **(d) LLVM2Lean's set-up returns at F6** (`InitModuleNoOomF4.initModule_ret_F4` /
`mainSetupL_ret_F4` at `ModF6`): `initModule`, and `mainSetupL` at file `"todo"`, do not run out of
memory. Its proof is `good_of_rel` at `ptr` leaves (`LayoutMemTy.Good` for `memTyD6`), then
`InitModuleNoOomF4.premises`. -/
def LRet6Stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module), InF6 p → CorrP p m →
    (∀ o : Orc, ∃ s1 : St, (haveI : Who := Who.main
      (initModule m : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s1))) ∧
    (∀ (f : FnId) (o : Orc), ∃ (pl : Ptr) (s1 : St),
      (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
        .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1))

/-- **(b) LLVM2Lean's set-up is quiet and access-free at F6** (`MemInvInitF4.initModule_quiet`,
`mainSetupL_quiet`, `initModule_accessFree`, `mainSetupL_accessFree` without `heval_of`): a pointer
initialiser (`Const.global`) reads `getAddrs`, so `heval`'s state-free `Const.eval c = pure v` fails;
the proof states it at the state after `setAddrs` (where `addrs.globals` binds every global). -/
def LQuiet6Stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module), InF6 p → CorrP p m →
    (∀ (o : Orc) (s1 : St), (haveI : Who := Who.main
        (initModule m : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s1)) →
      Equiv.Ops.MemInvInitF4.Quiet s1 ∧ s1.accessFree = true) ∧
    (∀ (f : FnId) (o : Orc) (ct : CallTarget) (s1 : St),
      (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init = .ret [] (.ok ct, s1) →
      Equiv.Ops.MemInvInitF4.Quiet s1 ∧ s1.accessFree = true)

/-! ## The `Entry6` witness and `EntryOfF6`, any globals -/

/-- **The `Entry6` witness, any globals** (`EntryF6.entry6_of_F6` without `NoPtrGlob6`): from
`VEntry6Stmt` alone. -/
theorem entry6_of_F6p (hV6 : VEntry6Stmt) {p : Equiv.Fragment.Prog} {m : Module} (hp : InF6 p)
    (hc : CorrP p m) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hmain : df ∈ (lower p).m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hcase : df_args df = [] ∨ (df_args df).length = 2) :
    ∃ e, Equiv.Whole.F6.Entry6 p e := by
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, ⟨hnull, htab⟩, hlib, hpin4, hgenv⟩ := hV6 p m hp hc df hmain hn
  let pa : ptr := (Z.ofInt 8, some [N.ofNat 1])
  have hpin : Equiv.Whole.GlueF4.EntryPinF4 (lower p) s0 := .inr ⟨hpin4, hV⟩
  have hP4 : Equiv.Whole.GlueF4.PinF4 (lower p) F s0 (mainArgs pa) := ⟨hV, ⟨hnull, htab⟩, hlib, rfl⟩
  rcases hcase with hargs | hlen
  · obtain ⟨σ1, va, hal1, σ2, hst, -, -⟩ := va_ok
      (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
      s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
    have hcomb : combine_lists_varargs (df_args df) (mainArgs pa) =
        Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by rw [hargs]; rfl
    exact ⟨(F, fv, mainArgs pa, s0, mainPos0 df b0 s0 σ2 va), h1,
      ⟨df, b0, [], mainArgs pa, σ1, σ2, va, hmain, hn, hfv, hb0, hcomb, hal1, hst, rfl⟩,
      hpin, hgenv, ⟨pa, rfl⟩, hP4⟩
  · exact ⟨(F, fv, mainArgs pa, s0, Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pa), h1,
      Equiv.Whole.GlueF3.vMainEntry_argc _ F fv s0 pa df b0 hmain hn hfv hb0 hlen,
      hpin, hgenv, ⟨pa, rfl⟩, hP4⟩

/-- **`EntryOfF6`, any globals** (`EntryF6.entry_of_F6` without `NoPtrGlob6`): (C)'s `hOf`
premise of `GlueF6.equiv_F6_of_parts`, from `VEntry6Stmt`. -/
theorem entry_of_F6p (hV6 : VEntry6Stmt) (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p)
    (hc : CorrP p m) : Equiv.Whole.GlueF6.EntryOfF6 p m := by
  have hs := entry_shape_F6 p m hp hc
  refine ⟨?_, hs⟩
  obtain ⟨df, f, fn, -, hmain, -, hn, -, -, -, -, -, -, -, ⟨b0, hb0⟩, hcase⟩ := hs
  exact entry6_of_F6p hV6 hp hc df b0 hmain hn hb0
    (hcase.elim (fun h => .inl h.1) (fun h => .inr h.1))

/-! ## The entry state's frames, any globals -/

/-- **The entry state's frame shape, any globals** (`EntryF6.entry_frames_F6` without
`NoPtrGlob6`): on `VPre`, Vellvm's entry state has one frame and an empty local stack, from
`VEntry6Stmt` (its `s0` is the `VPre` state, `GlueF4.vpre_det`). -/
theorem entry_frames_F6p (hV6 : VEntry6Stmt) {p : Equiv.Fragment.Prog} {m : Module} (hp : InF6 p)
    (hc : CorrP p m) (df : definition dtyp (cfg dtyp)) (hmain : df ∈ (lower p).m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre (lower p) s0) :
    (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = [] := by
  obtain ⟨-, -, s0', -, -, -, hfs, hls, hV', -⟩ := hV6 p m hp hc df hmain hn
  rw [Equiv.Whole.GlueF4.vpre_det hV hV']
  exact ⟨hfs, hls⟩

/-! ## Two more statements for `GlueF6`'s entry shape -/

/-- **(b) LLVM2Lean's set-up leaves sane blocks at F6** (`BlockSane4Entry.allSane_initModule` /
`allSane_mainSetupL` without `heval_of`): every block of the set-up's memory has a positive
alignment and is not hidden. Its proof is those lemmas' with `LQuiet6Stmt`'s state-dependent
initialiser evaluation in place of `heval`. -/
def AllSane6Stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module), InF6 p → CorrP p m →
    (∀ (o : Orc) (s1 : St), (haveI : Who := Who.main
        (initModule m : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s1)) →
      Equiv.Whole.BlockSane4Entry.AllSane s1.mem) ∧
    (∀ (f : FnId) (o : Orc) (pl : Ptr) (s1 : St),
      (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
        .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) →
      Equiv.Whole.BlockSane4Entry.AllSane s1.mem)

/-- **(c) The globals' log is closed at F6's entry** (`EntryConjF4.memInLogG_entry_main0L` /
`memInLogG_entry_argcL` at `ModF6`): every allocation id in a byte of a logged global block is
logged. A pointer global's bytes hold `@g`'s id, a global's, so the log stays closed; the F4 proof
reads `side_L`'s `NoFrag`, false here, and is re-proved from the initialiser leaves
(`InitLeaves6Stmt`). -/
def MemInLogG6Stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module), InF6 p → CorrP p m →
    ∀ (s0 : FusedS), Equiv.Ops.MemInvInitF4.VPre (lower p) s0 →
    (∀ (o : Orc) (s1 : St), (haveI : Who := Who.main
        (initModule m : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s1)) →
      ∀ (σ1 σ2 : state) (va : ptr),
        Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca mainVaT 1 none))
          (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) =
            Ret (σ1, DVALUE_Base (DVALUE_Pointer va)) →
        Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store mainVaT
          (DVALUE_Base (DVALUE_Pointer va))
            (canonicalize_agg mainVaT (List.map Prod.snd (mainArgs (Z.ofInt 8, some [N.ofNat 1])))))) σ1 =
            Ret (σ2, ()) →
        ∀ (df : definition dtyp (cfg dtyp)) (b0 : block dtyp),
          Equiv.Whole.GlueF4.MemInLogG (lower p) (mainPos0 df b0 s0 σ2 va)) ∧
    (∀ (f : FnId) (o : Orc) (pl : Ptr) (s1 : St),
      (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
        .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) →
      ∀ (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (pv : ptr),
        Equiv.Whole.GlueF4.MemInLogG (lower p) (mainPosArgc df b0 s0 pv))

/-! ## The entry parts in `GlueF6.equiv_F6a_of_parts_scoped`'s shape at `S := fun _ => True`

`hOf` switches from (C)'s `EntryF6.entryOf_scoped` (at `S p := NoPtrGlob6 p = true`) to
`entryOf_scopedP` (at `S := fun _ => True`); `hE0`/`hEA` are `GlueF6General`'s. -/

/-- `hOf` of `GlueF6.equiv_F6a_of_parts_scoped` at `S := fun _ => True` (`entry_of_F6p`). -/
theorem entryOf_scopedP (hV6 : VEntry6Stmt) :
    ∀ p m, (fun _ : Equiv.Fragment.Prog => True) p → InF6 p → CorrP p m →
      Equiv.Whole.F6.AddrAdmissible p → Equiv.Whole.GlueF6.EntryOfF6 p m :=
  fun p m _ hp hc _ => entry_of_F6p hV6 p m hp hc

/-! ## The initialiser leaves (`hini`) -/

/-- **A pointer an F6 initialiser may store**: in range, with a provenance, and either `null`
(`EXP_Null`, `zeroinitializer` at `ptr`: `(0, some [])`) or the pointer `genv` binds to a global
of `q` (`@g`). -/
def InitPtr6 (q : mcfg dtyp) (genv : rmap dvalue) (a : Equiv.Bridge.VPtr) : Prop :=
  Equiv.Bridge.InRange64 a ∧ a.2 ≠ none ∧
    (a = (Z.ofInt 0, some []) ∨
      ∃ g ∈ q.m_globals, Maps.lookup g.g_ident genv = some (Equiv.Ops.vptr a))

/-- **(a) The initialiser stores of F6's entry, and their pointer leaves** (`MemInvInitF4V.vpre_split`'s
memory steps, at `iniOf6`): Vellvm's run to `@main` is `build_main_args`' state `a4`, the
declaration and global allocations, then one store per global of `iniOf6 genv g` at `s0`'s global
environment; every pointer leaf of a stored value is an `InitPtr6`. This is `hini`
for F6 programs with pointer globals: `PtrBytesInitF6.ptrBytesP_stores`/`ptrBytesP_vallocs`/
`ptrBytesP_a4` take exactly these three runs, and `InitPtr6 q genv a → PtrOk a` is the first two
conjuncts. Its proof is `build_env_split6` (root cause (a)) and `GInit6`'s leaves (`atomD5`:
`null` or `@h` with `h` a global, at `VPre`'s `genv`, `GlobalsLow` for the range). -/
def InitLeaves6Stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog), InF6 p → ∀ (s0 : FusedS), Equiv.Ops.MemInvInitF4.VPre (lower p) s0 →
    ∃ (sD sA : Equiv.Bridge.VState) (ysD ysG : List Equiv.Ops.AllocE)
      (ws : List (dtyp × (Z × N) × dvalue)),
      Equiv.Ops.VAllocs Equiv.Ops.MemInvVOnlyExamples.a4 ysD sD ∧ Equiv.Ops.VAllocs sD ysG sA ∧
      Equiv.Ops.MainEntryF4.VStores sA ws s0.1 ∧
      ws = ((lower p).m_globals.zip ysG).map
        (fun gy => (gy.1.g_typ, (gy.2.2.1, gy.2.1), (Equiv.Whole.EntryF6Defs.iniOf6 s0.2.2 gy.1).1)) ∧
      ∀ w ∈ ws, Equiv.Whole.PtrBytesInitF6.LeafP (InitPtr6 (lower p) s0.2.2) w.2.2

end Equiv.Whole.EntryF6Ptr
