import Equiv.Whole.GlueF4
import Equiv.Whole.RelF4
import Equiv.Ops.MemF3InitF4Const

/-!
# `@main`'s entry discharges of conjuncts

Standalone lemmas for the `entry_*_F4` bodies:

* **`hCG`** (`GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem`, `e1ok_main0_F4`/`e1ok_main_argc_F4`'s lock
  premise). `constGlobals_of_cbgE` turns `ConstBlocksGlobalE` into `ConstGlobals` (the two
  bodies differ only in `ptrOf gv = some (gaddr, aid)` against `gv = DVALUE_Pointer pv ∧ aid? pv =
  some aid`; `ConstGlobalsExamples.constGlobals_iff_cbg` is the same equivalence, stated in an
  examples module; `constGlobals_iff_cbgE` below packs both directions, and
  `ConstBlocksGlobalLink.constGlobals_iff_constBlocksGlobal` links `RelF4.ConstBlocksGlobal` too).
  `constGlobals_entry_main0`/`_argc` are projections of
  `entry_main0_pad`/`entry_argc_pad`, so `memF3_init_F4_*`'s `ConstBlocksGlobalE` is derived in one
  place (`entry_main0_padL`/`entry_argc_padL`), at the lock's memory `s1.mem`.

* **`hMLG`** (`MemInLogG`): `memInLogG_entry_main0`/`_argc`. **`hLG`** (`LocalsInLogG`):
  `localsInLogG_entry_main0`/`_argc`/`_argc'`. **pad**: `entry_main0_pad`/`entry_argc_pad`
  (`μ0.pad = padF4 m` with the same `μ0` as `hCG`).

Each memory lemma has a `…L` form taking `hlow : GlobalsLow q s0.2.2` (vacuous without globals, so
no `globalsSmall` for a module without globals) and an `hs : globalsSmall q`
wrapper through `globalsLow_of_small`.

Rule 6 is in `EntryConjF4Examples` (`argc_const_f4.ll`'s real zero-oracle entry and its mutation).
-/

namespace Equiv.Whole.EntryConjF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemEntryMain Equiv.Ops.MemF3InitF4
open Equiv.Ops.MemF3InitF4Live Equiv.Ops.MemF3InitF4Const
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **`ConstBlocksGlobalE` is `ConstGlobals`** (`ptrOf` read back). -/
theorem constGlobals_of_cbgE {q : mcfg dtyp} {μ : MemMap} {mem : Mem} {genv : rmap dvalue}
    (h : ConstBlocksGlobalE q μ mem genv) : GlueF4.ConstGlobals μ q genv mem := by
  intro aid b r k hb hk hc
  obtain ⟨g, gv, gaddr, hg, hgc, hf, hp⟩ := h aid b r k hb hk hc
  match gv, hp with
  | DVALUE_Base (DVALUE_Pointer pv), hp =>
    simp only [Equiv.Whole.RunHypF3.ptrOf, Option.map_eq_some_iff, Prod.mk.injEq] at hp
    obtain ⟨a, ha, -, rfl⟩ := hp
    exact ⟨g, hg, pv, hf, ha, hgc⟩

/-- The converse (so the mutation transfers too). -/
theorem cbgE_of_constGlobals {q : mcfg dtyp} {μ : MemMap} {mem : Mem} {genv : rmap dvalue}
    (h : GlueF4.ConstGlobals μ q genv mem) : ConstBlocksGlobalE q μ mem genv := by
  intro aid b r k hb hk hc
  obtain ⟨g, hg, pv, hf, ha, hgc⟩ := h aid b r k hb hk hc
  exact ⟨g, _, pv.1, hg, hgc, hf, by simp [Equiv.Whole.RunHypF3.ptrOf, ha]⟩

/-! ## `MemInLogG` at `@main`'s entry (`hMLG`)

At the entry the alloca log is empty, so `logG q x aid0` is `globalLogE`: `aid0` is a global's
allocation id. A global's block holds no pointer byte: `MemRel.bytesV` relates each of its Vellvm
bytes to the LLVM2Lean byte (`CellRel`), and `initModule`'s bytes are not pointer fragments
(`NoFrag`, `side_L`: F4's global types are byte types). A `ByteRel` to a non-fragment byte carries
no allocation id (`mbAids_of_byteRel`), so the conclusion is vacuous. -/

/-- Bits related to an LLVM2Lean byte are not pointer bits. -/
theorem mbitAids_of_bitRel : ∀ (bits : List Vellvm.Semantics.DynamicValues.memory_bit) (v pm : BitVec 8),
    (∀ j (h : j < bits.length), Equiv.Bridge.BitRel bits[j] v pm j) → GlueF4.mbitAids bits = []
  | [], _, _, _ => rfl
  | b :: bs, v, pm, h => by
    have ih : GlueF4.mbitAids bs = [] := by
      -- the tail's bits are related at shifted positions; only their kind matters here
      have : ∀ c ∈ bs, ∀ p n, c ≠ .Bit_ptr p n := by
        intro c hc p n e
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        have := h (j + 1) (by simp; omega)
        simp only [List.getElem_cons_succ, e, Equiv.Bridge.BitRel] at this
      clear h
      induction bs with
      | nil => rfl
      | cons c cs ihc =>
        cases c with
        | Bit_ptr p n => exact absurd rfl (this _ (List.mem_cons_self) p n)
        | _ => exact ihc (fun c' hc' => this c' (List.mem_cons_of_mem _ hc'))
    cases b with
    | Bit_ptr p n => exact absurd (h 0 (by simp)) (by simp [Equiv.Bridge.BitRel])
    | _ => exact ih

/-- **A Vellvm byte related to a non-fragment LLVM2Lean byte carries no allocation id.** -/
theorem mbAids_of_byteRel {ι : PtrMap} {mb : Vellvm.Semantics.MemoryBytes.memory_byte} {lb : LLVM2Lean.IR.Byte}
    (h : Equiv.Bridge.ByteRel ι mb lb) (hnf : ∀ q j as, lb ≠ .frag q j as) : GlueF4.mbAids mb = [] := by
  cases h with
  | int x => rfl
  | frag p q i hi _ => exact absurd rfl (hnf _ _ _)
  | noprov p a res sole i _ hp => cases hp <;> rfl
  | mixed bits v pm _ hb => exact mbitAids_of_bitRel bits v pm hb

/-- **`MemInLogG` from the globals' blocks** (generic): with an empty alloca log, if every
global's `genv` pointer is mapped to a live non-code block with no pointer fragment, then every
byte of a `logG` block carries no allocation id. -/
theorem memInLogG_of_glob {q : mcfg dtyp} {x : Equiv.Whole.RunHypF3.VPos} {μ : MemMap} {mem : Mem}
    {s : VState} (hlog : ∀ aid, x.log aid = none) (hR : MemRel μ s mem)
    (hsm : s.state_memory_stack.Memory_stack_memory = x.st.1.state_memory_stack.Memory_stack_memory)
    (hG : ∀ g ∈ q.m_globals, ∀ gv addr aid, Maps.lookup g.g_ident x.st.2.2 = some gv →
      Equiv.Whole.RunHypF3.ptrOf gv = some (addr, aid) → ∃ b base k,
        μ.ι.blockOf aid = some (b, base) ∧ mem.meta? b = some k ∧ k.kind ≠ .func ∧
        k.live = .alive ∧ ∀ o q j as, mem.byteAt b o ≠ .frag q j as) :
    GlueF4.MemInLogG q x := by
  intro a mb aid0 hr hl aid ha
  rw [← hsm] at hr
  simp only [GlueF4.logG, hlog, Option.none_or] at hl
  obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨g, hg, hf⟩ := List.exists_of_findSome?_eq_some hle
  split at hf
  · rename_i gv hgv
    split at hf
    · rename_i addr aid' hp
      split at hf
      · rename_i he
        subst he
        obtain ⟨b, base, k, hb, hk, hkf, hlive, hnf⟩ := hG g hg gv addr aid' hgv hp
        obtain ⟨aid1, b', base', k', e, hb', hk', -, -, hal, -⟩ :=
          hR.bytesV' a mb aid' hr (Equiv.Bridge.VOnly.not_mapped hb)
        cases e
        rw [hb] at hb'; cases hb'
        rw [hk] at hk'; cases hk'
        have hc := hal hlive
        split at hc
        · have h0 : GlueF4.mbAids mb = [] := by
            rcases hc with hc | ⟨-, -, hc, -⟩
            · exact mbAids_of_byteRel hc (hnf _)
            · exact mbAids_of_byteRel hc (fun _ _ _ e => nomatch e)
          rw [h0] at ha; cases ha
        · exact absurd hc hkf
      · cases hf
    · cases hf
  · cases hf

/-- `hG` of `memInLogG_of_glob` from `GlobalsBlk`, `GlobalsMeta` and fragment-free global blocks. -/
theorem globHyp_of_blk {μ : MemMap} {q : mcfg dtyp} {m : Module} {genv : rmap dvalue} {mem : Mem}
    (hB : GlobalsBlk μ q m genv mem) (hK : GlobalsMeta m mem)
    (hnf : ∀ i gl, m.globals.toList[i]? = some gl → ∀ o q j as, mem.byteAt (i + 1) o ≠ .frag q j as) :
    ∀ g ∈ q.m_globals, ∀ gv addr aid, Maps.lookup g.g_ident genv = some gv →
      Equiv.Whole.RunHypF3.ptrOf gv = some (addr, aid) → ∃ b base k,
        μ.ι.blockOf aid = some (b, base) ∧ mem.meta? b = some k ∧ k.kind ≠ .func ∧
        k.live = .alive ∧ ∀ o q j as, mem.byteAt b o ≠ .frag q j as := by
  intro g hg gv addr aid hl hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hg
  obtain ⟨aid', base, k, gl, hf, hb, -, hgl, hk, -⟩ := hB i g hi
  have e : gv = DVALUE_Base (DVALUE_Pointer (base, some [aid'])) := Option.some.inj (hl.symm.trans hf)
  subst e
  simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?] at hp
  obtain ⟨-, rfl⟩ := hp
  obtain ⟨k', hk', hkind, hlive, -⟩ := hK i gl hgl
  rw [hk] at hk'; cases hk'
  exact ⟨i + 1, base, k, hb, hk, by rcases hkind with h | h <;> rw [h] <;> decide, hlive, hnf i gl hgl⟩

/-- **`hMLG` at `i32 @main()`'s entry** (`MemInLogG q (mainPos0 df b0 s0 σ2 pa)`, for any varargs pointer `pa`: the position's
memory is `σ2`'s), under
`memF3_init_F4_main0_live`'s premises (no `hnp`). -/
theorem memInLogG_entry_main0L {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL))
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {σ1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) (VState.push s0.1) = .raise_ret (σ1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) {σ2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) σ1 = .raise_ret (σ2, u))
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (pa : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    GlueF4.MemInLogG q (Equiv.Whole.GlueF3.mainPos0 df b0 s0 σ2 pa) := by
  obtain ⟨μ, h1, h2, -, h4, h5, -, -, -, hB, -⟩ :=
    memInv_init_F4_main0_pad hM hba hV hlow o sL hrun
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ := initModule_run_inv (heval_of hM) hrun
  obtain ⟨-, -, hnf⟩ := side_L hM hG hF hI
  obtain ⟨μ', -, hι, i1, -⟩ := main_varargs_F3 h1 h2 h4 h5 dt n align hv hr1 v hr2
  refine memInLogG_of_glob (μ := μ') (mem := sL.mem.pushFrame) (fun _ => rfl) i1.rel rfl ?_
  intro g hg gv addr aid hl hp
  obtain ⟨b, base, k, hb, hk, h3, h4, h5⟩ :=
    globHyp_of_blk hB (globalsMeta_init hG hF hI) (fun i _ _ o q j as => hnf _ o q j as) g hg gv addr
      aid hl hp
  exact ⟨b, base, k, hι ▸ hb, by rw [LLVM2Lean.IR.Mem.meta?_pushFrame]; exact hk, h3, h4, h5⟩

/-- **`hMLG` at `i32 @main()`'s entry** (`MemInLogG q (mainPos0 df b0 s0 σ2 pa)`, for any varargs pointer `pa`: the position's
memory is `σ2`'s), under
`memF3_init_F4_main0_live`'s premises (no `hnp`). -/
theorem memInLogG_entry_main0 {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hs : globalsSmall q = true) (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL))
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {σ1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) (VState.push s0.1) = .raise_ret (σ1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) {σ2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) σ1 = .raise_ret (σ2, u))
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (pa : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    GlueF4.MemInLogG q (Equiv.Whole.GlueF3.mainPos0 df b0 s0 σ2 pa) :=
  memInLogG_entry_main0L hM hba hV (globalsLow_of_small hM hba hV hs) o sL hrun dt n align hv hr1 v hr2
    df b0 pa

/-- **`hMLG` at `i32 @main(i32, ptr)`'s entry** (`MemInLogG q (mainPosArgc df b0 s0 pv)`, for any
`pv`), under `memF3_init_F4_argc_live`'s premises (no `hnp`). `argv`'s two blocks are new, so the
globals' blocks keep `initModule`'s bytes (`argv_old`). -/
theorem memInLogG_entry_argcL {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2)
    (f : FnId) (file : String) (hfile : file = "todo") (o : Orc) (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL))
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (pv : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    GlueF4.MemInLogG q (Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pv) := by
  obtain ⟨μ, h1, -, -, -, -, -, -, -, -, hB, -⟩ :=
    memInv_init_F4_argc_pad hM hba hV hlow f file hfile o pl sL hrun
  subst hfile
  obtain ⟨ps, mG, mC, mI, hG, hF, -, hI, c, c2, str, m1, mB, e1, e2, e3⟩ :=
    mainSetupL_run_inv (heval_of hM) hrun
  obtain ⟨-, -, hnf⟩ := side_L hM hG hF hI
  have hOld := fun {b : BlockId} (hb : b < mI.blocks.size) =>
    argv_old (bs2 := encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0)) e1 e2 hb
  rw [← e3] at hOld
  have hKI := globalsMeta_init hG hF hI
  have hK : GlobalsMeta m sL.mem := by
    intro i gl hgl
    obtain ⟨k, hk, hr⟩ := hKI i gl hgl
    exact ⟨k, (hOld (lt_of_meta hk)).1.trans hk, hr⟩
  refine memInLogG_of_glob (μ := μ) (mem := sL.mem) (fun _ => rfl) h1.rel rfl
    (globHyp_of_blk hB hK ?_)
  intro i gl hgl o' q' j as
  obtain ⟨k, hk, -⟩ := hKI i gl hgl
  rw [(hOld (lt_of_meta hk)).2 o']
  exact hnf _ o' q' j as

/-- **`hMLG` at `i32 @main(i32, ptr)`'s entry** (`MemInLogG q (mainPosArgc df b0 s0 pv)`, for any
`pv`), under `memF3_init_F4_argc_live`'s premises (no `hnp`). `argv`'s two blocks are new, so the
globals' blocks keep `initModule`'s bytes (`argv_old`). -/
theorem memInLogG_entry_argc {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hs : globalsSmall q = true)
    (f : FnId) (file : String) (hfile : file = "todo") (o : Orc) (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL))
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (pv : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    GlueF4.MemInLogG q (Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pv) :=
  memInLogG_entry_argcL hM hba hV (globalsLow_of_small hM hba hV hs) f file hfile o pl sL hrun df b0 pv

/-! ## `LocalsInLogG` at `@main`'s entry (`hLG`)

`i32 @main()`'s entry frame has no locals; `i32 @main(i32 %c, ptr %v)`'s holds `%c ↦ i32 1` (no
allocation id) and `%v ↦ argv`, which `LocalsInLogG`'s `ex = argvOf df = some v` excludes. -/

/-- **`hLG` at `i32 @main()`'s entry**: no locals, for any `ex`. -/
theorem localsInLogG_entry_main0 (q : mcfg dtyp) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (s0 : FusedS) (σ2 : VState) (pa : Vellvm.Semantics.Interfaces.Pointer.ptr) (ex : Option local_id) :
    Equiv.Whole.RelF4.LocalsInLogG q (Equiv.Whole.GlueF3.mainPos0 df b0 s0 σ2 pa) ex := by
  intro i v hv
  have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
    unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
  simp only [Equiv.Whole.GlueF3.mainPos0, Equiv.Sim.VInstr.locals, Equiv.Sim.VInstr.callStV,
    List.map_nil, List.foldr_nil] at hv
  rw [Equiv.Sim.rmap_lookup_eq] at hv
  exact absurd (h0.symm.trans hv) (by simp)

/-- **`hLG` at `i32 @main(i32 %c, ptr %v)`'s entry**, with `ex = some v` (`argv`). -/
theorem localsInLogG_entry_argc (q : mcfg dtyp) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (s0 : FusedS) (c v : raw_id) (hargs : df_args df = [c, v])
    (pv : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    Equiv.Whole.RelF4.LocalsInLogG q (Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pv) (some v) := by
  intro i w hw hne aid ha
  rcases Equiv.Whole.RelF3.lookup_argFrame_main df c v hargs pv i w hw with ⟨-, rfl⟩ | ⟨rfl, -, -⟩
  · simp [Equiv.Whole.RelF3.dvAids] at ha
  · exact absurd rfl hne

/-- `hLG` at `@main(i32, ptr)`'s entry in the form `R_F4` uses (`ex = argvOf df`). -/
theorem localsInLogG_entry_argc' (q : mcfg dtyp) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (s0 : FusedS) (c v : raw_id) (hargs : df_args df = [c, v])
    (hmain : Equiv.Fragment.isMain df.df_prototype.dc_name = true)
    (pv : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    Equiv.Whole.RelF4.LocalsInLogG q (Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pv) (Equiv.Corr.argvOf df) := by
  have : Equiv.Corr.argvOf df = some v := by simp [Equiv.Corr.argvOf, hmain, hargs]
  rw [this]; exact localsInLogG_entry_argc q df b0 s0 c v hargs pv

/-! ## `μ0.pad = padF4 m` at `@main`'s entry, with the same `μ0`

The entry lemmas above are existential in `μ0`, so the pad equation must come with the same `μ0`.
`entry_main0_pad`/`entry_argc_pad` give `hCG` with
`μ0.pad = padF4 m` (`MemInvInitF4Defs.padF4`: block `j+1`'s padding is global `j`'s type's) added;
`constGlobals_entry_main0`/`_argc` below are their projections.
For `@main()` the varargs `alloca` keeps the pad map (`MemMap.Le.pad`). -/

/-- **`hCG` and the pad equation at `i32 @main()`'s entry**, for one `μ0`. -/
theorem entry_main0_padL {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (hnp : NoInitPad m) (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL))
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {σ1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) (VState.push s0.1) = .raise_ret (σ1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) {σ2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) σ1 = .raise_ret (σ2, u)) :
    ∃ μ0, MemF3 μ0 σ2 sL.mem.pushFrame ∧ sL.accessFree = true ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsLiveE μ0 m s0.2.2 sL ∧
      GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem ∧ μ0.pad = padF4 m := by
  obtain ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, hB, hP⟩ :=
    memInv_init_F4_main0_pad hM hba hV hlow o sL hrun
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ := initModule_run_inv (heval_of hM) hrun
  have hL := globalsLive_of_blk hM h8 hB (globalsMeta_init hG hF hI) hP hnp
  have hK := constBlocksGlobal_of_init hM h1.rel.inj hB (const_init hG hF hI)
  obtain ⟨μ', hle, hι, i1, i2, i3, i4⟩ := main_varargs_F3 h1 h2 h4 h5 dt n align hv hr1 v hr2
  have hP' : PadG μ' sL.mem := by
    intro b o' hp; rw [hle.pad] at hp; exact h7 b o' hp
  exact ⟨μ', ⟨i1, i2, NoCopy.push h3, i3, i4, (NoStack.push h6).nofrag, PadG.push h7 hle⟩,
    initModule_accessFree (heval_of hM) hrun, h6, hP', GlobalsRel.of_ι h8 hι,
    hL.of_ι_pad hι hle.pad, constGlobals_of_cbgE (hK.of_ι hι), hle.pad.trans hP⟩

/-- **`hCG` and the pad equation at `i32 @main()`'s entry**, for one `μ0`. -/
theorem entry_main0_pad {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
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
      GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem ∧ μ0.pad = padF4 m :=
  entry_main0_padL hM hba hV (globalsLow_of_small hM hba hV hs) hnp o sL hrun dt n align hv hr1 v hr2

/-- **`hCG`, `argv`'s facts and the pad equation at `i32 @main(i32, ptr)`'s entry**, for one `μ0`. -/
theorem entry_argc_padL {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (hnp : NoInitPad m)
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
      GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem ∧ μ0.pad = padF4 m := by
  obtain ⟨μ, h1, h2, h3, hp, h4, h5, h6, h7, h8, hB, hP⟩ :=
    memInv_init_F4_argc_pad hM hba hV hlow f file hfile o pl sL hrun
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
    constGlobals_of_cbgE (constBlocksGlobal_of_init hM h1.rel.inj hB hconst), hP⟩
  · rw [hm] at hk; cases hk; rfl
  · rw [hm] at hk; cases hk; exact ⟨rfl, rfl⟩

/-- **`hCG`, `argv`'s facts and the pad equation at `i32 @main(i32, ptr)`'s entry**, for one `μ0`. -/
theorem entry_argc_pad {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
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
      GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem ∧ μ0.pad = padF4 m :=
  entry_argc_padL hM hba hV (globalsLow_of_small hM hba hV hs) hnp f file hfile o pl sL hrun

/-- **`ConstGlobals ↔ ConstBlocksGlobalE`**: the two bodies
are the same up to reading `ptrOf` back. -/
theorem constGlobals_iff_cbgE {q : mcfg dtyp} {μ : MemMap} {mem : Mem} {genv : rmap dvalue} :
    GlueF4.ConstGlobals μ q genv mem ↔ ConstBlocksGlobalE q μ mem genv :=
  ⟨cbgE_of_constGlobals, constGlobals_of_cbgE⟩

/-- **`hCG` at `i32 @main()`'s entry**: `ConstGlobals` at the lock's `s1.mem` (`sL.mem`, unpushed).
A projection of `entry_main0_pad` (the derivation lives in one place). -/
theorem constGlobals_entry_main0 {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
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
      GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem := by
  obtain ⟨μ0, h1, h2, h3, h4, h5, h6, h7, -⟩ :=
    entry_main0_pad hM hba hV hs hnp o sL hrun dt n align hv hr1 v hr2
  exact ⟨μ0, h1, h2, h3, h4, h5, h6, h7⟩

/-- **`hCG` at `i32 @main(i32, ptr)`'s entry**: a projection of `entry_argc_pad` (the argc `hconst`
derivation lives in `entry_argc_padL` only). -/
theorem constGlobals_entry_argc {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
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
      GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem := by
  obtain ⟨μ0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ :=
    entry_argc_pad hM hba hV hs hnp f file hfile o pl sL hrun
  exact ⟨μ0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- **`hCG` at `i32 @main()`'s entry, `GlobalsLow` form**: no `globalsSmall` (`GlobalsLow` is
vacuous without globals; `InF4D` gives it either way,
`Equiv.Ops.MemF3InitF4Live.globalsLow_of_inF4D` (file MemF3InitF4LiveLow.lean). -/
theorem constGlobals_entry_main0L {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (hnp : NoInitPad m) (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL))
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {σ1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) (VState.push s0.1) = .raise_ret (σ1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) {σ2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) σ1 = .raise_ret (σ2, u)) :
    ∃ μ0, MemF3 μ0 σ2 sL.mem.pushFrame ∧ sL.accessFree = true ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsLiveE μ0 m s0.2.2 sL ∧
      GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem := by
  obtain ⟨μ0, h1, h2, h3, h4, h5, h6, h7, -⟩ :=
    entry_main0_padL hM hba hV hlow hnp o sL hrun dt n align hv hr1 v hr2
  exact ⟨μ0, h1, h2, h3, h4, h5, h6, h7⟩

/-- **`hCG` at `i32 @main(i32, ptr)`'s entry, `GlobalsLow` form**. -/
theorem constGlobals_entry_argcL {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (hnp : NoInitPad m)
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
      GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem := by
  obtain ⟨μ0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ :=
    entry_argc_padL hM hba hV hlow hnp f file hfile o pl sL hrun
  exact ⟨μ0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

end Equiv.Whole.EntryConjF4
