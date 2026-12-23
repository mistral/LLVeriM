import Equiv.Whole.GlueF6Step
import Equiv.Ops.MemF3InitF4Const

/-!
# F6 glue: `UnnamedOk6` at the entry and across every memory step

`GlueF6Step.UnnamedOk6 q μ st mem` (F6's single text for the `unnamed` side condition `hun`): every
block that `μ` maps and that LLVM2Lean marks `unnamed` is the block of an `unnamed_addr` constant
global or function of `q` (`F6.UnnamedAid`, read at the Vellvm state `st`). Its consumers are
`PtrOpStep6`'s `hun` and `callPuts6`'s `hun`. This file is its producer: it holds at `@main`'s
entry and every F6 memory step keeps it.

**Why it holds.**
* `unnamed` is a field of `Fixed`, so a step that keeps every block's fixed fields
  (`GlueF3.FixedKept`) keeps `unnamedAt` of every old block. Every LLVM2Lean memory operation of F6
  either does that or also appends one block (`alloca`, `malloc`) whose `unnamed` is `false`.
* `UnnamedAid` reads the Vellvm state only through its global environment `st.2.2`, which no F6
  step changes after the entry (`UnnamedOk6.of_genv`).
* At the entry, `μ` maps only the globals' allocations, global `j`'s to block `j + 1`
  (`post_initG_back`'s last conjunct), and `initModule` allocates global `j`'s block with
  `unnamed := gl.isConst && gl.unnamedAddr` (`GChain.blocks`). `GlobalRel` gives
  `gl.isConst = g.g_constant` and `gl.unnamedAddr = (g_unnamed_addr g).isSome`, and `GlobalsBlk`
  puts global `j`'s `genv` pointer at the mapped aid, so the aid is `UnnamedAid` (`unnamedOk6_of_init`).
  `argv`'s two blocks are not `unnamed` (`allocGlobal … false c`, default `unnamed := false`).

**Results, per class of step** (each step cites one lemma). The keep lemmas are
`RelF6Unnamed`'s; this
file keeps only the entry:

| step | lemma |
|---|---|
| any step keeping the fixed fields, map extended, new blocks not `unnamed` | `UnnamedOk6.step` |
| any step keeping the fixed fields, same map | `UnnamedOk6.fixedKept` |
| Vellvm state change with the same global environment | `UnnamedOk6.of_genv` |
| `alloca` | `unnamedOk6_alloca` |
| `malloc` | `unnamedOk6_malloc` |
| `free` | `unnamedOk6_free` |
| `escape`, `ptrtoint` | `unnamedOk6_escape` |
| `setLive` (lifetime markers) | `unnamedOk6_setLive` |
| `store` / `writeBytes` / `memcpy` / `memmove` | `unnamedOk6_store` / `_writeBytes` / `_memcpy` / `_memmove` |
| `memset` (`check`, then `writeBytes`) | `unnamedOk6_writeBytes` |
| `pushFrame` (call) | `unnamedOk6_pushFrame` |
| `popFrame` (return) | `unnamedOk6_popFrame` |
| entry, `i32 main()` (`initModule`) | `unnamedOk6_initModule` |
| entry, `i32 main(i32, ptr)` (`mainSetupL`) | `unnamedOk6_mainSetupL` |

The general entry lemma is `unnamedOk6_of_init` (`ModF4`, `μ.ι.Injective`, `GlobalsBlk`, and the
mapped blocks being globals' blocks), modelled on `MemF3InitF4Const.constBlocksGlobal_of_init`.

`MemRel.mapped` (from `MemF6.inv.rel`) is the `hmap` premise of the keep lemmas. All keep-lemma
names above are in namespace `Equiv.Whole.RelF6Unnamed`.

Rule 6 is in section `Examples`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.InterpretationStack
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Bridge (MemMap VState)
open Equiv.Whole.GlueF3 (FixedKept)
open Equiv.Whole.F6 (UnnamedAid)
open Equiv.Whole.GlueF6Step (UnnamedOk6)
open Equiv.Ops.MemInvInitF4 (GChain FChain IChain GlobalsBlk ModF4 forall2_length forall2_getElem?
  initModule_run_inv mainSetupL_run_inv allocGlobal_eq)

open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.GlueF6Unnamed

/-! ## Entry -/

/-- **`UnnamedOk6` from the entry's facts** (module docstring): `μ` is injective, global `j`'s
`genv` pointer has an aid that `μ` maps to block `j + 1` (`GlobalsBlk`), every mapped block is a
global's (`hmapG`, `post_initG_back`'s last conjunct), and every `unnamed` global block `j + 1` is
global `j`'s with `isConst && unnamedAddr` (`hunn`, from `GChain.blocks`). -/
theorem unnamedOk6_of_init {q : mcfg dtyp} {m : Module} {μ : MemMap}
    {st : FusedS} {mem : Mem} (hM : ModF4 q m) (hinj : μ.ι.Injective)
    (hB : GlobalsBlk μ q m st.2.2 mem)
    (hmapG : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ j, j < q.m_globals.length ∧ b = j + 1)
    (hunn : ∀ (j : Nat) gl, m.globals.toList[j]? = some gl → mem.unnamedAt (j + 1) = true →
      gl.isConst = true ∧ gl.unnamedAddr = true) :
    UnnamedOk6 q μ st mem := by
  intro aid b base hb hu
  obtain ⟨j, hj, rfl⟩ := hmapG aid b base hb
  have hlen := forall2_length hM.globals
  obtain ⟨aid', base', k, gl, hf, hb', -, hgl, -, -, -⟩ := hB j _ (List.getElem?_eq_getElem hj)
  obtain rfl := hinj.2 _ _ _ _ _ hb hb'
  have hR := forall2_getElem? hM.globals (List.getElem?_eq_getElem hj) hgl
  obtain ⟨hc, hua⟩ := hunn j gl hgl hu
  refine ⟨q.m_globals[j].g_ident, _, base', Or.inl ⟨q.m_globals[j], List.getElem_mem hj, rfl,
    hR.2.2.1 ▸ hc, ?_⟩, hf, rfl⟩
  have h10 := hR.2.2.2.2.2.2.2.2.1
  rw [hua] at h10
  exact h10.symm

/-- The `unnamed` blocks after `initModule`'s chains: a global block `j + 1` that is `unnamed`
belongs to a constant `unnamed_addr` global. -/
theorem unnamed_init {m : Module} {ps : List Ptr} {mG mC mI : Mem}
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain mC (m.globals.toList.zip ps) mI)) :
    ∀ (j : Nat) gl, m.globals.toList[j]? = some gl → mI.unnamedAt (j + 1) = true →
      gl.isConst = true ∧ gl.unnamedAddr = true := by
  intro j gl hgl hu
  obtain ⟨-, hsz, -, hi⟩ := hG.blocks
  have hj : j < m.globals.toList.length := (List.getElem?_eq_some_iff.1 hgl).1
  obtain ⟨-, x, -, hx⟩ := hi j hj
  have h1 : Mem.empty.blocks.size = 1 := rfl
  rw [h1, Nat.add_comm] at hx
  obtain ⟨-, hFo⟩ := hF.meta?_old
  have hlt : j + 1 < mG.blocks.size := by rw [hsz, h1]; omega
  have hk : mI.meta? (j + 1) = mG.meta? (j + 1) := by
    letI : Who := Who.main
    rw [hI.meta?, hFo _ hlt]
  have hgj : m.globals.toList[j] = gl := (List.getElem?_eq_some_iff.1 hgl).2
  simp only [Mem.unnamedAt, hk, hx, Option.map_some, Option.getD_some, Bool.and_eq_true, hgj] at hu
  exact hu

/-- **`UnnamedOk6` at `i32 main()`'s entry** (`initModule`'s end memory), for a map onto the
globals' blocks. -/
theorem unnamedOk6_initModule {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    {o : Orc} {s1 : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret l (.ok (), s1))
    {μ : MemMap} {st : FusedS} (hinj : μ.ι.Injective)
    (hB : GlobalsBlk μ q m st.2.2 s1.mem)
    (hmapG : ∀ aid b base, μ.ι.blockOf aid = some (b, base) →
      ∃ j, j < q.m_globals.length ∧ b = j + 1) :
    UnnamedOk6 q μ st s1.mem := by
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ :=
    initModule_run_inv (Equiv.Ops.MemInvInitF4.heval_of hM) hrun
  exact unnamedOk6_of_init hM hinj hB hmapG (unnamed_init hG hF hI)

/-- **`UnnamedOk6` at `i32 main(i32, ptr)`'s entry** (`mainSetupL`'s end memory: `initModule`, then
`argv`'s two blocks, which are not `unnamed`), for a map onto the globals' blocks and `argv`'s
(`hmapG` may name any block; only `unnamed` ones matter, and `argv`'s are not). -/
theorem unnamedOk6_mainSetupL {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    {f : FnId} {o : Orc} {pl : Ptr} {s1 : St}
    (hrun : (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1))
    {μ : MemMap} {st : FusedS} (hinj : μ.ι.Injective)
    (hB : GlobalsBlk μ q m st.2.2 s1.mem)
    (hmapG : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → s1.mem.unnamedAt b = true →
      ∃ j, j < q.m_globals.length ∧ b = j + 1) :
    UnnamedOk6 q μ st s1.mem := by
  obtain ⟨ps, mG, mC, mI, hG, hF, -, hI, c, c2, str, m1, mB, e1, e2, e3⟩ :=
    mainSetupL_run_inv (Equiv.Ops.MemInvInitF4.heval_of hM) hrun
  have hunI := unnamed_init hG hF hI
  obtain ⟨-, hsz1, hold1, -⟩ := allocGlobal_eq e1
  obtain ⟨-, -, hold2, -⟩ := allocGlobal_eq e2
  -- the globals' blocks keep their records through `argv`'s two blocks
  have hOld : ∀ b, b < mI.blocks.size → s1.mem.meta? b = mI.meta? b := by
    intro b hb
    rw [e3, Mem.meta?_writeBytes, hold2 b (by rw [Mem.blocks_writeBytes, hsz1]; omega),
      Mem.meta?_writeBytes, hold1 b hb]
  intro aid b base hb hu
  obtain ⟨j, hj, rfl⟩ := hmapG aid _ base hb hu
  have hlen := forall2_length hM.globals
  obtain ⟨aid', base', k, gl, hf, hb', -, hgl, hk, -, -⟩ := hB j _ (List.getElem?_eq_getElem hj)
  obtain rfl := hinj.2 _ _ _ _ _ hb hb'
  have hR := forall2_getElem? hM.globals (List.getElem?_eq_getElem hj) hgl
  have hlt : j + 1 < mI.blocks.size := by
    obtain ⟨-, hszG, -⟩ := hG.blocks
    obtain ⟨hFle, -⟩ := hF.meta?_old
    have : mI.blocks.size = mC.blocks.size := by
      letI : Who := Who.main; simp only [hI.blocks_eq]
    have h1 : Mem.empty.blocks.size = 1 := rfl
    have hjl : j < m.globals.toList.length := hlen ▸ hj
    omega
  have huI : mI.unnamedAt (j + 1) = true := by
    simp only [Mem.unnamedAt, ← hOld _ hlt] at hu ⊢; exact hu
  obtain ⟨hc, hua⟩ := hunI j gl hgl huI
  refine ⟨q.m_globals[j].g_ident, _, base', Or.inl ⟨q.m_globals[j], List.getElem_mem hj, rfl,
    hR.2.2.1 ▸ hc, ?_⟩, hf, rfl⟩
  have h10 := hR.2.2.2.2.2.2.2.2.1
  rw [hua] at h10
  exact h10.symm

end Equiv.Whole.GlueF6Unnamed
