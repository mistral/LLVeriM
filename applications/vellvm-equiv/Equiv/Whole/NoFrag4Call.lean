import Equiv.Whole.GlueF4
import Equiv.Sim.LocalsLive4
import Equiv.Ops.MemInvInitF4
import Equiv.Sim.NoFrag4Code
import Equiv.Ops.EntryFragHeapF4

/-!
# `NoFrag4` at the entries and across a call

`InstrF4Mem.NoFrag4` is `InvF4`'s fourth conjunct. This file has the entry
obligations and the call boundary's pieces, as `NoFrag4Code`/`NoFrag4Mem` have the code steps'.

* **The glue's entry premise `GlueF4.NoFragG`** (the `hlock` premise of
  `e1ok_main0_F4`/`e1ok_main_argc_F4`):
  * `noFrag_of_initModule`: after `initModule` at F4 (`ModF4`: every global's type is
    byte-sized, so no initialiser writes a `ptr`), **no** byte is a pointer fragment
    (`MemInvInitF4.side_L`); `noFragG_of_initModule` is its `NoFragG` (the `i32 @main()` entry).
  * `frag_of_mainSetupL`/`noFragG_of_mainSetupL`: after `mainSetupL m f "todo"`, every fragment
    byte is in `argv`'s array block `pl.blk` (the string's bytes are data bytes), which is newer
    than every global's block, so `NoFragG` holds (the `i32 @main(i32, ptr)` entry).
* **A callee's entry** (`R_F4_callee_entry`'s `hNF`, the caller's obligation in `call_step4`):
  * `noFrag4_callSt`: the callee's argument frame has `NoFrag4` at the caller's state `s1` when
    each pointer argument's allocation lies in a block without fragment bytes (`ArgBlockOk`).
    `argBlockOk_of_local` (a leaf of a caller local other than `ex`) and `argBlockOk_of_global`
    (a global's block) introduce `ArgBlockOk` for F4's two kinds of pointer operand.
  * `noFrag4_main_argc`: `@main(i32, ptr)`'s argument frame (`lock_main_argc_F4`'s entry, through
    `R_F4_callee_entry`): `%argc` is an integer and `%argv` is `argvOf df`, excluded, so
    `NoFragG s1` suffices.
* **The caller's resume** is `RelF4Walk.noFrag4_resume4`/`_add`/`_of`: from
  `GlueF4.CalleeKeep4` and the caller's `LocalsLive4`, with no premise on newly mapped
  allocations.

Instances and mutations (rule 6) on `argc_f4.ll` and `global_ptr_init.ll`: `NoFrag4CallExamples`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Equiv.Sim.InstrF3 (PtrIn)
open Equiv.Sim.InstrF4Mem (NoFrag4)
open Equiv.Sim.NoFrag4Code (NoNewFrag)
open Equiv.Bridge (MemMap)
open Equiv.Corr (VDef)
open Equiv.Sim.VInstr (callSt argFrame locals)
open Equiv.Ops.MemInvInitF4 (ModF4)
open LLVM2Lean FVM
open LLVM2Lean.IR (St Ptr Who M Module FnId CallTarget)
set_option autoImplicit false

namespace Equiv.Whole.NoFrag4Call

open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite in
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## The glue's entry premise `NoFragG` -/

/-- **`NoFragG` at `@main()`'s entry** (`e1ok_main0_F4`'s `hlock` premise): `noFrag_of_initModule`. -/
theorem noFragG_of_initModule {qv : Vellvm.Syntax.CFG.mcfg dtyp} {m : Module}
    (hM : ModF4 qv m) {o : Orc} {sL : St}
    (hrun : (letI : Who := Who.main; (LLVM2Lean.IR.initModule m : M Unit)).run o St.init =
      .ret [] (.ok (), sL)) :
    GlueF4.NoFragG sL :=
  fun b o q j as hf => absurd hf (noFrag_of_initModule hM hrun b o q j as)

/-- **`NoFragG` at `@main(i32, ptr)`'s entry** (`e1ok_main_argc_F4`'s `hlock` premise): the only
fragment bytes are in `argv`'s array block, which is no global's. -/
theorem noFragG_of_mainSetupL {qv : Vellvm.Syntax.CFG.mcfg dtyp} {m : Module}
    (hM : ModF4 qv m) {f : FnId} {o : Orc} {sL : St} {pl : Ptr}
    (hrun : (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    GlueF4.NoFragG sL := by
  obtain ⟨hfr, hgl⟩ := frag_of_mainSetupL hM hrun
  intro b o q j as hf g pg hpg hb
  have h1 := hfr b o q j as hf
  have h2 := hgl g pg hpg
  rw [hb, h1] at h2
  exact Nat.lt_irrefl _ h2

/-! ## A callee's entry -/

/-- **A pointer argument's allocation lies in a block without fragment bytes** at `s`, under `μ`. -/
def ArgBlockOk (μ : MemMap) (s : St) (aid : N) : Prop :=
  ∀ b base, μ.ι.blockOf aid = some (b, base) → ∀ o q j as, s.mem.byteAt b o ≠ .frag q j as

/-- An argument that is a leaf of a caller local other than `ex` (`%p` passed on, or a `gep` off
it): `NoFrag4`'s second clause. -/
theorem argBlockOk_of_local {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    (hN : NoFrag4 μ s ex l) {y : local_id} {u : dvalue} (hy : Maps.lookup y l = some u)
    (hey : ex ≠ some y) {a : Z} {aid : N} (hu : PtrIn (a, some [aid]) u) :
    ArgBlockOk μ s aid :=
  fun b base hb o q j as hf => (hN b o q j as hf).2 y u hy hey _ hu a aid base rfl hb

/-- An argument into a global's block (`@g`, or a `gep` off it): `NoFrag4`'s first clause. -/
theorem argBlockOk_of_global {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    (hN : NoFrag4 μ s ex l) {g : Nat} {pl : Ptr} (hpl : s.addrs.globals[g]? = some pl)
    {aid : N} {base0 : Z} (hι : μ.ι.blockOf aid = some (pl.blk, base0)) :
    ArgBlockOk μ s aid := by
  intro b base hb o q j as hf
  rw [hι] at hb
  cases hb
  exact (hN pl.blk o q j as hf).1 g pl hpl rfl

/-- **`NoFrag4` of a callee's argument frame** at the caller's state `s1`
(`R_F4_callee_entry`'s `hNF`, with `ex = argvOf dfg`, any `ex'`): each pointer argument's
allocation lies in a block without fragment bytes. The globals' clause is the caller's. -/
theorem noFrag4_argFrame {μ : MemMap} {s1 : St} {ex ex' : Option local_id} {l : local_env}
    (hN : NoFrag4 μ s1 ex l) (df : VDef) (args : List (dtyp × dvalue))
    (hargs : ∀ a ∈ args, ∀ addr aid, PtrIn (addr, some [aid]) a.2 → ArgBlockOk μ s1 aid) :
    NoFrag4 μ s1 ex' (argFrame df args).stack_vars := by
  intro b o q j as hf
  refine ⟨(hN b o q j as hf).1, fun x v hx _ p hp addr aid base hpe hab => ?_⟩
  subst hpe
  obtain ⟨a, ha, rfl⟩ := RelF3.lookup_argFrame df args x v hx
  exact hargs a ha addr aid hp b base hab o q j as hf

/-- `noFrag4_argFrame` at `callSt`'s locals, in `R_F4_callee_entry`'s `hNF` form. -/
theorem noFrag4_callSt {μ : MemMap} {s1 : St} {ex : Option local_id} {l : local_env}
    (hN : NoFrag4 μ s1 ex l) (st1 : Vellvm.Semantics.InterpretationStack.FusedS) (dfg : VDef)
    (args : List (dtyp × dvalue))
    (hargs : ∀ a ∈ args, ∀ addr aid, PtrIn (addr, some [aid]) a.2 → ArgBlockOk μ s1 aid) :
    NoFrag4 μ s1 (Equiv.Corr.argvOf dfg) (locals (callSt st1 dfg args)) :=
  noFrag4_argFrame hN dfg args hargs

/-- **`NoFrag4` of `@main(i32 %c, ptr %v)`'s argument frame** from `NoFragG`
(`lock_main_argc_F4`'s entry): `%c` holds an integer and `%v` is `argvOf df`, excluded. -/
theorem noFrag4_main_argc {μ : MemMap} {s1 : St} (hG : GlueF4.NoFragG s1) (df : VDef)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hlen : (df_args df).length = 2) (pv : Vellvm.Semantics.Interfaces.Pointer.ptr)
    (st : Vellvm.Semantics.InterpretationStack.FusedS) :
    NoFrag4 μ s1 (Equiv.Corr.argvOf df) (locals (callSt st df (Equiv.Sim.VInstr.mainArgs pv))) := by
  obtain ⟨c, v, hcv⟩ : ∃ c v, df_args df = [c, v] := by
    match h : df_args df, hlen with
    | [c, v], _ => exact ⟨c, v, rfl⟩
  have hex : Equiv.Corr.argvOf df = some v := by
    have hm : Equiv.Fragment.isMain df.df_prototype.dc_name = true := by
      show Equiv.Fragment.isMain (dc_name (df_prototype df)) = true
      rw [hn, Equiv.Sim.VMainF1.main_str]; rfl
    simp only [Equiv.Corr.argvOf, hm, ite_true, hcv]
  rw [hex]
  intro b o q j as hf
  refine ⟨hG b o q j as hf, fun x w hx hxe p hp addr aid base hpe hab => ?_⟩
  rcases RelF3.lookup_argFrame_main df c v hcv pv x w hx with ⟨-, rfl⟩ | ⟨rfl, -, -⟩
  · cases hp
  · exact hxe rfl

end Equiv.Whole.NoFrag4Call
