import Equiv.Sim.InstrF4Mem
import Equiv.Corr.Literal
import Equiv.Ops.MemHeapExamples
import Equiv.Sim.InstrF3ExcusedExamples

/-!
# Rule-6 instances of F4's locals/memory premises

* **`NoFrag4`** (`load_sim4`'s premise), on the real
  zero-oracle `mainSetupL` run of `argc_f4.ll` (`@g = global i32 7`, `i32 @main(i32, ptr)`, file
  `"todo"`, as `MemInvInitF4Examples2.memInv_init_F4_A_o0`; `argcRun`):
  * instance `argc_noFrag4`: `NoFrag4 μ sL (some argv) l` for every `μ`, with `l` binding `%argv`
    to Vellvm's `argv` pointer `(8, some [1])` and `ex = some argv`, `main`'s entry locals.
    `@g`'s block is 1, and every fragment byte is in block 5, `argv`'s array.
  * mutation `not_noFragAll`: byte 0 of block 5 is a fragment (`argvSetup` wrote `argv[0]` there), so
    the unscoped form "no fragment in any block" is false on
    this run.
  * mutation `argc_not_noFrag4_ex`: without the `argv` exclusion (`ex = none`), under a map that
    relates `argv`'s allocation to block 5 (as `memInv_init_F4_argc`'s `PtrRel` does), `NoFrag4`
    fails: the exclusion is needed.
* **`HeapPtr`/`LocalsLive4`** on `malloc(16)` from the initial states (`HeapExamples.malloc16L`,
  `free16μ`; the memory of `HeapCallSiteExamples.malloc_site_inst`'s run): `heapPtr_malloc16` and
  `localsLive4_heap`; mutations `not_heapPtr_stack` (a stack block's pointer is no `HeapPtr`) and
  `not_localsLive4_unmapped` (`%p` with an allocation the map does not relate).
* **`GlobalPtr`/`GlobalsLive4`** on `argc_f4.ll`'s module with `@g` at block 1: `globalPtr_g`,
  `globalsLive4_g`; mutations `not_globalPtr_hidden` (a hidden block) and `not_globalsLive4_genv`
  (Vellvm's `genv` binds `@g` to an unrelated allocation).
* **`ExcusedRest4`**: `store i32 4, ptr @g, align 4` to a `constant` `@g` is excused (D-0008,
  `store_const_excused`); mutation: the same aligned store to a writable `@g` is not
  (`store_global_not_excused`).
* **`GlobalOpd`**: proved at every walk position by `RelF4.globalOpd_walk4` (from `instrOkD4`'s
  `atomD4 gl` and CorrWith's name uniqueness); mutation `not_globalOpd_func`: `@main`, a function's
  name, is related by `ConstRel.func`, so `GlobalOpd` fails for it.
-/

namespace Equiv.Sim.LocalsLive4Examples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.Handlers.Local
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Sim.InstrF4Mem Equiv.Sim.InstrF3

set_option autoImplicit false
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `argc_f4.ll`'s LLVM2Lean module (as `MemInvInitF4Examples2.mA`). -/
def mA : LLVM2Lean.IR.Module := ll_file% "fixtures/vtests/argc_f4.ll"

/-- The zero oracle. -/
def o0 : Orc := ⟨fun _ => 0, fun _ => 0⟩

/-- Every fragment byte of `m` is in block `b` (decidable on a concrete memory). -/
def fragsIn (m : Mem) (b : BlockId) : Bool :=
  m.contents.toList.all fun (e : (BlockId × Nat) × Byte) =>
    match e.2 with
    | .frag .. => e.1.1 == b
    | _ => true

theorem fragsIn_sound {m : Mem} {b : BlockId} (h : fragsIn m b = true) {b' : BlockId} {o : Nat}
    {q : Ptr} {j : Fin 8} {as : AddrSpace} (hb : m.byteAt b' o = .frag q j as) : b' = b := by
  unfold Mem.byteAt at hb
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?] at hb
  cases hv : m.contents[(b', o)]? with
  | none => rw [hv] at hb; cases hb
  | some v =>
    rw [hv] at hb
    simp only [Option.getD_some] at hb
    subst hb
    have hm := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hv
    have := List.all_eq_true.mp h _ hm
    simpa using this

/-- The `mainSetupL` run of `argc_f4.ll` at `o0`: `main` is called with `argc = 1` and `argv` in
block 5; `@g` is block 1, the only global; every fragment byte is in block 5, and byte 0 of block 5
is one. -/
theorem argcRun : ∃ pl sL,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧ pl.blk = 5 ∧
    sL.addrs.globals.toList.map Ptr.blk = [1] ∧ fragsIn sL.mem 5 = true ∧
    (match sL.mem.byteAt 5 0 with | .frag .. => true | _ => false) = true := by
  have h : (match (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init with
      | .ret [] (.ok ⟨.fn 0, [.int 32 (.val v), .ptr (.val p)], [], fa⟩, s) =>
        decide (v = 1) && decide (fa = {}) && decide (p.blk = 5) &&
          decide (s.addrs.globals.toList.map Ptr.blk = [1]) && fragsIn s.mem 5 &&
          (match s.mem.byteAt 5 0 with | .frag .. => true | _ => false)
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i v p fa s heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hp⟩, hg⟩, hf⟩, hb⟩ := h
    exact ⟨p, s, heq, hp, hg, hf, hb⟩
  · cases h

/-- `%argv`. -/
def argv : local_id := .Name (string.ofString "argv")

/-- `main`'s entry locals for `argv`: `%argv` holds Vellvm's `argv` pointer `(8, some [1])`. -/
def lA : local_env :=
  Maps.add argv (DVALUE_Base (DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 1]))) Maps.empty

theorem lA_lookup {x : local_id} {v : dvalue} (h : Maps.lookup x lA = some v) : x = argv := by
  unfold lA at h
  rw [Equiv.Sim.RMLaw.lookup_add] at h
  split at h
  · rename_i h'; exact h'.symm
  · cases h

/-- **Instance**: `NoFrag4` at `main`'s entry of the argc run, for every map `μ`. -/
theorem argc_noFrag4 : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    ∀ μ : Equiv.Bridge.MemMap, NoFrag4 μ sL (some argv) lA := by
  obtain ⟨pl, sL, hrun, -, hg, hf, -⟩ := argcRun
  refine ⟨sL, ⟨pl, hrun⟩, fun μ b o q j as hb => ⟨fun g p hgp => ?_, fun x v hx hex => ?_⟩⟩
  · have h5 := fragsIn_sound hf hb
    subst h5
    have hm : p.blk ∈ sL.addrs.globals.toList.map Ptr.blk :=
      List.mem_map_of_mem (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hgp))
    rw [hg] at hm
    intro h; rw [h] at hm; simp at hm
  · exact absurd (congrArg some (lA_lookup hx)).symm hex

/-- **Mutation**: the unscoped form fails on the same run: byte 0 of `argv`'s array is a pointer
fragment. -/
theorem not_noFragAll : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    ¬ ∀ b o q j as, sL.mem.byteAt b o ≠ .frag q j as := by
  obtain ⟨pl, sL, hrun, -, -, -, hb⟩ := argcRun
  refine ⟨sL, ⟨pl, hrun⟩, fun h => ?_⟩
  revert hb
  cases e : sL.mem.byteAt 5 0 with
  | frag q j as => exact fun _ => h 5 0 q j as e
  | _ => simp

/-- The map relating Vellvm's `argv` allocation (`aid` 1) to block 5. -/
def μ5 : Equiv.Bridge.MemMap :=
  ⟨⟨fun aid => if aid = N.ofNat 1 then some (5, 0) else none⟩, fun _ => 0, fun _ _ => false,
    fun _ => false⟩

/-- **Mutation**: without excluding `argv` (`ex = none`), `NoFrag4` fails on the argc run under a
map relating `argv`'s allocation to its block. -/
theorem argc_not_noFrag4_ex : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    ¬ NoFrag4 μ5 sL none lA := by
  obtain ⟨pl, sL, hrun, -, -, -, hb⟩ := argcRun
  refine ⟨sL, ⟨pl, hrun⟩, fun h => ?_⟩
  revert hb
  cases e : sL.mem.byteAt 5 0 with
  | frag q j as =>
    intro _
    exact (h 5 0 q j as e).2 argv _ (Equiv.Sim.RMLaw.lookup_add_eq _ _ _) (by simp) _ .base (Z.ofInt 8) (N.ofNat 1) 0
      rfl (by simp [μ5])
  | _ => simp

/-! ## `HeapPtr` and `LocalsLive4`

`malloc(16)` from the initial states (`HeapExamples`, the memories of `HeapCallSiteExamples.
malloc_site_inst`'s run at `Orc.zero`): Vellvm's allocation 1 at address 8, LLVM2Lean's block 1 of
kind `heap malloc`, related by `free16μ = {1 ↦ (1, 8)}`. -/

open Equiv.Sim.LocalsLive4 (HeapPtr GlobalPtr LivePtr4 LocalsLive4 GlobalsLive4 ExcusedRest4 atomVal4)
open Equiv.Ops.HeapExamples (malloc16L free16μ)

/-- `%p`. -/
def xp : local_id := .Name (string.ofString "p")
/-- Locals with `%p` holding `(8, some [aid])`. -/
def lH (aid : N) : local_env := Maps.add xp (DVALUE_Base (DVALUE_Pointer (Z.ofInt 8, some [aid]))) Maps.empty

theorem lH_lookup {aid : N} {x : local_id} {v : dvalue} (h : Maps.lookup x (lH aid) = some v) :
    x = xp ∧ v = DVALUE_Base (DVALUE_Pointer (Z.ofInt 8, some [aid])) := by
  unfold lH at h
  rw [Equiv.Sim.RMLaw.lookup_add] at h
  split at h
  · rename_i h'; cases h; exact ⟨h'.symm, rfl⟩
  · cases h

theorem free16μ_blockOf : free16μ.ι.blockOf (N.ofNat 1) = some (1, Z.ofInt 8) := by decide +kernel

/-- Block 1 of `malloc16L` is a `malloc` heap block. -/
theorem malloc16L_meta : ∃ k, malloc16L.meta? 1 = some k ∧ k.kind = .heap .malloc := by
  have h : (match malloc16L.meta? 1 with | some k => decide (k.kind = .heap .malloc) | none => false)
    = true := by decide +kernel
  revert h; cases e : malloc16L.meta? 1 with
  | none => simp
  | some k => intro h; exact ⟨k, rfl, by simpa using h⟩

/-- **Instance**: `malloc`'s result is a `HeapPtr`. -/
theorem heapPtr_malloc16 : HeapPtr free16μ malloc16L (Z.ofInt 8, some [N.ofNat 1]) := by
  obtain ⟨k, hk, hkind⟩ := malloc16L_meta
  exact ⟨_, _, 1, _, k, .malloc, rfl, free16μ_blockOf, hk, hkind, fun _ => rfl⟩

/-- **Mutation**: the same allocation over a stack block (`InstrF3.ExcusedExamples.m1`'s `kA`) is not
a `HeapPtr`: the kind is checked. -/
theorem not_heapPtr_stack :
    ¬ HeapPtr ExcusedExamples.μ1 ExcusedExamples.m1 ((4096 : Z), some [1]) := by
  rintro ⟨addr, aid, b, base, k, fam, he, hb, hk, hkind, -⟩
  cases he
  have hb' : ExcusedExamples.μ1.ι.blockOf 1 = some (1, 4096) := by decide
  rw [hb'] at hb; cases hb
  have hk' : ExcusedExamples.m1.meta? 1 = some ExcusedExamples.kA := rfl
  rw [hk'] at hk; cases hk
  cases hkind

/-- **Instance**: `LocalsLive4` with `%p` holding `malloc`'s result, through `HeapPtr`. -/
theorem localsLive4_heap : LocalsLive4 free16μ malloc16L none (lH (N.ofNat 1)) #[] :=
  ⟨fun x v hx _ p hp => by
    obtain ⟨-, rfl⟩ := lH_lookup hx
    rw [ptrIn_vptr hp]
    exact .inr (.inl heapPtr_malloc16),
   fun w hw => by simp at hw⟩

/-- **Mutation**: `%p` with an allocation `free16μ` does not map (`aid` 2) breaks `LocalsLive4`: every
`LivePtr4` disjunct but `null` needs the allocation mapped. -/
theorem not_localsLive4_unmapped :
    ¬ LocalsLive4 free16μ malloc16L none (lH (N.ofNat 2)) #[] := by
  intro h
  have h2 : free16μ.ι.blockOf (N.ofNat 2) = none := by decide +kernel
  rcases h.1 xp _ (Equiv.Sim.RMLaw.lookup_add_eq _ _ _) (by simp) _ .base with
    ⟨_, _, _, _, _, he, hb, -⟩ | ⟨_, _, _, _, _, _, he, hb, -⟩ | ⟨_, _, _, _, _, he, hb, -⟩ | h0
  · cases he; rw [h2] at hb; cases hb
  · cases he; rw [h2] at hb; cases hb
  · cases he; rw [h2] at hb; cases hb
  · cases h0

/-! ## `GlobalPtr`, `GlobalsLive4`

`argc_f4.ll`'s module `mA` has one global, `@g`. LLVM2Lean's state `sG` has `@g` at block 1, an alive
4-byte `global` block (`kG`), and Vellvm's `genv` binds `g` to `(4096, some [1])`; `μ1` maps
allocation 1 to block 1 from 4096. -/

/-- `@g`'s block: `InstrF3.ExcusedExamples.kA` (4 bytes, aligned 4, alive) of kind `global`. -/
def kG : BlockMeta := { ExcusedExamples.kA with kind := .global }
/-- The memory with `kG` at block 1. -/
def mG : Mem := { Mem.empty with blocks := #[BlockMeta.null, kG] }
/-- LLVM2Lean's state: `@g` at block 1. -/
def sG : St := { mem := mG, addrs := { globals := #[⟨1, 0, []⟩] } }
/-- `g`. -/
def gName : raw_id := .Name (string.ofString "g")
/-- Vellvm's global environment: `@g` at `(4096, some [aid])`. -/
def genvG (aid : N) : Vellvm.Semantics.Handlers.Global.global_env :=
  Maps.add gName (DVALUE_Base (DVALUE_Pointer ((4096 : Z), some [aid]))) Maps.empty

/-- **Instance**: `@g`'s pointer is a `GlobalPtr`. -/
theorem globalPtr_g : GlobalPtr ExcusedExamples.μ1 mG ((4096 : Z), some [1]) :=
  ⟨_, _, 1, 4096, kG, rfl, by decide, rfl, .inl rfl, rfl, rfl, fun _ => rfl⟩

/-- **Mutation**: hidden (a `tail` call's), the block is no `GlobalPtr`. -/
theorem not_globalPtr_hidden :
    ¬ GlobalPtr ExcusedExamples.μ1 { Mem.empty with blocks := #[BlockMeta.null, { kG with hidden := true }] }
      ((4096 : Z), some [1]) := by
  rintro ⟨addr, aid, b, base, k, he, hb, hk, -, -, hh, -⟩
  cases he
  have hb' : ExcusedExamples.μ1.ι.blockOf 1 = some (1, 4096) := by decide
  rw [hb'] at hb; cases hb
  cases hk; cases hh

theorem mA_globals : mA.globals.size = 1 ∧ (mA.globals[0]?.map (·.name)) = some "g" := by
  decide +kernel

theorem mA_g : ∃ gl, mA.globals[0]? = some gl ∧ gl.name = "g" := by
  have h := mA_globals.2
  revert h; cases mA.globals[0]? with
  | none => simp
  | some gl => intro h; exact ⟨gl, rfl, by simpa using h⟩

/-- **Instance**: `GlobalsLive4` on `argc_f4.ll`'s module, `sG` and `genvG 1`. -/
theorem globalsLive4_g : GlobalsLive4 ExcusedExamples.μ1 mA (genvG 1) sG := by
  intro g gl hg
  have hg0 : g = 0 := by
    have hlt : (g : Nat) < mA.globals.size := (Array.getElem?_eq_some_iff.mp hg).1
    have h1 : mA.globals.size = 1 := mA_globals.1
    have : (g : Nat) < 1 := h1 ▸ hlt
    exact Nat.lt_one_iff.mp this
  subst hg0
  obtain ⟨gl', hg', hn⟩ := mA_g
  rw [hg'] at hg; cases hg
  refine ⟨((4096 : Z), some [1]), ⟨1, 0, []⟩, ?_, rfl, ?_, globalPtr_g⟩
  · rw [hn]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  · exact Equiv.Bridge.ptrRel?_sound (by decide)

/-- **Mutation**: a `genv` that binds `@g` to another allocation (2, which `μ1` does not map)
breaks `GlobalsLive4`. -/
theorem not_globalsLive4_genv : ¬ GlobalsLive4 ExcusedExamples.μ1 mA (genvG 2) sG := by
  intro h
  obtain ⟨gl, hg, hn⟩ := mA_g
  obtain ⟨pv, pl, hv, -, hrel, -⟩ := h 0 gl hg
  rw [hn] at hv
  have hl := Equiv.Sim.RMLaw.lookup_add_eq (V := dvalue) gName
    (DVALUE_Base (DVALUE_Pointer ((4096 : Z), some [2]))) Maps.empty
  unfold genvG at hv; rw [show (raw_id.Name (string.ofString "g")) = gName from rfl, hl] at hv
  cases hv
  cases hrel with
  | alloc _ _ _ _ hb =>
    have h2 : ExcusedExamples.μ1.ι.blockOf 2 = none := by decide
    rw [h2] at hb; cases hb

/-! ## `ExcusedRest4`

`store i32 4, ptr @g, align 4` through `@g`'s address read from `genv`. -/

/-- `store i32 4, ptr @g, align 4`. -/
def stG : (instr_id × instr dtyp) × Equiv.Corr.VMd :=
  ((.IVoid 0, .INSTR_Store (.DTYPE_Base (.DTYPE_I 32),
      .EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4)))
    (Equiv.Ops.ptrT, .EXP_Ident (.ID_Global gName)) [ExcusedExamples.al4]), [])

theorem atom_g : atomVal4 Maps.empty (genvG 1) (some Equiv.Ops.ptrT) (.EXP_Ident (.ID_Global gName)) =
    some (Equiv.Ops.vptr ((4096 : Z), some [1])) := by
  simp only [atomVal4, genvG, Equiv.Sim.RMLaw.lookup_add_eq]

/-- **Instance**: the store through `@g` of a `constant` global is excused (D-0008). -/
theorem store_const_excused :
    ExcusedRest4 (genvG 1) ExcusedExamples.μ1
      { Mem.empty with blocks := #[BlockMeta.null, { kG with kind := .const }] } Maps.empty stG :=
  ⟨_, atom_g, Or.inr (Or.inl ⟨4096, 1, 1, 4096, _, rfl, by decide, rfl, by decide⟩)⟩

/-- **Mutation**: the same store to the writable `kG` (aligned, in bounds, alive) is not excused. -/
theorem store_global_not_excused :
    ¬ ExcusedRest4 (genvG 1) ExcusedExamples.μ1 mG Maps.empty stG := by
  rintro ⟨a, ha, h0 | ⟨addr, aid, b, base, k, rfl, hι, hk, hx⟩ | ⟨al, p, hal, rfl, hp, -⟩⟩
  · exact absurd h0 (by decide +kernel)
  rotate_left
  · rw [atom_g] at ha; cases ha
    have hal' : Vellvm.Utils.ListUtil.find_option ann_align [ExcusedExamples.al4] = some _ := rfl
    rw [hal'] at hal; cases hal
    exact absurd hp (by decide +kernel)
  rw [atom_g] at ha
  cases ha
  have hι' : ExcusedExamples.μ1.ι.blockOf 1 = some (1, 4096) := by decide
  rw [hι'] at hι; cases hι
  have hk' : mG.meta? 1 = some kG := rfl
  rw [hk'] at hk; cases hk
  exact absurd hx (by decide +kernel)

/-! ### `GlobalOpd` -/

theorem mA_main : ∃ fn, mA.funcs[0]? = some fn ∧ fn.name = "main" := by
  cases h : mA.funcs[0]? with
  | none => exact absurd h (by decide)
  | some fn => exact ⟨fn, rfl, by
      have : (mA.funcs[0]?).map (·.name) = some "main" := by decide
      rw [h] at this; simpa using this⟩

/-- **Mutation of `GlobalOpd`**: `@main` names a function of
`argc_f4.ll`, so `ConstRel` relates it to `.func 0`, not to a global's address. -/
theorem not_globalOpd_func : ¬ GlobalOpd mA (EXP_Ident (ID_Global (Name (string.ofString "main")))) := by
  intro h
  obtain ⟨fn, hf, hn⟩ := mA_main
  obtain ⟨g, hg⟩ := h rfl _ (Equiv.Corr.ConstRel.func hf (by rw [hn]))
  cases hg

end Equiv.Sim.LocalsLive4Examples

/-- info: 'Equiv.Sim.LocalsLive4Examples.argc_noFrag4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Equiv.Sim.LocalsLive4Examples.argc_noFrag4
/-- info: 'Equiv.Sim.LocalsLive4Examples.localsLive4_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Equiv.Sim.LocalsLive4Examples.localsLive4_heap
/-- info: 'Equiv.Sim.LocalsLive4Examples.globalsLive4_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Equiv.Sim.LocalsLive4Examples.globalsLive4_g
/-- info: 'Equiv.Sim.LocalsLive4Examples.store_global_not_excused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Equiv.Sim.LocalsLive4Examples.store_global_not_excused
/-- info: 'Equiv.Sim.LocalsLive4Examples.not_globalOpd_func' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Equiv.Sim.LocalsLive4Examples.not_globalOpd_func
