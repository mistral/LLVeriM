import LLVM2Lean
import Equiv.Ops.HeapRoots
import Equiv.Ops.HeapCallCloseExamples
import Equiv.Ops.MemHeapExamples
import Equiv.Corr.Literal

/-!
# `HeapRoots` on `malloc(16)` and on two corpus programs (rule 6)

* Instances: after `malloc(16)` (`s1`, block 1 = `q1`) block 1 is a root block
  (`heapRootBlk_s1`), and Vellvm's `(8, some [1])` with `q1` is a root value under
  `free16μ = {1 ↦ (1, 8)}` (`rootVal_s1`), so `fnNofreeOnly_free` gives LLVM2Lean's
  `nofree`-only check false at `free(q1)` (`fnNofreeOnly_inst`). `RootsInv` after binding one root
  local (`rootsInv_inst`).
* `freeOk` on `free_start.ll` (two `malloc`s, each freed through its own local): `freeOk` holds for
  every definition (`freeOk_free_start`), and `freeOk_call` gives a single root local as the
  argument of each `free` (`freeOk_call_inst`).
* Mutations: with a live `nofree` activation older than block 1 (`s1nf`), block 1 is no root block
  (`heapRootBlk_mut`), so no `RootVal` exists there. On `nofree_fn_free.ll` (`@killer` frees its
  parameter `%p`, which is no `malloc` root of `@killer`) `freeOk` fails (`freeOk_nofree_fn_free`),
  so F4 excludes the program whose `free` would need the older-block case.
* `nofree` on definitions: inside a `nofree` activation, `free` of the block
  its own `malloc(16)` made has `fnNofreeOnly` false (`fnNofreeOnly_nf_inst`); with the `nofree`
  activation newer than the block (`s1nf`) it is true (`fnNofreeOnly_mut`).
-/

namespace Equiv.Ops.HeapRootsExamples
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Ops Equiv.Ops.HeapSite
open Equiv.Ops.HeapCallExecExamples (s1 q1 s1nf)
open Equiv.Ops.HeapCallCloseExamples (plain_s1 young_s1 young_mut)
open Equiv.Ops.HeapExamples (free16μ malloc16L)

local instance : Who := Who.main

/-- **Instance**: block 1 after `malloc(16)` is a root block. -/
theorem heapRootBlk_s1 : HeapRootBlk s1 q1.blk := by
  refine ⟨?_, young_s1⟩
  have h : (malloc16L.meta? 1).map (fun k => decide (k.kind = .heap .malloc)) = some true := by
    decide +kernel
  cases hk : malloc16L.meta? 1 with
  | none => rw [hk] at h; cases h
  | some k =>
    rw [hk] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    exact ⟨k, hk, h⟩

/-- **Instance**: Vellvm's `malloc(16)` result `(8, some [1])` and `q1` are a root value. -/
theorem rootVal_s1 : RootVal free16μ s1 (Z.ofInt 8, some [N.ofNat 1]) q1 :=
  ⟨N.ofNat 1, rfl, by decide +kernel, rfl, by decide +kernel, heapRootBlk_s1⟩

/-- **Instance**: LLVM2Lean's `nofree`-only check is false at `free(q1)`. -/
theorem fnNofreeOnly_inst (via : Option Ptr) : (pushed {} s1).fnNofreeOnly q1.blk via = false :=
  fnNofreeOnly_free plain_s1 rootVal_s1 rfl via

/-- **Instance**: one root local bound, the invariant holds. -/
theorem rootsInv_inst :
    RootsInv free16μ s1 [0] (upd (fun _ => none) 0 (some (Z.ofInt 8, some [N.ofNat 1])))
      (upd (fun _ => none) (0 : Nat) (some q1)) :=
  rootsInv_bind_root (rootsInv_empty _ _ _) 0 rootVal_s1

/-- **Mutation**: under a live `nofree` activation older than block 1, block 1 is no root block. -/
theorem heapRootBlk_mut : ¬ HeapRootBlk s1nf q1.blk := fun h => young_mut h.2

/-! ## `freeOk` on programs -/

open Equiv.FragX Equiv.Fragment Vellvm.Syntax.LLVMAst

def freeStartP : Prog := vellvm_ast% "fixtures/d0042/free_start.v.ast"
def nofreeFnFreeP : Prog :=
  vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/coverage/nofree_fn_free.ll.v.ast"

/-- **Instance**: every definition of `free_start.ll` frees only root locals. -/
theorem freeOk_free_start :
    (defs freeStartP).all (freeOk ((decls freeStartP).map (·.dc_name))) = true := by
  decide +kernel

/-- **Instance** of `freeOk_call`: at every `free` of `free_start.ll`, the argument is one root
local. -/
theorem freeOk_call_inst {d} (hd : d ∈ defs freeStartP) {b : block typ} (hb : b ∈ blocksOf d)
    {iid : instr_id} {t : typ} {args : List (texp typ × List param_attr)}
    {anns : List (annotation typ)} {obs : List (operand_bundle typ)} {md : List (metadata typ)}
    (hi : ((iid, INSTR_Call (t, EXP_Ident (ID_Global (nm "free"))) args anns obs), md) ∈
      b.blk_code) :
    ∃ x τ pa, args = [((τ, EXP_Ident (ID_Local x)), pa)] ∧ (mallocRoots d).contains x = true :=
  freeOk_call (List.all_eq_true.1 freeOk_free_start d hd) (by decide +kernel) hb hi

/-- **Mutation**: `@killer` of `nofree_fn_free.ll` frees its parameter, which is no root. -/
theorem freeOk_nofree_fn_free :
    (defs nofreeFnFreeP).all (freeOk ((decls nofreeFnFreeP).map (·.dc_name))) = false := by
  decide +kernel

/-! ## `nofree` on definitions -/

open Equiv.Ops.HeapCallExecExamples (s0)

/-- An F4 definition declared `nofree`, entered at `s0` (its mark is `s0`'s block count). -/
def nfActs : List Act := [{ nofree := true, mark := s0.mem.blocks.size }]

/-- After the `nofree` definition's `malloc(16)`: block 1 under the `nofree` activation. -/
def s1f : St := s1.setActs nfActs

theorem live_nf : LiveMarks (s0.setActs nfActs) := by
  intro a ha; simp only [StG.setActs, nfActs, List.mem_singleton] at ha; subst ha; exact Nat.le_refl _

theorem plain_nf : PlainActs nfActs := by
  intro a ha; simp only [nfActs, List.mem_singleton] at ha; subst ha; exact ⟨rfl, rfl, rfl⟩

/-- **Instance**: inside a `nofree` definition, `free` of the block its own `malloc(16)` made is not
decided by `nofree`: `fnNofreeOnly_malloc` from `LiveMarks` and `PlainActs`. -/
theorem fnNofreeOnly_nf_inst (via : Option Ptr) : (pushed {} s1f).fnNofreeOnly q1.blk via = false :=
  fnNofreeOnly_malloc (s := s0.setActs nfActs) (s' := s1f) plain_nf live_nf (by decide)
    Equiv.Ops.HeapCallSiteExamples.malloc16_ok rfl rfl via

/-- The same, checked by evaluation. -/
example : (pushed {} s1f).fnNofreeOnly q1.blk (some q1) = false := by decide +kernel

/-- **Mutation**: a live `nofree` activation that began after block 1 was made (`s1nf`, mark 2): the
`nofree`-only check is true, so a `free` of an older block is decided by `nofree` alone. F4 excludes
it syntactically: on `nofree_fn_free.ll` (`@killer` is `nofree` and frees its parameter) `freeOk`
fails (`freeOk_nofree_fn_free`). -/
theorem fnNofreeOnly_mut : (pushed {} s1nf).fnNofreeOnly q1.blk (some q1) = true := by
  decide +kernel

end Equiv.Ops.HeapRootsExamples
