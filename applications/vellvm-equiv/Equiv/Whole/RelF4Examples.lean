import Equiv.Corr.ExamplesF4
import Equiv.Whole.RelF4
import Equiv.Ops.HeapRootsExamples

/-!
# `GlobalsInv` on a program (instance and mutation)

`GlueF4.GlobalsInv μ q genv s`, the invariant `RelF4.R_F4` carries for globals, on Vellvm's test
`third_party/vellvm/tests/ll/global1.ll` (`@gbl = global i64 12`, read by `@main`). Vellvm's side is
`ExamplesF4.global1V`, the dump of Vellvm's OCaml parser; LLVM2Lean's side is the state `setupSt`
after `Exec.callSetup global1M` (`initModule`) at `Orc.zero`, evaluated in the kernel: `@gbl` is at
LLVM2Lean's block 1, offset 0 (`setup_globals`).

* **Instance** `globalsInv_global1`: with `@gbl` bound in `genv1 3` to the pointer of allocation
  `3` at address `16` (where Vellvm's `build_global_environment` puts it,
  `Bridge.MemExamples.global_memRel`'s table), and `μ1` mapping allocation 3 to block 1 at base 16,
  the invariant holds.
* **Mutation** `not_globalsInv_global1`: with `@gbl` bound to allocation 4, which `μ1` does not
  map, it fails, so the invariant is not vacuous.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.RelF4Examples

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Corr.ExamplesF4
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.CFG Vellvm.Semantics.DynamicValues Vellvm.Syntax.RawIdMaps
open Equiv.Bridge
open Equiv.Whole.GlueF4 (GlobalsInv)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option maxRecDepth 100000

/-- LLVM2Lean's state after `initModule global1M` at `Orc.zero` (the entry's `s1`). -/
def setupSt : St :=
  match ((Exec.callSetup global1M (0 : Nat) []).run Orc.zero St.init : T Event _) with
  | .ret _ (.ok _, s) => s
  | _ => St.init
/-- `@gbl`'s LLVM2Lean address (kernel evaluation). -/
theorem setup_globals : setupSt.addrs.globals = #[⟨1, 0, []⟩] := by decide +kernel
/-- `@gbl`. -/
def gbl : raw_id := Name (string.ofString "gbl")
/-- Vellvm's global environment with `@gbl` at allocation `aid`, address 16. -/
def genv1 (aid : Nat) : rmap dvalue := RM.add gbl (DVALUE_Base (DVALUE_Pointer (Z.ofInt 16, some [N.ofNat aid]))) RM.empty
/-- The map: allocation 3 is block 1 at base 16. -/
def μ1 : MemMap := MemMap.ofList [(N.ofNat 3, 1, Z.ofInt 16)] [(N.ofNat 3, 8)] []
theorem find_genv1 (aid : Nat) :
    RM.find gbl (genv1 aid) = some (DVALUE_Base (DVALUE_Pointer (Z.ofInt 16, some [N.ofNat aid]))) := by
  simp only [RM.find, RM.add, genv1]
  exact Std.TreeMap.getElem?_insert_self
theorem gbl_ident {g : global Vellvm.Syntax.DynamicTypes.dtyp} {i : Nat}
    (hi : global1V.m_globals[i]? = some g) : i = 0 ∧ g.g_ident = gbl := by
  have hl : global1V.m_globals.length = 1 := by decide +kernel
  have h0 : global1V.m_globals[0]?.map (·.g_ident) = some gbl := by decide +kernel
  match i, hi with
  | 0, hi => rw [hi] at h0; exact ⟨rfl, Option.some.inj h0⟩
  | n+1, hi => rw [List.getElem?_eq_none (by omega)] at hi; cases hi
/-- **Instance.** -/
theorem globalsInv_global1 : GlobalsInv μ1 global1V (genv1 3) setupSt := by
  intro i g hi
  obtain ⟨rfl, hg⟩ := gbl_ident hi
  refine ⟨(Z.ofInt 16, some [N.ofNat 3]), _, by rw [hg, find_genv1], by rw [setup_globals]; rfl, ?_⟩
  have := PtrRel.alloc (ι := μ1.ι) (Z.ofInt 16) (N.ofNat 3) 1 (Z.ofInt 16) (by decide +kernel)
  simpa using this
/-- **Mutation**: `@gbl` bound to an allocation `μ1` does not map. -/
theorem not_globalsInv_global1 : ¬ GlobalsInv μ1 global1V (genv1 4) setupSt := by
  intro h
  obtain ⟨g, hg⟩ : ∃ g, global1V.m_globals[0]? = some g :=
    Option.isSome_iff_exists.1 (by decide +kernel)
  obtain ⟨pv, pl, hf, ha, hp⟩ := h 0 g hg
  rw [(gbl_ident hg).2] at hf
  rw [setup_globals] at ha
  have hf' : pv = (Z.ofInt 16, some [N.ofNat 4]) := by
    have : RM.find gbl (genv1 4) = some (DVALUE_Base (DVALUE_Pointer (Z.ofInt 16, some [N.ofNat 4]))) := find_genv1 4
    rw [this] at hf; cases hf; rfl
  subst hf'
  generalize hv : ((Z.ofInt 16, some [N.ofNat 4]) : Equiv.Bridge.VPtr) = v at hp
  cases hp with
  | alloc a aid b base hb =>
    obtain ⟨-, h⟩ := Prod.mk.inj hv
    cases h
    have h4 : μ1.ι.blockOf (N.ofNat 4) = none := by decide +kernel
    rw [h4] at hb; cases hb
  | _ => cases hv

/-! ## The address table in the block relations

`AtBlockF4`/`MidBlockF4`/`AtTermF4` end with `s.addrs.globals = cl.s0.addrs.globals`: LLVM2Lean's
table of global addresses at the current state is the segment entry's. `atTerm_ret4` needs it for the
resume's `GlueF4.CalleeKeep4 cl.s0 s'` (its second conjunct, read at the popped state `s'`).

* **Instance** `addrsKept_global1`: at `global1.ll`'s real setup state `setupSt` (`@gbl` at block 1),
  a state with a different memory and the same table keeps it; the entry lemmas give it by `rfl`.
* **Mutation** `not_addrsKept_moved`/`not_calleeKeep4_moved`: the same state with `@gbl`'s entry
  moved to block 2 fails it, and with it `CalleeKeep4 setupSt`, so the conjunct is not vacuous. -/

/-- `setupSt` with its memory replaced (the address table unchanged). -/
def setupMem (mem : Mem) : St := setupSt.setMem mem

/-- **Instance**. -/
theorem addrsKept_global1 (mem : Mem) : (setupMem mem).addrs.globals = setupSt.addrs.globals := rfl

/-- `setupSt` with `@gbl`'s address moved to block 2. -/
def setupMoved : St := { setupSt with addrs := { setupSt.addrs with globals := #[⟨2, 0, []⟩] } }

/-- **Mutation**. -/
theorem not_addrsKept_moved : setupMoved.addrs.globals ≠ setupSt.addrs.globals := by
  rw [setup_globals]; decide

/-- **Mutation**: the resume's `CalleeKeep4` fails there. -/
theorem not_calleeKeep4_moved : ¬ GlueF4.CalleeKeep4 setupSt setupMoved :=
  fun h => not_addrsKept_moved h.2.1

/-! ## D-0019's dead-slot mask (`deadF4`, `AtBlockF4`'s `maskSc`)

* **Instance** `inF4D_puts`/`deadF4_puts`: `data/p3d-programs/F4/puts.ll` is in F4 (D side), and
  `%r`, the unused result of its `puts` call, is `@main`'s one dead local, so the mask is not empty.
* **Mutation** `not_inF4D_puts_ret`: `data/p3d-programs/F4/mut/puts_ret.ll` returns `%r`; `%r` is
  still dead (`deadF4_puts_ret`), and the program is not in F4: no F4 block reads a masked slot. -/

/-- Vellvm's `puts.ll`. -/
def putsDV : Equiv.Corr.VProg := vellvm_prog% "data/p3d-programs/F4/puts.ll.v.ast"
/-- Vellvm's `mut/puts_ret.ll`. -/
def putsRetV : Equiv.Corr.VProg := vellvm_prog% "data/p3d-programs/F4/mut/puts_ret.ll.v.ast"

/-- `%r`. -/
def locR : local_id := Name (string.ofString "r")

/-- **Instance**: in F4. -/
theorem inF4D_puts : Equiv.Corr.InF4D putsDV := by decide +kernel
/-- **Instance**: `%r` is dead. -/
theorem deadF4_puts : putsDV.m_definitions.map (Equiv.Corr.deadF4 putsDV) = [[locR]] := by
  decide +kernel
/-- **Mutation**: `%r` is still dead. -/
theorem deadF4_puts_ret : putsRetV.m_definitions.map (Equiv.Corr.deadF4 putsRetV) = [[locR]] := by
  decide +kernel
/-- **Mutation**: reading it leaves F4. -/
theorem not_inF4D_puts_ret : ¬ Equiv.Corr.InF4D putsRetV := by decide +kernel

/-! ## `malloc` roots in the block relations (`RootsF4`)

On `docs/hypotheses/f4-examples/mallocsmall.ll` (`%p = call ptr @malloc(i64 4)`), `%p` is `@main`'s one
root (`mallocRoots_small`). The states are `HeapCallExecExamples.s1` (LLVM2Lean after
`malloc(16)`, block 1) and `free16μ` (Vellvm's allocation 1 at address 8 mapped to it).

* **Instance** `rootsF4_small`: `%p` bound to Vellvm's `(8, some [1])` and, in its slot 0, to
  LLVM2Lean's `q1`; block 1 is a young `malloc` block of `s1`, so `RootsF4` holds.
* **Mutation** `not_rootsF4_small_nf`: the same binding under `s1nf`, where a live `nofree`
  activation is older than block 1 (`HeapRootsExamples.heapRootBlk_mut`): `RootsF4` fails, so the
  conjunct is not vacuous (and `free`, which it licenses, is UB there: `free_mut`). -/

/-- Vellvm's `mallocsmall.ll`. -/
def smallDV : Equiv.Corr.VProg := vellvm_prog% "docs/hypotheses/f4-examples/mallocsmall.v.ast"
/-- `%p`. -/
def locP : local_id := Name (string.ofString "p")
/-- `@main` of `mallocsmall.ll`. -/
def smallMain : Equiv.Corr.VDef := smallDV.m_definitions.head!

/-- `%p` is the root. -/
theorem mallocRoots_small : Equiv.Corr.mallocRootsD smallMain = [locP] := by decide +kernel

/-- Vellvm's locals: `%p ↦ (8, some [1])`. -/
def lSmall : Vellvm.Semantics.Handlers.Local.local_env :=
  RM.add locP (DVALUE_Base (DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 1]))) RM.empty
/-- LLVM2Lean's environment: slot 0 holds `q1`. -/
def ρSmall : Env := #[.ptr (.val Equiv.Ops.HeapCallExecExamples.q1)]

theorem lvF4_small : RelF4.lvF4 lSmall locP = some (Z.ofInt 8, some [N.ofNat 1]) := by
  decide +kernel
theorem llF4_small : RelF4.llF4 [some locP] ρSmall locP = some Equiv.Ops.HeapCallExecExamples.q1 := by
  decide +kernel

/-- **Instance**: the root holds a root value. -/
theorem rootsF4_small :
    RelF4.RootsF4 Equiv.Ops.HeapExamples.free16μ smallMain [some locP] lSmall ρSmall
      Equiv.Ops.HeapCallExecExamples.s1 := by
  intro x hx v q hv hq
  rw [mallocRoots_small, List.mem_singleton] at hx
  subst hx
  rw [lvF4_small] at hv; rw [llF4_small] at hq
  cases hv; cases hq
  exact Equiv.Ops.HeapRootsExamples.rootVal_s1

/-- **Mutation**: under an older live `nofree` activation the root's block is no root block. -/
theorem not_rootsF4_small_nf :
    ¬ RelF4.RootsF4 Equiv.Ops.HeapExamples.free16μ smallMain [some locP] lSmall ρSmall
      Equiv.Ops.HeapCallExecExamples.s1nf := by
  intro h
  obtain ⟨_, -, -, -, -, hb⟩ :=
    h locP (by rw [mallocRoots_small]; exact List.mem_singleton_self _) _ _ lvF4_small llF4_small
  exact Equiv.Ops.HeapRootsExamples.heapRootBlk_mut hb

/-! ## The live activations in the block relations (`ActsF4`)

`ActsF4 s` is `PlainActs s.acts ∧ LiveMarks s`, on the states of the `RootsF4` examples above
(`HeapCallExecExamples.s1`: LLVM2Lean after `malloc(16)`, two blocks).

* **Instance** `actsF4_s1Act`: one activation, the one `enterSt` pushes for a definition with the
  default attributes at mark 1 (`FnAttrs.act`): it is plain and its mark is within the block count.
  `actsF4_enter_s1` gets the same from the entry lemma `RelF4.actsF4_enter` with `inertAttrsL`.
* **Mutation** `not_actsF4_inacc`: the activation of a `memory(inaccessiblemem: read)` definition is
  not `kindsFree`, so `PlainActs` fails, and with it `call_step4_lib`'s `hK`
  (`acts_inacc_not_kindsFree`): the first conjunct is not vacuous.
* **Mutation** `not_actsF4_mark`: an activation marked after the last block (mark 5 over two
  blocks): `LiveMarks` fails, so the second conjunct is not vacuous. -/

open Equiv.Ops.HeapCallExecExamples (s1) in
/-- `s1` with the default activation at mark 1. -/
def s1Act : St := { s1 with acts := [({} : FnAttrs).act 1] }

theorem actsF4_s1Act : RelF4.ActsF4 s1Act := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · simp only [s1Act, List.mem_singleton] at ha; subst ha
    haveI : Who := Who.main
    exact Equiv.Ops.HeapSite.act_plain _ _ rfl
  · simp only [s1Act, List.mem_singleton] at ha; subst ha
    decide +kernel

/-- **Instance** through the entry lemma: entering a definition with the default attributes from
`s1` with no activation. -/
theorem actsF4_enter_s1 :
    RelF4.ActsF4 (haveI : Who := Who.main;
      enterSt {} 0 (({} : FnAttrs).meet {}) Equiv.Ops.HeapCallExecExamples.s1) :=
  RelF4.actsF4_enter {} 0 (by decide) (RelF4.actsF4_nil rfl)

/-- An activation of a `memory(inaccessiblemem: read)` definition. -/
def actInacc : Act := { inaccmem := .read, mark := 1 }

def s1Inacc : St := { Equiv.Ops.HeapCallExecExamples.s1 with acts := [actInacc] }

/-- `call_step4_lib`'s `hK` fails there. -/
theorem acts_inacc_not_kindsFree : s1Inacc.acts.all (·.kindsFree) = false := by decide

/-- **Mutation**: a non-plain activation. -/
theorem not_actsF4_inacc : ¬ RelF4.ActsF4 s1Inacc := by
  intro h
  haveI : Who := Who.main
  have := Equiv.Ops.HeapSite.hK_of_plain h.1
  rw [acts_inacc_not_kindsFree] at this; cases this

def s1Late : St := { Equiv.Ops.HeapCallExecExamples.s1 with acts := [{ mark := 5 }] }

/-- **Mutation**: an activation marked after the last block. -/
theorem not_actsF4_mark : ¬ RelF4.ActsF4 s1Late := by
  intro h
  have := h.2 _ (List.mem_singleton_self _)
  revert this; decide +kernel

/-! ## F4's φ conjunct: `@g` in a φ (`AtBlockF4`'s `TermF4.phiVals4`)

`AtBlockF4` reads the φ values with `TermF4.phiVals4`, which reads `@g` from Vellvm's global
environment; F3's `phiVals3` has no `@g`. The shape is `mutex_counter.O1.ll`'s
`%tries.sink11 = phi ptr [ @busy, %if.else ], [ @tries, %for.body ]` and
`strings.O1.ll`'s `phi ptr [ …, @.str.1, … ]`.

* **Instance** `phiVals4_global`: entering from `%a`, the φ `%p = phi ptr [ @g, %a ]` reads `@g`'s
  pointer in `genvG`, so the conjunct is satisfiable; `not_phiVals3_global`: F3's `phiVals3` has no
  value for it, so F3's conjunct would make `AtBlockF4` false at this block.
* **Mutation** `not_phiVals4_undef`: the φ names `@h`, which `genvG` does not bind: no value, so the
  conjunct is not vacuous. -/

/-- `@g`, `@h`, `%a` (`%p` is `locP` above). -/
def gG : raw_id := Name (string.ofString "g")
def gH : raw_id := Name (string.ofString "h")
def blkA : block_id := Name (string.ofString "a")
/-- Vellvm's global environment binding `@g` to allocation 3 at address 16. -/
def genvG : rmap dvalue := RM.add gG (DVALUE_Base (DVALUE_Pointer (Z.ofInt 16, some [N.ofNat 3]))) RM.empty
/-- `%p = phi ptr [ @x, %a ]`. -/
def phiG (x : raw_id) : List ((local_id × phi Vellvm.Syntax.DynamicTypes.dtyp) ×
    List (metadata Vellvm.Syntax.DynamicTypes.dtyp)) :=
  [((locP, Phi [] (Vellvm.Syntax.DynamicTypes.DTYPE_Base Vellvm.Syntax.DynamicTypes.DTYPE_Pointer)
    [(blkA, EXP_Ident (ID_Global x))]), [])]

/-- **Instance**: F4's φ conjunct has a value. -/
theorem phiVals4_global :
    (Equiv.Sim.TermF4.phiVals4 RM.empty genvG blkA (phiG gG)).isSome = true := by decide +kernel
/-- **Instance**: F3's has none. -/
theorem not_phiVals3_global :
    (Equiv.Sim.AtomF3.phiVals3 RM.empty blkA (phiG gG)).isSome = false := by decide +kernel
/-- **Mutation**: an undefined global has no value. -/
theorem not_phiVals4_undef :
    (Equiv.Sim.TermF4.phiVals4 RM.empty genvG blkA (phiG gH)).isSome = false := by decide +kernel

end Equiv.Whole.RelF4Examples
