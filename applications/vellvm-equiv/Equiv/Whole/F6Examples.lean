import Equiv.Whole.F6
import Equiv.Corr.ExamplesAggParam
import Equiv.Whole.F6Corpus
import Equiv.Whole.CallPremState
import Equiv.Whole.StepSideF6
import Equiv.Ops.HeapRootsExamples

namespace Equiv.Whole.F6Examples
open Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Whole.F6 Equiv.Whole.F6Corpus
set_option autoImplicit false

/-!
# Rule 6: the instances of `RunHypF6`'s clauses

`noUnnamedAddrObs_named` proves the NoUnnamedAddrObs instance `named_ptrtoint.ll` at every
position: a program with no `unnamed_addr` symbol never has `BadUnnamedObs`
(`noUnnamedAddrObs_of_none`); `noUnnamedAddrObs_named_puts` is the instance of its `puts` arm.

The other instances (`addr_reuse`, `sir_store_ok`, `dangle_icmp`,
`pun_h_cmp`) are not proved here for every `Reach6` position. That needs a state invariant over
the run, such as the stored values' ranges or allocation liveness. They are recorded as run-level
facts instead, including both runners' results. The NoWildAccess
"instances" `wild_inside`/`wild_inbounds` are mutations under the coarse `BadWild`
(`F6Mutations.not_noWildAccess_wild_inside`); NoWildAccess's instances are the programs without an
access through a pointer of no single allocation id, e.g. `named_ptrtoint.ll`.

`noPtrMix_pun_h_i64` and `noPtrMix_named` prove the NoPtrMix instances `pun_h_i64.ll` and
`named_ptrtoint.ll` at every position: a program whose `load`s all have a type with no `ptr` part
never has `BadPtrMix` (`noPtrMix_of_ptrLoadFree`: `Reach4.head_mem`, then
`not_badPtrMix_of_ptrFree`). `pun_h_i64.ll` loads `i64` over `@h`'s 8 pointer bytes, so its memory
has pointer bytes; `BadPtrMix` needs a `ptr` leaf, and there is none. The NoPtrMix instance with a
`load ptr` (`ptrmix_whole`) needs a memory fact at the load and is run-level.
`ptrmix_intbytes` and `pun_noderef` are mutations where the sides agree: arm 2 (`BadIntPtrLoad`)
excludes them conservatively at their `load ptr` over integer bytes. -/

/-- **No `unnamed_addr` symbol, no `BadUnnamedObs`**: when no global and no definition of `q` is
`unnamed_addr`, `UnnamedAid q s aid` is empty, so `BadUnnamedObs` fails at every position. -/
theorem not_badUnnamedObs_of_none (q : mcfg dtyp)
    (hg : ∀ g ∈ q.m_globals, (g_unnamed_addr g).isSome = false)
    (hd : ∀ d ∈ q.m_definitions, (dc_unnamed_addr (df_prototype d)).isSome = false)
    (F : Equiv.Whole.RunHypF3.FTab) (x : Equiv.Whole.RunHypF3.VPos) : ¬ BadUnnamedObs q F x := by
  have hU : ∀ s aid, ¬ UnnamedAid q s aid := by
    rintro s aid ⟨n, gv, c, (⟨g, hgm, -, -, hs⟩ | ⟨d, hdm, -, hs⟩), -⟩
    · rw [hg g hgm] at hs; cases hs
    · rw [hd d hdm] at hs; cases hs
  rintro (⟨-, -, -, aid, -, -, -, hu⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, aid, -, -, -, -, -, -, -, -, -, hu⟩ |
    ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, aid, -, -, -, -, -, -, -, hu⟩)
  · exact hU _ _ hu
  · exact hU _ _ hu
  · exact hU _ _ hu

/-- **NoUnnamedAddrObs for a program without `unnamed_addr` symbols** (every position, not only
the reachable ones). -/
theorem noUnnamedAddrObs_of_none (p : Equiv.Fragment.Prog)
    (hg : ∀ g ∈ (lower p).m_globals, (g_unnamed_addr g).isSome = false)
    (hd : ∀ d ∈ (lower p).m_definitions, (dc_unnamed_addr (df_prototype d)).isSome = false) :
    NoUnnamedAddrObs p := fun F x _ => not_badUnnamedObs_of_none _ hg hd F x

set_option maxRecDepth 100000 in
/-- **Instance** (NoUnnamedAddrObs): `named_ptrtoint.ll` satisfies the clause. -/
theorem noUnnamedAddrObs_named : NoUnnamedAddrObs named_ptrtointP :=
  noUnnamedAddrObs_of_none _ (by rw [lower_named_ptrtoint]; decide +kernel)
    (by rw [lower_named_ptrtoint]; decide +kernel)

/-! ## `nullpun.ll`, `nullpun5.ll`, `nullpun_ctl.ll`: F6a membership

The two NoPtrMix second-arm mutations and their control (`F6Corpus`) are in F6a (no `inttoptr`),
so `equiv_F6a_stmt` applies to them and only `RunHypF6` (`NoPtrMix`) can exclude the mutations. -/

theorem inF6a_nullpun : InF6a nullpunP := ⟨inF6_nullpun, by decide +kernel⟩
theorem inF6a_nullpun5 : InF6a nullpun5P := ⟨inF6_nullpun5, by decide +kernel⟩
theorem inF6a_nullpun_ctl : InF6a nullpun_ctlP := ⟨inF6_nullpun_ctl, by decide +kernel⟩

/-! ## `call_agg.ll`: no parameter condition

`equiv_F6_stmt`/`equiv_F6a_stmt` take no `scalarParamsD6` premise.
`call_agg.ll` (`Corr.ExamplesAggParam.aggP`: `@swap` takes and returns a `{i32, i32}` by
value) is the instance: it fails `scalarParamsD6` and is in F6a, so both statements cover it. -/

theorem inF6a_agg : InF6a Equiv.Corr.ExamplesAggParam.aggP := by
  unfold InF6a; decide +kernel
theorem not_scalarParams_agg6 : scalarParamsD6 Equiv.Corr.ExamplesAggParam.aggP = false := by
  decide +kernel

section PtrMixBytes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## NoPtrMix's two arms on the bytes (rule 6, byte level)

Arm 2 (`BadIntPtrLoad`) fires on a `ptr` leaf over integer bytes (`nullpun.ll`'s first `load ptr`,
`%s` holding `i64 0`; `ptrmix_intbytes.ll`, `pun_noderef.ll`) and never on a leaf over one pointer's eight
bytes (`ptrmix_whole.ll`, a stored pointer loaded back). The run-level facts (both sides' results)
are recorded. The Lean mutation reaching `nullpun.ll`'s first
`load ptr` on Vellvm's run is `F6PtrMixArm2Run.not_noPtrMix_nullpun`. -/

/-- **Integer bytes have no pointer bits**: the 8 bytes of an `i64` store (`BYTE_I`). -/
theorem not_hasPtrByte_intBytes (f : Nat → Vellvm.Semantics.MemoryBytes.memory_byte)
    (hf : ∀ i, ∃ x, f i = Vellvm.Semantics.DynamicValues.BYTE_I x) :
    ¬ HasPtrByte ((List.range 8).map f) := by
  rintro ⟨mb, hm, ⟨pp, idx, rfl⟩ | ⟨bits, pp, i, rfl, -⟩⟩ <;>
  · obtain ⟨j, -, hj⟩ := List.mem_map.1 hm
    obtain ⟨x, hx⟩ := hf j
    rw [hx] at hj
    cases hj

/-- **Mutation, byte level** (arm 2): a reached `ptr` leaf over integer bytes is `BadPtrMix`. -/
theorem badPtrMix_of_intBytes (F : Equiv.Whole.RunHypF3.FTab) (x : Equiv.Whole.RunHypF3.VPos)
    (f : Nat → Vellvm.Semantics.MemoryBytes.memory_byte)
    (hf : ∀ i, ∃ v, f i = Vellvm.Semantics.DynamicValues.BYTE_I v)
    (h : PtrLeafBytes F x ((List.range 8).map f)) : BadPtrMix F x :=
  Or.inr ⟨_, h, not_hasPtrByte_intBytes f hf⟩

/-- **Instance, byte level**: a reached `load` whose every `ptr` leaf lies over one pointer's eight
bytes in order (a stored pointer loaded back, `ptrmix_whole.ll`) is not `BadPtrMix`, by either arm. -/
theorem not_badPtrMix_of_onePtrBytes (F : Equiv.Whole.RunHypF3.FTab) (x : Equiv.Whole.RunHypF3.VPos)
    (h : ∀ bs, PtrLeafBytes F x bs → OnePtrBytes bs) : ¬ BadPtrMix F x := by
  rw [badPtrMix_iff]
  rintro ⟨bs, hb, hn⟩
  exact hn (h bs hb)

end PtrMixBytes

set_option maxRecDepth 100000 in
/-- **Instance** (NoUnnamedAddrObs, the `puts` arm `BadUnnamedPuts`): `named_puts.ll`, which is
`unnamed_puts.ll` without `unnamed_addr` (`puts` over a global holding the pointer `@c`; both sides
print the address byte and return 7), satisfies the clause. -/
theorem noUnnamedAddrObs_named_puts : NoUnnamedAddrObs named_putsP :=
  noUnnamedAddrObs_of_none _ (by rw [lower_named_puts]; decide +kernel)
    (by rw [lower_named_puts]; decide +kernel)

/-- An instruction that is not a `load` of a type with a `ptr` part. -/
def ptrLoadFreeI (i : Equiv.Whole.RunHypF3.VInstrT) : Bool :=
  match i.1.2 with
  | INSTR_Load t _ _ => Equiv.Corr.ptrFreeD t
  | _ => true

/-- **No `load` with a `ptr` part** in any block of any definition of `q`. -/
def ptrLoadFreeD (q : mcfg dtyp) : Bool :=
  q.m_definitions.all fun d => (blks (df_instrs d)).all fun b => b.blk_code.all ptrLoadFreeI

/-- **NoPtrMix for a program with no `ptr` load**: every `Reach6` head is an instruction of the
program (`Reach4.head_mem`), so a reached `load` has a pointer-free type and is not `BadPtrMix`
(`not_badPtrMix_of_ptrFree`). -/
theorem noPtrMix_of_ptrLoadFree {p : Equiv.Fragment.Prog}
    (h : ptrLoadFreeD (lower p) = true) : NoPtrMix p := by
  intro F x hx hbad
  obtain ⟨_, ⟨r, t, du, e, anns, md, cc, _, _, hc, -⟩, -⟩ := (badPtrMix_iff F x).1 hbad
  obtain ⟨d, hd, b, hb, hi⟩ :=
    Equiv.Whole.CallPremState.Reach4.head_mem (reach4_of_reach6 hx) hc
  have ht := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h d hd) b hb) _ hi
  exact not_badPtrMix_of_ptrFree F x r t du e anns md cc hc (by simpa [ptrLoadFreeI] using ht) hbad

set_option maxRecDepth 100000 in
/-- **Instance** (NoPtrMix): `pun_h_i64.ll` satisfies the clause. Its `load i64` reads `@h`'s
pointer bytes, but the load has no `ptr` leaf. -/
theorem noPtrMix_pun_h_i64 : NoPtrMix pun_h_i64P :=
  noPtrMix_of_ptrLoadFree (by rw [lower_pun_h_i64]; decide +kernel)

set_option maxRecDepth 100000 in
/-- **Instance** (NoPtrMix): `named_ptrtoint.ll` (no `load`) satisfies the clause. -/
theorem noPtrMix_named : NoPtrMix named_ptrtointP :=
  noPtrMix_of_ptrLoadFree (by rw [lower_named_ptrtoint]; decide +kernel)

/-! ## `select_roots.ll`: a `select` of two malloc roots

`OpSimF6.select_sim6`'s root branch, where the bound local
`x0` is in `mallocRootsD` and `RelF4.rootCode_cases` takes its `select` arm (both arms root locals,
so the result's slot is the picked root's, `llF4_push_copy`, and `StepSideF6.stepSide6_fresh'`'s
per-root `hroot` is used), has a corpus program. In `select_roots.ll` `%r = select i1 %c, ptr %a,
ptr %b` between two `malloc` results, so `%r` is a root (`selectRoots_roots`), and its instruction
is exactly the shape of `rootCode_cases`' second disjunct (`selectRoots_select`). The program is in
F6 (`F6Corpus.inF6_select_roots`), and both sides return 7. -/

/-- `@main` of `select_roots.ll`, as Vellvm lowers it. -/
def selectRootsMain : VDef := select_rootsV.m_definitions.head!
/-- `%a`, `%b`, `%r`. -/
def locA : local_id := Name (string.ofString "a")
def locB : local_id := Name (string.ofString "b")
def locR : local_id := Name (string.ofString "r")

/-- Its only block, and the code entry `%r = select …` (index 3). -/
def selectRootsBlk : VBlock := selectRootsMain.df_instrs.blks[0]'(by decide +kernel)
def selectRootsEntry : (instr_id × instr dtyp) × Equiv.Corr.VMd :=
  selectRootsBlk.blk_code[3]'(by decide +kernel)

theorem selectRootsMain_mem : selectRootsMain ∈ (lower select_rootsP).m_definitions := by
  rw [lower_select_roots]
  have hl : select_rootsV.m_definitions.length = 1 := by decide +kernel
  unfold selectRootsMain
  cases h : select_rootsV.m_definitions with
  | nil => rw [h] at hl; cases hl
  | cons d l => exact List.mem_cons.2 (.inl rfl)

/-- **The roots**: both `malloc` results and the `select` of them. -/
theorem selectRoots_roots : mallocRootsD selectRootsMain = [locA, locB, locR] := by decide +kernel

/-- `i` is a `select` whose arms are the locals `a` and `b` (a decidable test for
`rootCode_cases`' `select` shape). -/
def selectOf (a b : local_id) : instr dtyp → Bool
  | INSTR_Op (OP_Select _ _ (_, EXP_Ident (ID_Local a')) (_, EXP_Ident (ID_Local b'))) => a' == a && b' == b
  | _ => false

theorem selectOf_sound {a b : local_id} {i : instr dtyp} (h : selectOf a b i = true) :
    ∃ fm cnd t1 t2, i = INSTR_Op (OP_Select fm cnd (t1, EXP_Ident (ID_Local a))
      (t2, EXP_Ident (ID_Local b))) := by
  unfold selectOf at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, _, rfl⟩
  · cases h

/-- **The root branch of `select_sim6` is reached by the program text**: a code slot of `@main`
binds the root `%r` to a `select` of the root locals `%a` and `%b`, which is `rootCode_cases`'
`select` disjunct with all its conjuncts. -/
theorem selectRoots_select : ∃ vb ∈ selectRootsMain.df_instrs.blks, ∃ e ∈ vb.blk_code,
    slotOf e.1.1 = some locR ∧ locR ∈ mallocRootsD selectRootsMain ∧
    ∃ fm cnd t1 a t2 b0, e.1.2 = INSTR_Op (OP_Select fm cnd (t1, EXP_Ident (ID_Local a))
        (t2, EXP_Ident (ID_Local b0))) ∧
      a ∈ mallocRootsD selectRootsMain ∧ b0 ∈ mallocRootsD selectRootsMain := by
  obtain ⟨fm, cnd, t1, t2, he⟩ := selectOf_sound (a := locA) (b := locB) (i := selectRootsEntry.1.2)
    (by decide +kernel)
  refine ⟨selectRootsBlk, List.getElem_mem _, selectRootsEntry, List.getElem_mem _, by decide +kernel,
    ?_, fm, cnd, t1, locA, t2, locB, he, ?_, ?_⟩
  all_goals (rw [selectRoots_roots]; decide +kernel)

section SelectRootsMut
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Vellvm.Semantics.DynamicValues
open LLVM2Lean.IR (Ptr Val PPtr)
open Equiv.Whole.RelF4 (RootsF4 lvF4 llF4)
open Equiv.Ops.HeapSite (RootVal)
open Equiv.Ops.HeapCallExecExamples (s1 q1)
open Equiv.Ops.HeapExamples (free16μ)

/-! ### `select_sim6`'s primed `hroot`: instance and mutation at the root `%r`

Next to the `select_roots.ll` instance is a
mutation where `HeapSite.RootVal` fails. `StepSideF6.rootsF4_fresh'`'s `hroot` asks, for the root
`%r` (`locR_root`) bound to a pointer `a` on Vellvm's side and `q` in its new LLVM2Lean slot, that
`(a, q)` is a root value at the post-step `μ'`/`s'`. The memory is `malloc(16)`'s (`s1`, with
`free16μ = {1 ↦ (1, 8)}`), as in `HeapRootsExamples`.

* **Instance** (`hroot_rootV`, `selectRoots_rootsF4_inst`): `%r` holds the `malloc` result
  `(8, some [1])` and its slot holds block 1 at offset 0 (`q1`), as the `select` copies a root
  local. `hroot` holds (`HeapRootsExamples.rootVal_s1`), and `rootsF4_fresh'` gives `RootsF4` for
  the scope `[%r]`.
* **Mutation** (`not_hroot_mutV`, `selectRoots_rootsF4_mut`): `%r` holds `(16, some [1])`, 8 bytes
  into the same allocation, and its slot holds block 1 at offset 8 (`mutQ`), a related pointer
  that is not the block's start (e.g. a `getelementptr` of a root, not a `select` of roots). Then
  `RootVal` fails (`not_rootVal_mut`: `free16μ` maps allocation 1 to `(1, 8)`, not `(1, 16)`), so
  the primed `hroot` is false for this binding, and so is `RootsF4` after it, which is
  `rootsF4_fresh'`'s conclusion. -/

/-- The root pair's Vellvm side: `malloc(16)`'s result `(8, some [1])`. -/
def rootV : Equiv.Bridge.VPtr := (Z.ofInt 8, some [N.ofNat 1])
/-- The mutated pair: Vellvm's `(16, some [1])`, 8 bytes into allocation 1. -/
def mutV : Equiv.Bridge.VPtr := (Z.ofInt 16, some [N.ofNat 1])
/-- The mutated pair: LLVM2Lean's block 1 at offset 8. -/
def mutQ : Ptr := Equiv.Ops.blockPtr 1 (Z.ofInt 16) (Z.ofInt 8)

/-- **Mutation** (`RootVal`): an interior pointer of the `malloc` block is no root value. -/
theorem not_rootVal_mut : ¬ RootVal free16μ s1 mutV mutQ := by
  rintro ⟨aid, hv, hι, -⟩
  simp only [mutV, Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true, true_and] at hv
  subst hv
  revert hι; decide +kernel

theorem locR_root : locR ∈ mallocRootsD selectRootsMain := by
  rw [selectRoots_roots]; decide +kernel

theorem llF4_locR (q : Ptr) : llF4 [some locR] (#[].push (.ptr (.val q))) locR = some q := by
  simp only [llF4]
  have : [some locR].idxOf? (some locR) = some 0 := by decide +kernel
  rw [this]; rfl

theorem rootsF4_nil (l : Vellvm.Semantics.Handlers.Local.local_env) (s : LLVM2Lean.IR.St) :
    RootsF4 free16μ selectRootsMain [] l #[] s := by
  intro y _ v q _ hq
  simp [llF4] at hq

/-- `rootsF4_fresh'`'s `hroot` at `%r` in `select_roots.ll`'s `@main`, scope `[] ++ [%r]`, for the
bound pair `v`/`wv`, at `μ' = free16μ` and `s' = s1`. -/
def HrootAt (v : dvalue) (wv : Val) : Prop :=
  locR ∈ mallocRootsD selectRootsMain → ∀ a q, v = DVALUE_Base (DVALUE_Pointer a) →
    llF4 ([] ++ [some locR]) ((#[] : LLVM2Lean.IR.Env).push wv) locR = some q → RootVal free16μ s1 a q

/-- **Instance** (`hroot`): binding the root pair `(rootV, q1)` meets the primed premise. -/
theorem hroot_rootV : HrootAt (DVALUE_Base (DVALUE_Pointer rootV)) (.ptr (.val q1)) := by
  intro _ a q hv hq
  cases hv
  rw [List.nil_append, llF4_locR q1] at hq
  cases hq
  exact Equiv.Ops.HeapRootsExamples.rootVal_s1

/-- **Mutation** (`hroot`): binding the interior pair `(mutV, mutQ)` fails the primed premise. -/
theorem not_hroot_mutV : ¬ HrootAt (DVALUE_Base (DVALUE_Pointer mutV)) (.ptr (.val mutQ)) :=
  fun h => not_rootVal_mut (h locR_root mutV mutQ rfl (by rw [List.nil_append, llF4_locR]))

/-- **Instance** (`rootsF4_fresh'`): with `hroot_rootV`, `RootsF4` holds after binding `%r`. -/
theorem selectRoots_rootsF4_inst :
    RootsF4 free16μ selectRootsMain ([] ++ [some locR])
      (Maps.add locR (DVALUE_Base (DVALUE_Pointer rootV)) Maps.empty) (#[].push (.ptr (.val q1))) s1 :=
  StepSideF6.rootsF4_fresh' (rootsF4_nil _ _) rfl (Equiv.Bridge.MemMap.Le.refl _)
    (GlueF6Step.RecKeep6.refl _) rfl hroot_rootV

/-- **Mutation** (`rootsF4_fresh'`'s conclusion): after binding the interior pair to `%r`,
`RootsF4` is false. -/
theorem selectRoots_rootsF4_mut :
    ¬ RootsF4 free16μ selectRootsMain ([] ++ [some locR])
      (Maps.add locR (DVALUE_Base (DVALUE_Pointer mutV)) Maps.empty) (#[].push (.ptr (.val mutQ))) s1 :=
  fun h => not_rootVal_mut (h locR locR_root mutV mutQ
    (by simp only [lvF4, Equiv.Sim.RMLaw.lookup_add_eq]) (llF4_locR mutQ))

end SelectRootsMut

end Equiv.Whole.F6Examples
