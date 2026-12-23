import Equiv.Whole.F6CoverageCexRun
import Equiv.Whole.RunHypF3Ctl

/-!
# NoDanglingObs, instance at every reached position: `dangle_icmp.ll`

`dangle_icmp.ll` is one block of `@main`:
`%p = call ptr @malloc(i64 4)`, `store i32 42, ptr %p, align 4`, `call void @free(ptr %p)`,
`%c = icmp eq ptr %p, null`, `%r = select i1 %c, i32 1, i32 2`, `ret i32 %r`. The `icmp` reads the
freed pointer, which clause 5 allows (`BadDangling` looks only at accesses). This file
proves the clause on it, `NoDanglingObs dangle_icmpP`, at **every** `Reach6` position. The mutations are
`F6Dangle.not_noDanglingObs_dangle_stack` and `F6CoverageCexRun.not_noDanglingObs_uafAligned`.

The proof is a run invariant (`Inv`) over F6's machine, as in `F6PtrIntRun`:
* the call stack is empty, the terminator is the block's `ret`, and the code is the block's code
  from some index `k ≤ 5` on;
* at `k = 1` (the `store`), the state is `mallocSt s` for some `s`: the state right after
  `%p = malloc(4)` (`F6CoverageCexRun.malloc4_step`, pinned by `RunsTo.det`).

The `malloc` and the `free` are library steps (`LibCallStep.intr`; `NoLibHead` rules out the
`VStep` alternative). The other three instructions are ordinary steps
(`RunHypF3Ctl.vstep_instr_inv`; `libIntr?` is `none` and the module declares no `@puts`, so
`LibCallStep` cannot fire). After them there is no step (`vstep_ret_nil`).

`headAccessOps` is empty except at the `store`: `malloc` and `free` are not memory intrinsics
(`memIntr?`). At the `store`, `%p` evaluates to `(nk s, some [np s])` (`EvalTo.det`), and the fresh
block's first byte carries `np s` (`Bridge.read_allocHeap_in`), so the id is live. The `free` comes
after the only access, so no fact about the freed id is needed.

`store_reached` shows the instance is not vacuous: the `store` through `%p` is reached on
Vellvm's run. Standard axioms only.
-/

namespace Equiv.Whole.F6DangleIcmpRun
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.RunHypF3Reach (ptrT i32 al4 c42)
open Equiv.Whole.F6Mutations (pId)
open Equiv.Whole.FreeF4Examples (freeI ptrv)
open Equiv.Whole.F6CoverageCexRun (mallocI4 mallocSt malloc4_step hp_malloc nk np bytes4 bytes4_len
  logAfter_malloc4)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The block -/

def dgDf : definition dtyp (cfg dtyp) := dangle_icmpV.m_definitions[0]!
def dgB0 : block dtyp := (blks (df_instrs dgDf))[0]!

/-- `store i32 42, ptr %p, align 4`. -/
abbrev storeI (m : List (metadata dtyp)) : VInstrT :=
  ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local pId)) [al4]), m)

set_option maxRecDepth 10000 in
theorem dg_facts : dangle_icmpV.m_definitions = [dgDf] ∧ dangle_icmpV.m_globals = [] ∧
    RM.find (init (df_instrs dgDf)) (ocfg_map (blks (df_instrs dgDf))) = some dgB0 ∧
    df_args dgDf = [] :=
  ⟨by unfold dgDf dangle_icmpV; rfl, rfl, rfl, by unfold dgDf dangle_icmpV; rfl⟩

set_option maxRecDepth 10000 in
/-- `dangle_icmp.ll`'s block: `malloc`, `store`, `free`, two ops and the `ret`. -/
theorem dg_code : ∃ (m1 m2 m3 : List (metadata dtyp)) (iC iS : VInstrT), dgB0.blk_code =
      [mallocI4 m1, storeI m2, freeI 1 m3, iC, iS] ∧ metadata_range m1 = none ∧
    (∃ id op md, iC = ((IId id, INSTR_Op op), md)) ∧ (∃ id op md, iS = ((IId id, INSTR_Op op), md)) ∧
    ∃ iid t op md, dgB0.blk_term = ((iid, TERM_Ret (t, op)), md) := by
  refine ⟨_, _, _, _, _, rfl, ?_, ⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩, _, _, _, _, rfl⟩
  with_unfolding_all rfl

/-- Each instruction of the block is either an ordinary one (no call, no library call) or one of
Vellvm's intrinsics (`malloc`, `free`). -/
theorem dg_cls : ∀ i ∈ dgB0.blk_code,
    (isCall i = false ∧ GlueF4.libIntr? i = none ∧ GlueF4.libIO? (lower dangle_icmpP) i = false) ∨
    ∃ n, GlueF4.libIntr? i = some n := by
  obtain ⟨m1, m2, m3, iC, iS, hblk, -, ⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩, -⟩ := dg_code
  rw [hblk]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact .inr ⟨_, rfl⟩
  · exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr ⟨_, rfl⟩
  · exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl, rfl⟩

/-! ## The run invariant -/

/-- **The run invariant** (module docstring). -/
def Inv (x : VPos) : Prop :=
  x.callers = [] ∧ x.top.term = dgB0.blk_term ∧ ∃ k, k ≤ 5 ∧ x.top.code = dgB0.blk_code.drop k ∧
    (k = 1 → ∃ s, x.st = mallocSt s)

/-- A step from a block position runs the head instruction and moves to the next one. -/
theorem step_shape {F : FTab} {fr : VFrm} {i : VInstrT} {c : code dtyp} {s : FusedS}
    {log : N → Option LogE} {y : VPos} (hc : fr.code = i :: c) (hi : i ∈ dgB0.blk_code)
    (h : VStep6 (lower dangle_icmpP) F ⟨fr, [], s, log⟩ y) :
    ∃ s' log', y = ⟨{ fr with code := c }, [], s', log'⟩ ∧ RunsTo F (denote_instr i fr.va) s () s' := by
  rcases dg_cls i hi with ⟨hnc, hni, hnio⟩ | ⟨n, hn⟩
  · rcases h with ⟨⟨hs, -, -⟩ | ⟨hl, hok⟩, -⟩
    · obtain ⟨s', log', rfl, hr, -⟩ := Equiv.Whole.RunHypF3Ctl.vstep_instr_inv hc hnc hs
      exact ⟨s', log', rfl, hr⟩
    · exfalso
      cases hl with
      | intr _ _ _ _ _ _ _ _ _ hc' hn =>
        rw [hc] at hc'; cases hc'; rw [hni] at hn; cases hn
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' =>
        rw [hc] at hc'; cases hc'
        have := hok _ _ hc hni
        rw [hnio] at this; cases this
  · rcases h with ⟨⟨-, hnl, -⟩ | ⟨hl, -⟩, -⟩
    · exfalso
      have := (hnl i c hc).1
      rw [hn] at this; cases this
    · cases hl with
      | intr _ _ _ _ _ s' _ log' _ hc' _ hr =>
        rw [hc] at hc'; cases hc'
        exact ⟨s', log', rfl, hr⟩
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' _ hn' =>
        rw [hc] at hc'; cases hc'; rw [hn] at hn'; cases hn'

set_option maxRecDepth 10000 in
/-- **`Inv` is kept by F6's steps.** -/
theorem inv_step {F : FTab} {x y : VPos} (hx : Inv x) (h : VStep6 (lower dangle_icmpP) F x y) : Inv y := by
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨hcs, hterm, k, hk, hcode, h1⟩ := hx
  simp only at hcs hterm hcode h1
  subst hcs
  obtain ⟨m1, m2, m3, iC, iS, hblk, hm1, -, -, iid, tr, opr, mdr, hret⟩ := dg_code
  cases hc : fr.code with
  | nil =>
    exfalso
    rcases h with ⟨⟨hs, -, -⟩ | ⟨hl, -⟩, -⟩
    · exact Equiv.Whole.RunHypF3Ctl.vstep_ret_nil hc iid tr opr mdr (hterm.trans hret) hs
    · cases hl with
      | intr _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
  | cons i c =>
    have hi : i ∈ dgB0.blk_code := List.mem_of_mem_drop (by rw [← hcode, hc]; exact List.mem_cons_self)
    obtain ⟨s', log', rfl, hr⟩ := step_shape hc hi h
    have hc' : c = dgB0.blk_code.drop (k + 1) := by
      rw [← List.tail_drop, ← hcode, hc]; rfl
    have hk' : k + 1 ≤ 5 := by
      have hlen : dgB0.blk_code.length = 5 := by rw [hblk]; rfl
      have : (dgB0.blk_code.drop k).length ≠ 0 := by rw [← hcode, hc]; simp
      rw [List.length_drop, hlen] at this
      omega
    refine ⟨rfl, hterm, k + 1, hk', hc', fun h1' => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    rw [hblk] at hcode
    simp only [List.drop, hc, List.cons.injEq] at hcode
    obtain ⟨rfl, -⟩ := hcode
    exact ⟨s, (Equiv.Whole.RunHypF3Reach.RunsTo.det hr (malloc4_step F m1 hm1 fr.va s)).2⟩

theorem inv_steps {F : FTab} {x y : VPos} (hx : Inv x) (h : VSteps6 (lower dangle_icmpP) F x y) : Inv y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (inv_step hx h1)

set_option maxRecDepth 10000 in
/-- **Every reached position of `dangle_icmp.ll` satisfies `Inv`.** -/
theorem reach_inv {F : FTab} {x : VPos} (h : Reach6 dangle_icmpP F x) : Inv x := by
  obtain ⟨fv, a, s0, x0, -, he, hs, -, -, -, -, -, -, ha⟩ := h
  refine inv_steps ?_ hs
  obtain ⟨hdf, -, hfind, hargs⟩ := dg_facts
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, -, -, hb, hcomb, hA, hS, rfl⟩ := he
  rw [lower_dangle_icmp, hdf] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm
  rw [hfind] at hb; cases hb
  exact ⟨rfl, rfl, 0, by omega, rfl, fun h => by omega⟩

/-! ## NoDanglingObs -/

set_option maxRecDepth 10000 in
/-- **Instance** (NoDanglingObs):
`dangle_icmp.ll` has no access through a dangling pointer at any `Reach6` position. Its only access
is the `store` through `%p` right after `%p = malloc(4)`, whose block is live; the `icmp` of the
freed `%p` is not an access. -/
theorem noDanglingObs_dangle_icmp : NoDanglingObs dangle_icmpP := by
  intro F x hR hB
  obtain ⟨o, v, c, aid, ho, hev, hpo, hnl⟩ := hB
  obtain ⟨-, -, k, hk, hcode, h1⟩ := reach_inv hR
  obtain ⟨m1, m2, m3, iC, iS, hblk, -, ⟨idC, opC, mdC, rfl⟩, ⟨idS, opS, mdS, rfl⟩, -⟩ := dg_code
  rw [hblk] at hcode
  unfold headAccessOps headAccess GlueF4.headMemIntr at ho
  have hmM : Equiv.Corr.memIntr? (string% "malloc") = none := by decide +kernel
  have hmF : Equiv.Corr.memIntr? (string% "free") = none := by decide +kernel
  rcases k with _ | _ | _ | _ | _ | _ | k
  · rw [hcode] at ho
    simp [hmM] at ho
  · obtain ⟨s, hs⟩ := h1 rfl
    rw [hcode] at ho
    simp only [List.drop, List.mem_append, List.mem_singleton] at ho
    rcases ho with rfl | ho
    · have hev' : EvalTo F (some ptrT) (EXP_Ident (ID_Local pId)) x.st (ptrv (nk s) (np s)) :=
        fun r _ k => VRun_atom r _ _ k _ _ (by simp only [atomVal]; rw [hs]; exact hp_malloc s)
      rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev hev'] at hpo
      simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hpo
      obtain ⟨-, rfl⟩ := hpo
      apply hnl
      rw [hs]
      exact ⟨_, _, Equiv.Bridge.read_allocHeap_in { s.1 with state_provenance := np s } (np s) (nk s) bytes4 0
        (by rw [bytes4_len]; omega)⟩
    · simp at ho
  · rw [hcode] at ho
    simp [hmF] at ho
  · rw [hcode] at ho
    simp at ho
  · rw [hcode] at ho
    simp at ho
  · rw [hcode] at ho
    simp at ho
  · omega

/-! ## Non-vacuity: the `store` through `%p` is reached -/

set_option maxRecDepth 100000 in
theorem modF4_dg : Equiv.Ops.MemInvInitF4.ModF4 (lower dangle_icmpP) dangle_icmpM where
  globals := by rw [lower_dangle_icmp]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_dangle_icmp]; decide +kernel
  nodup := by rw [lower_dangle_icmp]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The instance is not vacuous**: Vellvm's run of `dangle_icmp.ll` reaches the `store` through
`%p` (after the `malloc` step), so `noDanglingObs_dangle_icmp` is checked at a position whose
`headAccessOps` is not empty. -/
theorem store_reached : ∃ F x, Reach6 dangle_icmpP F x ∧
    headAccessOps x = [(ptrT, EXP_Ident (ID_Local pId))] := by
  obtain ⟨hdf, hgl, hfind, hargs⟩ := dg_facts
  obtain ⟨m1, m2, m3, iC, iS, hblk, hm1, -, -, -⟩ := dg_code
  obtain ⟨F, x, hR, hx, -⟩ := Equiv.Whole.F6Mutations.reach6_main0_entry dangle_icmpP dangle_icmpM dgDf dgB0
    modF4_dg (by rw [lower_dangle_icmp]; decide +kernel) (by rw [lower_dangle_icmp]; decide +kernel)
    (by rw [lower_dangle_icmp, hgl]; decide) (by rw [lower_dangle_icmp, hgl]; decide)
    (by rw [lower_dangle_icmp, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold dgDf dangle_icmpV; rfl) hargs hfind
  have hxc : x.top.code = mallocI4 m1 :: [storeI m2, freeI 1 m3, iC, iS] := by rw [hx, hblk]
  let st := x.st
  have r1 : RunsTo F _ st () (mallocSt st) := malloc4_step F m1 hm1 x.top.va st
  have st1 : VStep6 (lower dangle_icmpP) F x ⟨{ x.top with code := [storeI m2, freeI 1 m3, iC, iS] },
      x.callers, mallocSt st, _⟩ :=
    ⟨.inr ⟨GlueF4.LibCallStep.intr x.top _ _ x.callers st _ x.log _ (string% "malloc") hxc rfl r1
      (logAfter_malloc4 F m1 st _ x.log (nk st) (np st) (hp_malloc st)),
      GlueF4.LibHeadOK.of_intr hxc rfl⟩, rfl⟩
  exact ⟨F, _, Equiv.Whole.F6Mutations.Reach6.steps hR (.step st1 (.refl _)),
    by simp [headAccessOps, headAccess, GlueF4.headMemIntr]⟩

end Equiv.Whole.F6DangleIcmpRun
