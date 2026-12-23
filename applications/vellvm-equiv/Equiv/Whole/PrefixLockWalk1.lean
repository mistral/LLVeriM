import Equiv.Whole.PrefixLockInstrLeg
import Equiv.Whole.RelF4Walk
import Equiv.Whole.WalkLibF4
import Equiv.Whole.UBFreeF4ConverseExact

/-!
# `walkStep4X1_stmt`

`PrefixLockInstrLeg.walkStep4X1_stmt` (one code step at `InvX`, as **one** `VStep4`, the excuse at
the head as `Bad4 q F x`) from two named premises, the single-step forms of the converse's two
walk wrappers:

* `WalkOk4X1`: `UBFreeF4Converse4.walk_ok4_exact`'s statement
  with `VStep4` for `VSteps4` (`walk_ok4` builds `VSteps4.single ⟨…⟩`, RelF4Walk `hVS4`).
* `WalkLib4X1`: `RelF4.walk_step4_lib_exact`'s statement (no `hX`) with
  `VStep4` for `VSteps4` and `Bad4 q F x` for `ExcusedV4 q F x cv` (every library excuse producer
  is at `VSteps4.refl`: `badFreeV_excused`, `mallocBound_excused4`, `excused_memIntr4`).

The dispatch is `RelF4Lock.walk_step4_gen`'s, on `GlueF4.libIntr? i`. The instruction arm
(`walk1_instr`) is `RelF4Walk.walk_step4_instr_gen` at `fr := false` and `InvX`: its ok outcome is
`WalkOk4X1`, its UB outcome `LUb`, and its excuse is read at the head by `excusedI4_bad4`, the
additive copy of `excusedI4_excusedV4` (with `excused4_global_bad`/`excused4_heap_bad`) ending in
the `Bad4` term instead of `⟨x, .refl x, hS, ·⟩`. No existing statement changes.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockWalk1

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L codeSlots slotOf CodeRel InstRel
  ExpInstRel)
open Equiv.Ops (MemInv PtrFragCanon)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.Scope (vblockOf)
open Equiv.Sim.InstrF3 (CodeSim3 NotArgv)
open Equiv.Sim.InstrF4Mem (CodeSim4A CodeOk4A NoFrag4 GlobalOpd)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RelF4
open Equiv.Whole.RelF3Excused (StackAt)
open Equiv.Whole.RelF3 (LogMatch)

set_option autoImplicit false

/-! ## The excuse at the head, as `Bad4` (copies of `RelF4Walk`'s `excused4_*`) -/

theorem excused4_global_bad {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab}
    {cl : Equiv.Whole.GlueF1.SegL} {x : VPos} {μ : MemMap}
    {genv : rmap dvalue} {m : Module} {s : St} {ρ : Env} {ex : Option local_id}
    {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {post : code dtyp}
    (hc : x.top.code = vi :: post)
    (hF : Equiv.Corr.instrOkD4 false names libs gl ha vi.1 = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ x.st.1 s.mem) (hI : InvF4 μ ex x cl ρ s.mem)
    (_hL : LocalsLive4 μ s.mem ex (locals x.st) ρ)
    (_hG : GlobalsLive4 μ m genv s) (hg : globals x.st = genv)
    (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem) (hLG : LocalsInLogG q x ex)
    (hE : Equiv.Sim.CodeSim4.ExcusedI4 genv μ x.st.1 s.mem (locals x.st) vi)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y vi.1.2 = false)
    (hCG : GlueF4.ConstGlobals μ q genv s.mem)
    (hGg : ∀ g, headAddr4 vi.1.2 = some (EXP_Ident (ID_Global g)) → ∃ g0 ∈ q.m_globals,
      g0.g_ident = g ∧ ∃ pv, Maps.lookup g genv = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
        Equiv.Sim.LocalsLive4.GlobalPtr μ s.mem pv)
    (hKA : ∀ aid b r k, μ.ι.blockOf aid = some (b, r) → s.mem.meta? b = some k →
      (k.kind = .global ∨ k.kind = .const) → 0 < k.align)
    (hA : ∃ e, headAddr4 vi.1.2 = some e ∧ (Equiv.Sim.LocalsLive4.isGlobalD e = true ∨
      ∃ y addr aid, e = EXP_Ident (ID_Local y) ∧
        Maps.lookup y (locals x.st) = some (Equiv.Ops.vptr (addr, some [aid])) ∧
        GlobalConstAid μ s.mem aid)) :
    GlueF4.Bad4 q F x := by
  obtain ⟨e, he, hA⟩ := hA
  obtain ⟨⟨hLF, -, -, hAO, -, -, hlp, hLA⟩, -, hFK, -⟩ := hI
  refine bad4_of_globAddr (F := F) hc hF hM hLF.2.2.2 hlp hLA hGLog hFK hg hCG hE
    (by rw [he]; rfl) fun e' he' => ?_
  rw [he] at he'; cases he'
  rcases hA with hgl | ⟨y, addr, aid, rfl, hly, hGC⟩
  · cases e with
    | EXP_Ident i =>
      cases i with
      | ID_Global g =>
        obtain ⟨g0, hg0, hid, pv, hpv, hGP⟩ := hGg g he
        exact globAddr_global hg0 hid (by rw [hg]; exact hpv) hGP hKA
      | ID_Local _ => simp [Equiv.Sim.LocalsLive4.isGlobalD] at hgl
    | _ => simp [Equiv.Sim.LocalsLive4.isGlobalD] at hgl
  · have hne : ex ≠ some y := by
      intro hex
      have := hxa y hex
      obtain ⟨⟨iid, i⟩, md⟩ := vi
      cases i with
      | INSTR_Load _ pe _ =>
        obtain ⟨_, e⟩ := pe
        simp only [headAddr4, Option.some.injEq] at he; subst he
        simp [Equiv.Corr.instrMentionsD, Equiv.Corr.mentionsD] at this
      | INSTR_Store tv pe _ =>
        obtain ⟨_, e⟩ := pe
        simp only [headAddr4, Option.some.injEq] at he; subst he
        simp [Equiv.Corr.instrMentionsD, Equiv.Corr.mentionsD] at this
      | INSTR_Op op =>
        cases op with
        | OP_GetElementPtr _ _ pe _ =>
          obtain ⟨_, e⟩ := pe
          simp only [headAddr4, Option.some.injEq] at he; subst he
          simp [Equiv.Corr.instrMentionsD, Equiv.Corr.mentionsD] at this
        | _ => simp [headAddr4] at he
      | _ => simp [headAddr4] at he
    exact globAddr_local hly hne hLG hAO hGC hKA

/-- **Named gap**: an
F4 excuse whose address is a local holding a heap pointer is an excused Vellvm segment. With
`HeapAid` carrying `(x.log aid).isSome`, it is `RelF3Excused`'s
argument at the logged `malloc` block. -/
theorem excused4_heap_bad {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab}
    {cl : Equiv.Whole.GlueF1.SegL} {x : VPos} {μ : MemMap}
    {genv : rmap dvalue} {m : Module} {s : St} {ρ : Env} {ex : Option local_id}
    {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {post : code dtyp}
    (hc : x.top.code = vi :: post)
    (hF : Equiv.Corr.instrOkD4 false names libs gl ha vi.1 = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ x.st.1 s.mem) (hI : InvF4 μ ex x cl ρ s.mem)
    (hL : LocalsLive4 μ s.mem ex (locals x.st) ρ)
    (hG : GlobalsLive4 μ m genv s) (hg : globals x.st = genv)
    (hE : Equiv.Sim.CodeSim4.ExcusedI4 genv μ x.st.1 s.mem (locals x.st) vi)
    (hA : ∃ e y addr aid, headAddr4 vi.1.2 = some e ∧ e = EXP_Ident (ID_Local y) ∧
        Maps.lookup y (locals x.st) = some (Equiv.Ops.vptr (addr, some [aid])) ∧
        HeapAid μ x s.mem aid) :
    GlueF4.Bad4 q F x := by
  obtain ⟨e, y, addr, aid, he, rfl, hly, hh⟩ := hA
  obtain ⟨⟨hLF, -, hHL, -, -, -, hlpos, hLA⟩, -, -, -, -, hBS⟩ := hI
  -- the heap block of `y`'s pointer: logged (`HeapAid`), and `HeapLogged`'s block facts
  have hHA : HeapAt μ x s.mem (EXP_Ident (ID_Local y)) := by
    intro y' addr' aid' heq hly'
    cases heq
    rw [hly] at hly'
    simp only [Option.some.injEq, Equiv.Ops.vptr] at hly'
    cases hly'
    obtain ⟨b, r, k, fam, hb, hk, hkind, -, hlog⟩ := hh
    obtain ⟨le, hl⟩ := Option.isSome_iff_exists.mp hlog
    obtain ⟨b2, k2, hb2, hk2, -, -⟩ := hLF.2.2.2 aid le hl
    rw [hb] at hb2; simp only [Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    obtain ⟨-, hhid, hpos, hsz⟩ := hHL aid b le.base k fam hb hk hkind
    exact ⟨le, b, k, fam, hl, hb, hk, hkind, hhid, hpos, hsz, hBS.heap_malloc hb hk hkind⟩
  have hng : Equiv.Sim.LocalsLive4.isGlobalD (EXP_Ident (ID_Local y) : exp dtyp) = false := by
    simp [Equiv.Sim.LocalsLive4.isGlobalD]
  refine .inl (GlueF4.bad_withLogG ?_)
  obtain ⟨⟨iid, i⟩, md⟩ := vi
  cases i with
  | INSTR_Load t pe anns =>
    obtain ⟨pt, e⟩ := pe
    simp only [headAddr4, Option.some.injEq] at he
    subst he
    cases iid with
    | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
    | IId id =>
      simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
      obtain ⟨⟨⟨hmt, hpt⟩, -⟩, hok⟩ := hF
      cases pt with
      | DTYPE_Base b =>
        cases b <;> simp [Equiv.Corr.ptrD] at hpt
        have hhd : Equiv.Whole.RunHypF3.headAccess x =
            some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, EXP_Ident (ID_Local y)) := by
          simp [Equiv.Whole.RunHypF3.headAccess, hc, Equiv.Ops.ptrT]
        refine access_case_of_heap (F := F) (w := false) hhd hmt hok hM hLF.1 hLF.2.2.2 hHA
          hlpos hLA ?_
        rcases hE with h | h | h | h
        · rcases h with h | h
          · simp [Equiv.Sim.InstrF3.MemBoundFails] at h
          · simpa [Equiv.Sim.InstrF3.ExcusedRest] using h
        · simp [Equiv.Sim.CodeSim4.MallocBoundI] at h
        · simp only [Equiv.Sim.LocalsLive4.ExcusedRest4] at h
          obtain ⟨a, ha, hr⟩ := h
          exact ⟨a, by rwa [atomVal4_of_not_global hng] at ha, hr⟩
        · simp [Equiv.Sim.CodeSim4.MemIntrExcusedI] at h
      | _ => simp [Equiv.Corr.ptrD] at hpt
  | INSTR_Store tv pe anns =>
    obtain ⟨t, v⟩ := tv
    obtain ⟨pt, e⟩ := pe
    simp only [headAddr4, Option.some.injEq] at he
    subst he
    cases iid with
    | IId _ => simp [Equiv.Corr.instrOkD4] at hF
    | IVoid id =>
      simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
      obtain ⟨⟨⟨⟨hmt, -⟩, hpt⟩, -⟩, hok⟩ := hF
      cases pt with
      | DTYPE_Base b =>
        cases b <;> simp [Equiv.Corr.ptrD] at hpt
        have hhd : Equiv.Whole.RunHypF3.headAccess x =
            some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, EXP_Ident (ID_Local y)) := by
          simp [Equiv.Whole.RunHypF3.headAccess, hc, Equiv.Ops.ptrT]
        refine access_case_of_heap (F := F) (w := true) hhd hmt hok hM hLF.1 hLF.2.2.2 hHA
          hlpos hLA ?_
        rcases hE with h | h | h | h
        · rcases h with h | h
          · simp [Equiv.Sim.InstrF3.MemBoundFails] at h
          · simpa [Equiv.Sim.InstrF3.ExcusedRest] using h
        · simp [Equiv.Sim.CodeSim4.MallocBoundI] at h
        · simp only [Equiv.Sim.LocalsLive4.ExcusedRest4] at h
          obtain ⟨a, ha, hr⟩ := h
          exact ⟨a, by rwa [atomVal4_of_not_global hng] at ha, hr⟩
        · simp [Equiv.Sim.CodeSim4.MemIntrExcusedI] at h
      | _ => simp [Equiv.Corr.ptrD] at hpt
  | INSTR_Op op =>
    cases op with
    | OP_GetElementPtr fl t pe idxs =>
      obtain ⟨pt, e⟩ := pe
      simp only [headAddr4, Option.some.injEq] at he
      subst he
      cases iid with
      | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
      | IId id =>
        simp only [Equiv.Corr.instrOkD4, Equiv.Corr.opOkD4, Bool.or_eq_true,
          Bool.and_eq_true] at hF
        have hpt : Equiv.Corr.ptrD pt = true := by
          rcases hF with hF | hF
          · simp [Equiv.Corr.opOkD] at hF
          · exact hF.1.1.1.1.2
        cases pt with
        | DTYPE_Base b =>
          cases b <;> simp [Equiv.Corr.ptrD] at hpt
          refine Or.inr (Or.inl (gep_case_of_heap (F := F) hc hM hLF.2.2.2 hHA ?_))
          rcases hE with h | h | h | h
          · rcases h with h | h
            · simp [Equiv.Sim.InstrF3.MemBoundFails] at h
            · simpa [Equiv.Sim.InstrF3.ExcusedRest] using h
          · simp [Equiv.Sim.CodeSim4.MallocBoundI] at h
          · simp only [Equiv.Sim.LocalsLive4.ExcusedRest4] at h
            obtain ⟨a, vs, ha, hvs, hr⟩ := h
            exact ⟨a, vs, by rwa [atomVal4_of_not_global hng] at ha, hvs, hr⟩
          · simp [Equiv.Sim.CodeSim4.MemIntrExcusedI] at h
        | _ => simp [Equiv.Corr.ptrD] at hpt
    | _ => simp [headAddr4] at he
  | _ => simp [headAddr4] at he

/-- **An F4 excuse at the head instruction is an excused Vellvm segment.**
`MallocBoundI`: a `malloc` call, refuted by `hnc` (the head is not a call). An address that is
`@g` or a local holding a global/const or heap pointer: `excused4_global`/`excused4_heap`.
Otherwise every local address holds a stack pointer (`LocalsLiveF4`'s allocation clause), so
`ExcusedRest4` is F3's `ExcusedRest` (`atomVal4_of_not_global`) and `excusedI3_bad4` gives `Bad`
at `x` itself. -/
theorem excusedI4_bad4 {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab}
    {cl : Equiv.Whole.GlueF1.SegL} {x : VPos} {μ : MemMap}
    {genv : rmap dvalue} {m : Module} {s : St} {ρ : Env} {ex : Option local_id}
    {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {post : code dtyp}
    (hc : x.top.code = vi :: post)
    (hF : Equiv.Corr.instrOkD4 false names libs gl ha vi.1 = true)
    (hnc : ∀ dt fv args anns obs, vi.1.2 ≠ INSTR_Call (dt, fv) args anns obs)
    (hM : Equiv.Sim.InstrF3.MemF3 μ x.st.1 s.mem) (hI : InvF4 μ ex x cl ρ s.mem)
    (hL : LocalsLive4 μ s.mem ex (locals x.st) ρ)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y vi.1.2 = false)
    (hG : GlobalsLive4 μ m genv s) (hg : globals x.st = genv)
    (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem) (hLG : LocalsInLogG q x ex)
    (hCG : GlueF4.ConstGlobals μ q genv s.mem)
    (hGg : ∀ g, headAddr4 vi.1.2 = some (EXP_Ident (ID_Global g)) → ∃ g0 ∈ q.m_globals,
      g0.g_ident = g ∧ ∃ pv, Maps.lookup g genv = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
        Equiv.Sim.LocalsLive4.GlobalPtr μ s.mem pv)
    (hKA : ∀ aid b r k, μ.ι.blockOf aid = some (b, r) → s.mem.meta? b = some k →
      (k.kind = .global ∨ k.kind = .const) → 0 < k.align)
    (hE : Equiv.Sim.CodeSim4.ExcusedI4 genv μ x.st.1 s.mem (locals x.st) vi) :
    GlueF4.Bad4 q F x := by
  by_cases hns : ∃ e, headAddr4 vi.1.2 = some e ∧ (Equiv.Sim.LocalsLive4.isGlobalD e = true ∨
      ∃ y addr aid, e = EXP_Ident (ID_Local y) ∧
        Maps.lookup y (locals x.st) = some (Equiv.Ops.vptr (addr, some [aid])) ∧
        (GlobalConstAid μ s.mem aid ∨ HeapAid μ x s.mem aid))
  · obtain ⟨e, he, hk⟩ := hns
    rcases hk with hgl | ⟨y, addr, aid, hy, hly, hgc | hh⟩
    · exact excused4_global_bad hc hF hM hI hL hG hg hGLog hLG hE hxa hCG hGg hKA ⟨e, he, .inl hgl⟩
    · exact excused4_global_bad hc hF hM hI hL hG hg hGLog hLG hE hxa hCG hGg hKA
        ⟨e, he, .inr ⟨y, addr, aid, hy, hly, hgc⟩⟩
    · exact excused4_heap_bad hc hF hM hI hL hG hg hE ⟨e, y, addr, aid, he, hy, hly, hh⟩
  obtain ⟨⟨hLF, -, -, -, -, hkpos, hlpos, hLA⟩, -, -⟩ := hI
  have hng : ∀ e, headAddr4 vi.1.2 = some e → Equiv.Sim.LocalsLive4.isGlobalD e = false := by
    intro e he
    cases h : Equiv.Sim.LocalsLive4.isGlobalD e
    · rfl
    · exact absurd ⟨e, he, .inl h⟩ hns
  have hSt : ∀ e, headAddr4 vi.1.2 = some e → Equiv.Whole.RelF3Excused.StackAt μ x s.mem e := by
    intro e he y addr aid hy hly
    have hmem : aid ∈ RelF3.dvAids (Equiv.Ops.vptr (addr, some [aid])) := by
      simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?]
    rcases hLF.2.2.1 y _ hly aid hmem with hgc | hh | ⟨le, b, k, hl, hb, hk, ha, hh, hr, hs, -⟩
    · exact absurd ⟨e, he, .inr ⟨y, addr, aid, hy, hly, .inl hgc⟩⟩ hns
    · exact absurd ⟨e, he, .inr ⟨y, addr, aid, hy, hly, .inr hh⟩⟩ hns
    · exact ⟨le, b, k, hl, hb, hk, ha, hh, hr, hs⟩
  have hE3 : Equiv.Sim.InstrF3.ExcusedI3 μ x.st.1 s.mem (locals x.st) vi := by
    rcases hE with h | h | h | h
    · exact h
    · exfalso
      obtain ⟨⟨iid, i⟩, md⟩ := vi
      cases i with
      | INSTR_Call fv args anns obs => exact hnc fv.1 fv.2 args anns obs rfl
      | _ => simp [Equiv.Sim.CodeSim4.MallocBoundI] at h
    · right
      obtain ⟨⟨iid, i⟩, md⟩ := vi
      cases i with
      | INSTR_Load dt pe anns =>
        obtain ⟨pt, e⟩ := pe
        simp only [Equiv.Sim.LocalsLive4.ExcusedRest4] at h
        simp only [Equiv.Sim.InstrF3.ExcusedRest]
        obtain ⟨a, ha, hr⟩ := h
        exact ⟨a, by rwa [atomVal4_of_not_global (hng e rfl)] at ha, hr⟩
      | INSTR_Store tv pe anns =>
        obtain ⟨dt, v⟩ := tv
        obtain ⟨pt, e⟩ := pe
        simp only [Equiv.Sim.LocalsLive4.ExcusedRest4] at h
        simp only [Equiv.Sim.InstrF3.ExcusedRest]
        obtain ⟨a, ha, hr⟩ := h
        exact ⟨a, by rwa [atomVal4_of_not_global (hng e rfl)] at ha, hr⟩
      | INSTR_Op op =>
        cases op with
        | OP_GetElementPtr fl dt pe idxs =>
          obtain ⟨pt, e⟩ := pe
          simp only [Equiv.Sim.LocalsLive4.ExcusedRest4] at h
          simp only [Equiv.Sim.InstrF3.ExcusedRest]
          obtain ⟨a, vs, ha, hvs, hr⟩ := h
          exact ⟨a, vs, by rwa [atomVal4_of_not_global (hng e rfl)] at ha, hvs, hr⟩
        | _ => simp [Equiv.Sim.LocalsLive4.ExcusedRest4] at h
      | _ => simp [Equiv.Sim.LocalsLive4.ExcusedRest4] at h
    · exfalso
      obtain ⟨⟨iid, i⟩, md⟩ := vi
      cases i with
      | INSTR_Call fv args anns obs => exact hnc fv.1 fv.2 args anns obs rfl
      | _ => simp [Equiv.Sim.CodeSim4.MemIntrExcusedI] at h
  exact .inl (GlueF4.bad_withLogG (excusedI3_bad4 hc hF hM hLF.1 hLF.2.2.2 hSt hkpos hlpos hLA hE3))

/-! ## The two premises -/

section
open Equiv.Whole.UBFreeF4Converse4 (Exact3 IntrUnbound AllocSzOk InvX)
open Equiv.Whole.GlueF1 (SegV SegL)

set_option linter.unusedVariables false in
/-- **The ok step at `InvX`, one `VStep4`** (premise): `walk_ok4_exact` with `VStep4` for
`VSteps4`. -/
def WalkOk4X1 : Prop := ∀ (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    {lb : Label} {b : Block} {vb : Equiv.Corr.VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : Equiv.Whole.Scope.vblockOf w d lb = some vb)
    (hcur : vb.blk_id = cv.cur)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : Equiv.Corr.InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL)
    (hCR' : Equiv.Corr.CodeRel m (sc0 ++ Equiv.Corr.codeSlots pre ++ [Equiv.Corr.slotOf id]) c isr)
    (hrunV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code (((id, ins), md) :: c) cv.va)
          (fun _ => denote_terminator vb.blk_term)) k) st))
    (hFV : Equiv.Whole.RelF1.FramesV genv cv.s0 st) (hFL : RelF3.FramesF3 m cl.f cl.s0 s)
    (hMF : Equiv.Ops.MemF3 μ st.1 s.mem) (hGL : GlobalsLive4 μ m genv s)
    (hAd : s.addrs.globals = cl.s0.addrs.globals) (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hinv : InvF4 μ (Equiv.Corr.argvOf d) x cl ρ s.mem)
    (hrunL : ∀ X, cl.run X = (haveI : Who := Who.main;
      FVM.blockStep (LLVM2Lean.IR.instsB {} m (Equiv.Whole.GlueF4.declFix m X) cl.f cl.fn lb b.term ρ
        (iL :: isr))).run o s)
    (hfuel : Equiv.Whole.RelF1.nCalls (((id, ins), md) :: c) ≤ cl.fuel)
    (hpos : RelF3.PosAt (some x) vb.blk_id (((id, ins), md) :: c) vb.blk_term st)
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s) (hAc : ActsF4 s)
    (hcode : x.top.code = ((id, ins), md) :: c)
    (hnc : isUCall ((id, ins), md) = false)
    (hli : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = none)
    (hF : Equiv.Corr.instrOkD4 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) (Equiv.Corr.hasAllocaD d) (id, ins) = true)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ Equiv.Whole.GlueF4.MemInLogG q x)
    (hCG : Equiv.Whole.GlueF4.ConstGlobals μ q genv s.mem)
    (hld : ∀ id' t pt p anns, (id, ins) = (IId id', INSTR_Load t (pt, p) anns) →
      Equiv.Corr.loadMdNone md = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a)
    (hsv : ∀ n t v pt p anns, (id, ins) = (IVoid n, INSTR_Store (t, v) (pt, p) anns) →
      ∃ w a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some t) v = some w ∧
        Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
        ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
          ∀ mb ∈ bs, Equiv.Whole.GlueF4.mbAids mb = [])
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk4A {} m cl.f cl.fn lb o genv μ
        (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s')
    -- `InvX`'s other conjuncts at the start, and the program's alloca sizes
    (hX : Exact3 q μ x s.mem) (hIU : IntrUnbound q genv) (hAS : AllocSzOk q),
    ∃ μ' x', μ.Le μ' ∧ Equiv.Whole.GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvX q genv μ' d x' cl) (some x')

set_option linter.unusedVariables false in
/-- **`WalkOk4X1` at the pinned post-state** (premise):
`UBFreeF4Converse4.walk_ok4_exact1_at`'s statement, i.e. `WalkOk4X1` with the successor `MidBlockF4At`
at `lb b (isp ++ [iL]) isr ρ' s'` (the `ρ' s'` of `hok`), where `walk1_instr_os` reads the OS fact. -/
def WalkOk4X1At : Prop := ∀ (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    {lb : Label} {b : Block} {vb : Equiv.Corr.VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : Equiv.Whole.Scope.vblockOf w d lb = some vb)
    (hcur : vb.blk_id = cv.cur)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : Equiv.Corr.InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL)
    (hCR' : Equiv.Corr.CodeRel m (sc0 ++ Equiv.Corr.codeSlots pre ++ [Equiv.Corr.slotOf id]) c isr)
    (hrunV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code (((id, ins), md) :: c) cv.va)
          (fun _ => denote_terminator vb.blk_term)) k) st))
    (hFV : Equiv.Whole.RelF1.FramesV genv cv.s0 st) (hFL : RelF3.FramesF3 m cl.f cl.s0 s)
    (hMF : Equiv.Ops.MemF3 μ st.1 s.mem) (hGL : GlobalsLive4 μ m genv s)
    (hAd : s.addrs.globals = cl.s0.addrs.globals) (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hinv : InvF4 μ (Equiv.Corr.argvOf d) x cl ρ s.mem)
    (hrunL : ∀ X, cl.run X = (haveI : Who := Who.main;
      FVM.blockStep (LLVM2Lean.IR.instsB {} m (Equiv.Whole.GlueF4.declFix m X) cl.f cl.fn lb b.term ρ
        (iL :: isr))).run o s)
    (hfuel : Equiv.Whole.RelF1.nCalls (((id, ins), md) :: c) ≤ cl.fuel)
    (hpos : RelF3.PosAt (some x) vb.blk_id (((id, ins), md) :: c) vb.blk_term st)
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s) (hAc : ActsF4 s)
    (hcode : x.top.code = ((id, ins), md) :: c)
    (hnc : isUCall ((id, ins), md) = false)
    (hli : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = none)
    (hF : Equiv.Corr.instrOkD4 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) (Equiv.Corr.hasAllocaD d) (id, ins) = true)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ Equiv.Whole.GlueF4.MemInLogG q x)
    (hCG : Equiv.Whole.GlueF4.ConstGlobals μ q genv s.mem)
    (hld : ∀ id' t pt p anns, (id, ins) = (IId id', INSTR_Load t (pt, p) anns) →
      Equiv.Corr.loadMdNone md = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a)
    (hsv : ∀ n t v pt p anns, (id, ins) = (IVoid n, INSTR_Store (t, v) (pt, p) anns) →
      ∃ w a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some t) v = some w ∧
        Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
        ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
          ∀ mb ∈ bs, Equiv.Whole.GlueF4.mbAids mb = [])
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : Equiv.Bridge.VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk4A {} m cl.f cl.fn lb o genv μ
        (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s')
    -- `InvX`'s other conjuncts at the start, and the program's alloca sizes
    (hX : Exact3 q μ x s.mem) (hIU : IntrUnbound q genv) (hAS : AllocSzOk q),
    ∃ x', μ.Le μ' ∧ Equiv.Whole.GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4At q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvX q genv μ' d x' cl) (some x') lb b (isp ++ [iL]) isr ρ' s'

end

open Equiv.Whole.UBFreeF4Converse4 (Exact3 IntrUnbound AllocSzOk)
open Equiv.Whole.UBFreePrefixLockProofF4 (InvX LUb)
open Equiv.Whole.GlueF1 (SegV SegL)

/-! ## The instruction arm -/

/-- **The instruction arm of `walkStep4X1_stmt`** (`libIntr? i = none`): `walk_step4_instr_gen` at
`fr := false` and `InvX`, its ok outcome by `WalkOk4X1`, its UB outcome as `LUb`, its excuse at the
head (`excusedI4_bad4`). -/
theorem walk1_instr (hOk : WalkOk4X1) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv) (hAS : AllocSzOk q)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (hli : GlueF4.libIntr? i = none) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ' d x' cl) (some x')) ∨
    LUb cl ∨ GlueF4.Bad4 q F x := by
  letI : Who := Who.main
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinvX, hrunL, hfuel, hpos, hRt, hAc, hLG⟩ := hM
  obtain ⟨hinv, hLE, hCE, hHP, hIU⟩ := hinvX
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  have hpos' := hpos
  obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  have hL4 : LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := WalkSideF4.instrLive4_of_liveF4 hinv.1; rwa [hst] at this
  have hF := WalkSideF4.instrOk_walk4 (fr := false) hD hH hvb hcodeV
  have hN0 : (((sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup :=
    WalkSideF3.nodup_walk3 hC hH hsc hcodeV
  have hN : ((maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre) ++
      [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup := by
    refine hN0.sublist ?_
    rw [List.filterMap_append, List.filterMap_append]
    exact (filterMap_mask_sublist _ _).append (List.Sublist.refl _)
  have hw : LLVM2Lean.IR.Inst.wf m (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      iL = .ok () := WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hxa := WalkSideF4.argvFree_walk4 hD hH hvb hcodeV
  have hA : s.accessFree = true := hFL.2.2.2.2.2.1
  have hVf : ∃ fs fr, st.1.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr :=
    ⟨_, hFV.1.1⟩
  have hfr : s.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  have hMF3 : Equiv.Sim.InstrF3.MemF3 μ st.1 s.mem :=
    ⟨hMF.inv, hMF.sb, hMF.nc, hMF.canon, ⟨hMF.vab.base, hMF.vab.zero⟩, hMF.nofrag, hMF.padG⟩
  have hgo := globalOpd_walk4 hC hD hH hvb hcodeV
  have hNF : NoFrag4 μ s (Equiv.Corr.argvOf d) (locals st) := by
    have := noFrag4_walk4 hinv hAd; rwa [hst] at this
  -- the head instruction mentions no dead local (D-0019), and an `alloca` has no count
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 q d, Equiv.Corr.instrMentionsD y ins = false := by
    intro y hy
    have h0 := Equiv.Corr.noDead_of_f4frD hD hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hcnt : ∀ dt anns, ins = INSTR_Alloca dt anns →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none := by
    intro dt anns h; subst h
    cases id with
    | IId _ =>
      simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
      exact Equiv.Corr.count_none_of_allocaAnnD hF.2
    | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
  have hIm := instRel_mask hnm hcnt hI
  have hnc' : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs := by
    intro dt fv args anns obs h; subst h
    simp only [isUCall] at hnc
    simp only [GlueF4.libIntr?] at hli
    rw [hli] at hnc; cases hnc
  have hsim := instr_sim4A (cfg := {}) cl.f cl.fn lb o genv rfl hE hIm hnc' hF hN hw hL4
    hxa hGL hgo (WalkSideF4.opdPtrOk_walk4 hD hH hvb hcodeV) hMF3 hNF hA hVf hfr
  have hld : ∀ id' t pt p anns, (id, ins) = (IId id', INSTR_Load t (pt, p) anns) →
      Equiv.Corr.loadMdNone md = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a := by
    intro id' t pt p anns he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hF' := hF
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF'
    cases hIm with
    | load ht hann hO hal hmd =>
      obtain ⟨hwo, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
      have hc : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
          (isp.map Inst.resultTy).toArray) _ (.ptr 0) = .ok () :=
        hwo _ (by simp [LLVM2Lean.IR.Inst.opdTys]; rfl)
      obtain ⟨a, -, hav, -⟩ := Equiv.Sim.InstrF4Mem.addr_opd4 o hE hO
        (atomD4_of_opdRel_ptr hO hF'.1.2) hL4
        (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => by
          simpa [Equiv.Corr.instrMentionsD] using hxa y hy))
        hGL (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD])) hc
      refine ⟨hmd, a, ?_⟩
      rw [hst, hFV.2.1]; exact hav
  have hsv : ∀ n t v pt p anns, (id, ins) = (IVoid n, INSTR_Store (t, v) (pt, p) anns) →
      ∃ w a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some t) v = some w ∧
        Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
        ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
          ∀ mb ∈ bs, GlueF4.mbAids mb = [] := by
    intro n t v pt p anns he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hF' := hF
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF'
    obtain ⟨⟨⟨⟨hd, hav4⟩, -⟩, hat⟩, -⟩ := hF'
    cases hIm with
    | store ht hann hvo hO hal =>
      rename_i tL vo pL aL
      have hwf := Equiv.Sim.Instr.Inst.wf_ok hw
      have hsh := hwf.2
      simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
      have hcv : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
          (isp.map Inst.resultTy).toArray) vo tL = .ok () :=
        hwf.1 (vo, tL) (by simp [LLVM2Lean.IR.Inst.opdTys])
      have hc : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
          (isp.map Inst.resultTy).toArray) pL (.ptr 0) = .ok () :=
        hwf.1 (pL, .ptr 0) (by simp [LLVM2Lean.IR.Inst.opdTys])
      have hav3 := atomD3_of_atomD4_memTy hvo hd hav4
      have hav2 := Equiv.Sim.InstrF3.atomD2_of_opdRel3 hvo hd hav3
      obtain ⟨dv, wL, hdv, -, hvr⟩ := Equiv.Sim.InstrF2.opd_sim2 (H := LLVM2Lean.IR.Mem) hE hvo hav2
        (Equiv.Sim.InstrF3.memTyD_tyD2 _ hd) ht hcv
      have hdv3 : Equiv.Sim.InstrF3.atomVal3 (locals st) (some t) v = some dv := by
        cases v with
        | EXP_Null =>
          exfalso; cases hvo with
          | const hK => cases hK; simp [Equiv.Corr.memTyD] at hd
        | _ => rw [Equiv.Sim.InstrF3.atomVal3]; exact hdv; intro h; cases h
      have hng : Equiv.Sim.LocalsLive4.isGlobalD v = false := by
        cases v <;> try rfl
        rename_i i; cases i
        · simp [Equiv.Corr.atomD3, Equiv.Corr.atomD] at hav3
        · rfl
      obtain ⟨a, -, hav, -⟩ := Equiv.Sim.InstrF4Mem.addr_opd4 o hE hO
        (atomD4_of_opdRel_ptr hO hat) hL4
        (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => by
          have := hxa y hy
          simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
          exact this.2))
        hGL (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD])) hc
      have hsz : tL.sized = true := hsh.1
      obtain ⟨-, hstor⟩ := Equiv.Sim.InstrF3.layEq_of ht hd hsz
      obtain ⟨hla, hbv⟩ := Equiv.Sim.InstrF3.layAgree_ofS ht hd hsz
      obtain ⟨vbs, c', hser, -, hbr⟩ := Equiv.Ops.ser_ok μ.ι hvr tL hla.1 hla.2 hbv hstor []
      have hdvb : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t dv none = .raise_ret vbs := by
        simp only [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes]
        rw [hser]
        show Vellvm.Semantics.EOU.EOU.raise_ret _ = _
        simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
      refine ⟨dv, a, ?_, ?_, ?_⟩
      · rw [atomVal4_of_not_global hng, hst]; exact hdv3
      · rw [hst, hFV.2.1]; exact hav
      · intro bs hbs
        rw [hdvb] at hbs; cases hbs
        exact mbAids_of_bytesRel hbr
          (Equiv.Sim.InstrF3.encode_bits tL (Equiv.Sim.InstrF3.bitsTy_of_memTyD ht hd) wL)
  rcases hsim with ⟨μ', l', ρ', σ', s', hok⟩ | ⟨msg, why, s', hV, hLub⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, hpre, hisp, hlen, hok1, hex⟩
  · exact .inl (hOk q ws m F genv o hC hD hL hH hS hG hGLog hLib hb hvb hcur hsc hcodeV hins hI
      hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos' hRt hAc hcode hnc hli hF (hLG.1 x rfl)
      hLG.2 hld hsv hok ⟨hLE, hCE, hHP⟩ hIU hAS)
  · exact Or.inr (Or.inl ⟨why, s', fun X => by rw [hrunL X]; exact hLub (GlueF4.declFix m X) b.term isr'⟩)
  · have hpre1 : pre1 = [] := by
      cases pre1 with
      | nil => rfl
      | cons a t => simp at hpre
    subst hpre1
    simp only [List.nil_append, List.cons.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := hex.1 rfl
    refine Or.inr (Or.inr ?_)
    have hcx : x.top.code = ((id, ins), md) :: c := hcode
    rw [← hst] at hMF3 hL4 hex
    exact excusedI4_bad4 hcx hF hnc' hMF3 hinv hL4 hxa hGL (by rw [hst]; exact hFV.2.1) hGLog
      (hLG.1 x rfl).1 hLG.2 (globPtr_walk4 hC hGL hF) (globalAlign_walk4 (fr := false) hD hinv) hex.2

/-- **`walk1_instr` on `MidBlockF4Os`**: the same arm, with
the OS state unstarted at the block state in and out. The ok outcome is `WalkOk4X1At`'s pinned post-state,
and the OS fact carries across the instruction by `CodeOk4A`'s run equation (condition C2). -/
theorem walk1_instr_os (hOk : WalkOk4X1At) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv) (hAS : AllocSzOk q)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (hli : GlueF4.libIntr? i = none) :
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ' d x' cl) (some x')) ∨
    LUb cl ∨ GlueF4.Bad4 q F x := by
  letI : Who := Who.main
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinvX, hrunL, hfuel, hpos, hRt, hAc, hLG⟩, hos⟩ := hM
  obtain ⟨hinv, hLE, hCE, hHP, hIU⟩ := hinvX
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  have hpos' := hpos
  obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  have hL4 : LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := WalkSideF4.instrLive4_of_liveF4 hinv.1; rwa [hst] at this
  have hF := WalkSideF4.instrOk_walk4 (fr := false) hD hH hvb hcodeV
  have hN0 : (((sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup :=
    WalkSideF3.nodup_walk3 hC hH hsc hcodeV
  have hN : ((maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre) ++
      [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup := by
    refine hN0.sublist ?_
    rw [List.filterMap_append, List.filterMap_append]
    exact (filterMap_mask_sublist _ _).append (List.Sublist.refl _)
  have hw : LLVM2Lean.IR.Inst.wf m (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      iL = .ok () := WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hxa := WalkSideF4.argvFree_walk4 hD hH hvb hcodeV
  have hA : s.accessFree = true := hFL.2.2.2.2.2.1
  have hVf : ∃ fs fr, st.1.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr :=
    ⟨_, hFV.1.1⟩
  have hfr : s.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  have hMF3 : Equiv.Sim.InstrF3.MemF3 μ st.1 s.mem :=
    ⟨hMF.inv, hMF.sb, hMF.nc, hMF.canon, ⟨hMF.vab.base, hMF.vab.zero⟩, hMF.nofrag, hMF.padG⟩
  have hgo := globalOpd_walk4 hC hD hH hvb hcodeV
  have hNF : NoFrag4 μ s (Equiv.Corr.argvOf d) (locals st) := by
    have := noFrag4_walk4 hinv hAd; rwa [hst] at this
  -- the head instruction mentions no dead local (D-0019), and an `alloca` has no count
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 q d, Equiv.Corr.instrMentionsD y ins = false := by
    intro y hy
    have h0 := Equiv.Corr.noDead_of_f4frD hD hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hcnt : ∀ dt anns, ins = INSTR_Alloca dt anns →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none := by
    intro dt anns h; subst h
    cases id with
    | IId _ =>
      simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
      exact Equiv.Corr.count_none_of_allocaAnnD hF.2
    | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
  have hIm := instRel_mask hnm hcnt hI
  have hnc' : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs := by
    intro dt fv args anns obs h; subst h
    simp only [isUCall] at hnc
    simp only [GlueF4.libIntr?] at hli
    rw [hli] at hnc; cases hnc
  have hsim := instr_sim4A (cfg := {}) cl.f cl.fn lb o genv rfl hE hIm hnc' hF hN hw hL4
    hxa hGL hgo (WalkSideF4.opdPtrOk_walk4 hD hH hvb hcodeV) hMF3 hNF hA hVf hfr
  have hld : ∀ id' t pt p anns, (id, ins) = (IId id', INSTR_Load t (pt, p) anns) →
      Equiv.Corr.loadMdNone md = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a := by
    intro id' t pt p anns he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hF' := hF
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF'
    cases hIm with
    | load ht hann hO hal hmd =>
      obtain ⟨hwo, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
      have hc : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
          (isp.map Inst.resultTy).toArray) _ (.ptr 0) = .ok () :=
        hwo _ (by simp [LLVM2Lean.IR.Inst.opdTys]; rfl)
      obtain ⟨a, -, hav, -⟩ := Equiv.Sim.InstrF4Mem.addr_opd4 o hE hO
        (atomD4_of_opdRel_ptr hO hF'.1.2) hL4
        (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => by
          simpa [Equiv.Corr.instrMentionsD] using hxa y hy))
        hGL (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD])) hc
      refine ⟨hmd, a, ?_⟩
      rw [hst, hFV.2.1]; exact hav
  have hsv : ∀ n t v pt p anns, (id, ins) = (IVoid n, INSTR_Store (t, v) (pt, p) anns) →
      ∃ w a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some t) v = some w ∧
        Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
        ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
          ∀ mb ∈ bs, GlueF4.mbAids mb = [] := by
    intro n t v pt p anns he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hF' := hF
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF'
    obtain ⟨⟨⟨⟨hd, hav4⟩, -⟩, hat⟩, -⟩ := hF'
    cases hIm with
    | store ht hann hvo hO hal =>
      rename_i tL vo pL aL
      have hwf := Equiv.Sim.Instr.Inst.wf_ok hw
      have hsh := hwf.2
      simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
      have hcv : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
          (isp.map Inst.resultTy).toArray) vo tL = .ok () :=
        hwf.1 (vo, tL) (by simp [LLVM2Lean.IR.Inst.opdTys])
      have hc : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
          (isp.map Inst.resultTy).toArray) pL (.ptr 0) = .ok () :=
        hwf.1 (pL, .ptr 0) (by simp [LLVM2Lean.IR.Inst.opdTys])
      have hav3 := atomD3_of_atomD4_memTy hvo hd hav4
      have hav2 := Equiv.Sim.InstrF3.atomD2_of_opdRel3 hvo hd hav3
      obtain ⟨dv, wL, hdv, -, hvr⟩ := Equiv.Sim.InstrF2.opd_sim2 (H := LLVM2Lean.IR.Mem) hE hvo hav2
        (Equiv.Sim.InstrF3.memTyD_tyD2 _ hd) ht hcv
      have hdv3 : Equiv.Sim.InstrF3.atomVal3 (locals st) (some t) v = some dv := by
        cases v with
        | EXP_Null =>
          exfalso; cases hvo with
          | const hK => cases hK; simp [Equiv.Corr.memTyD] at hd
        | _ => rw [Equiv.Sim.InstrF3.atomVal3]; exact hdv; intro h; cases h
      have hng : Equiv.Sim.LocalsLive4.isGlobalD v = false := by
        cases v <;> try rfl
        rename_i i; cases i
        · simp [Equiv.Corr.atomD3, Equiv.Corr.atomD] at hav3
        · rfl
      obtain ⟨a, -, hav, -⟩ := Equiv.Sim.InstrF4Mem.addr_opd4 o hE hO
        (atomD4_of_opdRel_ptr hO hat) hL4
        (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => by
          have := hxa y hy
          simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
          exact this.2))
        hGL (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD])) hc
      have hsz : tL.sized = true := hsh.1
      obtain ⟨-, hstor⟩ := Equiv.Sim.InstrF3.layEq_of ht hd hsz
      obtain ⟨hla, hbv⟩ := Equiv.Sim.InstrF3.layAgree_ofS ht hd hsz
      obtain ⟨vbs, c', hser, -, hbr⟩ := Equiv.Ops.ser_ok μ.ι hvr tL hla.1 hla.2 hbv hstor []
      have hdvb : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t dv none = .raise_ret vbs := by
        simp only [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes]
        rw [hser]
        show Vellvm.Semantics.EOU.EOU.raise_ret _ = _
        simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
      refine ⟨dv, a, ?_, ?_, ?_⟩
      · rw [atomVal4_of_not_global hng, hst]; exact hdv3
      · rw [hst, hFV.2.1]; exact hav
      · intro bs hbs
        rw [hdvb] at hbs; cases hbs
        exact mbAids_of_bytesRel hbr
          (Equiv.Sim.InstrF3.encode_bits tL (Equiv.Sim.InstrF3.bitsTy_of_memTyD ht hd) wL)
  rcases hsim with ⟨μ', l', ρ', σ', s', hok⟩ | ⟨msg, why, s', hV, hLub⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, hpre, hisp, hlen, hok1, hex⟩
  · obtain ⟨x', h1, h2, h3, h4, h5, h6, h7⟩ := hOk q ws m F genv o hC hD hL hH hS hG hGLog hLib hb hvb
      hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos' hRt hAc hcode hnc
      hli hF (hLG.1 x rfl) hLG.2 hld hsv hok ⟨hLE, hCE, hHP⟩ hIU hAS
    -- the OS state stays unstarted across the instruction (condition C2), as in
    -- `RelF4Walk.walk_step4_instr_gen_a`: `CodeOk4A`'s run equation at the callee `ub ""`, the
    -- terminator `unreachable` and `rest = []`, whose left side keeps `StG.os`
    have hos' : s'.os.started = false := by
      have hm := noOsCalls_of_setting hC hD hL.1
      have h := hok.2.2.2.2.2.2.2.2.2.2.1 (fun _ => ub "") .unreachable []
      obtain ⟨l0, r0, hr0⟩ := OsKeep4.unreachable_run {} m cl.f cl.fn lb ρ' o s'
      rw [hr0] at h
      have hx := OsKeep4.keepsOs_blockStep (OsKeep4.FixB.instsB {} m (fun _ => ub "")
        (fun _ => keepsOs_ub _) cl.f cl.fn lb .unreachable (fun _ _ _ h => by cases h) ([iL] ++ []) ρ
        (fun c hc => OsKeep4.Module.noOsCalls_mem hm hH.1 hb (by
          rw [hins]; simp at hc ⊢; exact .inr (.inl hc))))
      rw [hx.run h]; exact hos
    exact .inl ⟨μ', x', h1, h2, h3, h4, h5, h6, lb, b, isp ++ [iL], isr', ρ', s', h7, hos'⟩
  · exact Or.inr (Or.inl ⟨why, s', fun X => by rw [hrunL X]; exact hLub (GlueF4.declFix m X) b.term isr'⟩)
  · have hpre1 : pre1 = [] := by
      cases pre1 with
      | nil => rfl
      | cons a t => simp at hpre
    subst hpre1
    simp only [List.nil_append, List.cons.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := hex.1 rfl
    refine Or.inr (Or.inr ?_)
    have hcx : x.top.code = ((id, ins), md) :: c := hcode
    rw [← hst] at hMF3 hL4 hex
    exact excusedI4_bad4 hcx hF hnc' hMF3 hinv hL4 hxa hGL (by rw [hst]; exact hFV.2.1) hGLog
      (hLG.1 x rfl).1 hLG.2 (globPtr_walk4 hC hGL hF) (globalAlign_walk4 (fr := false) hD hinv) hex.2

/-! ## The library arm (premise) and the dispatch -/

/-- **One library call at `InvX`, one `VStep4`, the excuse at the head** (premise):
`RelF4.walk_step4_lib_exact`'s statement (no `hX`) with `VStep4` for `VSteps4` and
`Bad4 q F x` for `ExcusedV4 q F x cv`. -/
def WalkLib4X1 : Prop :=
  ∀ (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc),
    CorrWith ws q m → InF4D q → InF4L m →
    ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 q ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ q genv cl.s0 → GlueF4.GlobalsLogInv μ q genv cl.s0.mem → LibTable q F genv →
    MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x) →
    ∀ (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp), x.top.code = i :: c →
    isUCall i = false → ∀ (n : string), GlueF4.libIntr? i = some n → (∀ n, o.int n ≠ 1) →
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ' d x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    GlueF4.Bad4 q F x

/-- **`WalkLib4X1` on `MidBlockF4Os`** (premise):
`RelF4.walk_step4_lib_exact1_os`'s statement, i.e. `WalkLib4X1` with the OS state unstarted at the block
state in and out. -/
def WalkLib4X1Os : Prop :=
  ∀ (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc),
    CorrWith ws q m → InF4D q → InF4L m →
    ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 q ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ q genv cl.s0 → GlueF4.GlobalsLogInv μ q genv cl.s0.mem → LibTable q F genv →
    MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x) →
    ∀ (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp), x.top.code = i :: c →
    isUCall i = false → ∀ (n : string), GlueF4.libIntr? i = some n → (∀ n, o.int n ≠ 1) →
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VStep4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ' d x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    GlueF4.Bad4 q F x

/-- **`walkStep4X1_stmt`** from the two single-step wrappers: the dispatch of
`RelF4Lock.walk_step4_gen` on `libIntr? i`. -/
theorem walkStep4X1 (hOk : WalkOk4X1) (hLibW : WalkLib4X1) :
    Equiv.Whole.PrefixLockInstrLeg.walkStep4X1_stmt := by
  intro q ws m F genv o hC hD hL μ x w d cv cl hH hS hG hGLog hLib hAS hM i c hcode hnc hLO
  cases hli : GlueF4.libIntr? i with
  | none => exact walk1_instr hOk q ws m F genv o hC hD hL hH hS hG hGLog hLib hAS hM i c hcode hnc hli
  | some n =>
    rcases hLibW q ws m F genv o hC hD hL hH hS hG hGLog hLib hM i c hcode hnc n hli hLO with
      h | ⟨-, msg', s', -, hub⟩ | hb
    · exact .inl h
    · exact .inr (.inl ⟨msg', s', hub⟩)
    · exact .inr (.inr hb)

/-- **`walkStep4X1Os_stmt`** from the two pinned/Os single-step wrappers: `walkStep4X1`'s dispatch. -/
theorem walkStep4X1Os (hOk : WalkOk4X1At) (hLibW : WalkLib4X1Os) :
    Equiv.Whole.PrefixLockInstrLeg.walkStep4X1Os_stmt := by
  intro q ws m F genv o hC hD hL μ x w d cv cl hH hS hG hGLog hLib hAS hM i c hcode hnc hLO
  cases hli : GlueF4.libIntr? i with
  | none => exact walk1_instr_os hOk q ws m F genv o hC hD hL hH hS hG hGLog hLib hAS hM i c hcode hnc hli
  | some n =>
    rcases hLibW q ws m F genv o hC hD hL hH hS hG hGLog hLib hM i c hcode hnc n hli hLO with
      h | ⟨-, msg', s', -, hub⟩ | hb
    · exact .inl h
    · exact .inr (.inl ⟨msg', s', hub⟩)
    · exact .inr (.inr hb)

end Equiv.Whole.PrefixLockWalk1
