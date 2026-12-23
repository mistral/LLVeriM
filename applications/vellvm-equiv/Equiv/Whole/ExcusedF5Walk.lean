import Equiv.Whole.RelF4Walk
import Equiv.Whole.GlueF5Step
import Equiv.Sim.MemF5Helpers

/-!
# the excuse at the head of an F5 walk step

The F5 twins of `RelF4Walk`'s three excuse helpers, for `WalkInstrF5.walk_step5_instr_gen`'s
excused outcome. Each statement is the F4 one with two changes and no other:

* the head's fragment premise `hF` is `Corr.instrOkD5 false …` (F5's instructions: `memTyD5`
  memory types, `atomD5` operands, F5's operations) in place of `Corr.instrOkD4 false …`;
* the conclusion is `GlueF5Step.ExcusedV5 q F x cv` (an `S5s` run to a `Bad4` position) in place of
  `GlueF4.ExcusedV4 q F x cv` (a `VSteps4` run). The F4 proofs find `Bad4` at `x` itself
  (`VSteps4.refl`), so the F5 witness is `x` with `S5s.refl`.

| F5 twin | F4 original (`RelF4Walk`) |
|---|---|
| `excused5_global` | `excused4_global` (`@g` or a local holding a global/const pointer) |
| `excused5_heap` | `excused4_heap` (a local holding a heap pointer) |
| `excusedI5_excusedV5` | `excusedI4_excusedV4` (the dispatch; the stack part by `excusedI3_bad4`) |

The remaining premises (`InvF4`, `LocalsLive4`, `GlobalsLive4`, `LocalsInLogG`, `ConstGlobals`,
`hGg`, `hKA`, `ExcusedI4`) are F4's: `MidBlockF5` carries F4's invariant `InvF4` and
`InstrF5.instr_sim5A`'s excuse is `CodeSim4.ExcusedI4` (`InstrF5.lean:163`).

The proofs go through F5 copies of the leaves that read the fragment premise: `access_case_of5`,
`access_case_of_heap5`, `access_case_glob5` (at `memTyD5`, by `MemF5Helpers.memTyD5_storeSize_pos`),
`memBoundFails_bad5`, `excusedI3_bad5` and `bad4_of_globAddr5` (at `instrOkD5`). The other leaves
read no fragment and are reused.

**Status:** proved, no `sorry`; the proofs are F4's, through the F5 leaves.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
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
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF4 (InvF4 LocalsInLogG GlobalConstAid HeapAid headAddr4)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
open Equiv.Whole.GlueF5Step (S5s ExcusedV5)
open Equiv.Whole.RelF4 (HeapAt GlobAddr access_bad_heap gep_case_of_heap access_bad_glob gep_case_glob
  evalTo_atom4 atomVal4_of_atomVal3 atomVal4_of_not_global globAddr_global globAddr_local size_le_block_nf
  gEntry_logG GEntry)
open Equiv.Sim.VInstr

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.ExcusedF5Walk

/-! ## The `memTyD`-reading leaves at F5

Copies of the F3/F4 leaves that read the head's fragment premise, at `memTyD5`/`instrOkD5`. Each
is the original proof with `memTyD5_storeSize_pos` for `memTyD_storeSize_pos`. -/

open Equiv.Whole.RelF3Excused in
open Equiv.Whole.RunHypF3 (Bad BadAccess BadRange BadAllocEnd BadAlign BadBound BadInbounds
  headAccess EvalTo ptrOf LogE) in
/-- `RelF3Excused.access_case_of` at `memTyD5` (the type is used only for its positive store size). -/
theorem access_case_of5 {F : Equiv.Whole.RunHypF3.FTab} {y : VPos} {μ : MemMap}
    {m : LLVM2Lean.IR.Mem}
    {t : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)} {w : Bool}
    (hh : headAccess y = some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e))
    (hmt : Equiv.Corr.memTyD5 t = true) (hok : Equiv.Corr.accessAnnOkD anns = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ y.st.1 m)
    (hP0 : ∀ i v, Maps.lookup i (Equiv.Sim.VInstr.locals y.st) = some v →
      ∀ p ∈ Equiv.Whole.RelF3.dvPtrs v, (∃ aid, p.2 = some [aid]) ∨ p.2 = some [])
    (hLM : Equiv.Whole.RelF3.LogMatch μ y m) (hS : StackAt μ y m e)
    (hkpos : StackAlignPos μ m) (hlpos : LogAlignPos y.log)
    (hLA : Equiv.Whole.RunHypF3.LogAligned y.log)
    (hE : ∃ a, Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals y.st) (some Equiv.Ops.ptrT) e = some a ∧
        ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat = 0 ∨
          Equiv.Sim.InstrF3.AccessExcused μ m a
            (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat
            (Equiv.Sim.InstrF3.accAlign t anns) w ∨
          Equiv.Sim.InstrF3.VAlignFails a anns)) :
    Bad F y := by
  have hn := Equiv.Sim.MemF5Helpers.memTyD5_storeSize_pos hmt
  obtain ⟨a, ha, hE⟩ := hE
  -- the logged live stack block of a one-allocation pointer
  have hblk : ∀ addr aid, a = Equiv.Ops.vptr (addr, some [aid]) →
      ∃ le b k, y.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ m.meta? b = some k ∧
        k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack := by
    intro addr aid hav
    subst hav
    obtain ⟨x, hx, hlx⟩ := atom_ptr_local ha rfl
    exact hS x addr aid hx hlx
  rcases hE with h0 | ⟨addr, aid, b, base, k, rfl, hb, hk, hBE⟩ | ⟨al, p, hal, hap, hfail, hpe⟩
  · omega
  · obtain ⟨le, b', k', hl, hb', hk', hal', hhid, hro, hst⟩ := hblk addr aid rfl
    rw [hb] at hb'; simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hk] at hk'; cases hk'
    obtain ⟨b2, k2, hb2, hk2, hsz, hla⟩ := hLM aid le hl
    rw [hb] at hb2; simp only [Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, -⟩ := hb2
    rw [hk] at hk2; cases hk2
    exact access_bad hh (evalTo_atom3 ha) hl hb hk hal' hhid hro hst hsz hla
      (hM.vab.base aid b le.base k hb hk).1 (accAlign_mem hok) hn (hkpos aid b le.base k hb hk hst) hBE
  · -- Vellvm's `align` check fails: by the provenance
    subst hap
    rcases atom_ptr_cases ha with ⟨x, hx, hlx⟩ | hnil
    · rcases hP0 x _ hlx p (by simp [Equiv.Whole.RelF3.dvPtrs]) with hp1 | hp2
      · obtain ⟨aid, hpa⟩ := hp1
        obtain ⟨le, -, -, hl, -⟩ := hblk p.1 aid (by cases p; simp_all [Equiv.Ops.vptr])
        refine Or.inr (Or.inr (Or.inl ?_))
        refine ⟨t, _, _, e, _, p.1, aid, le, hh, evalTo_atom3 ha, ?_, hl, ?_⟩
        · obtain ⟨pa, pp⟩ := p
          simp only at hpa; subst hpa
          simp [ptrOf, Equiv.Bridge.VPtr.aid?]
        · intro hc
          have hk : Equiv.Whole.RunHypF3.accAlign t anns =
              Z.to_N (Vellvm.Semantics.Attributes.denote_int_syntax al) := by
            simp [Equiv.Whole.RunHypF3.accAlign, Vellvm.Semantics.Attributes.explicit_alignment, hal,
              Vellvm.Numeric.Rocqlib.option_map]
          have := Equiv.Whole.RunHypF3.ptrAligned_of_log p _ le (hLA aid le hl) (hlpos aid le hl) hc
          rw [hk, hfail] at this; cases this
      · exact absurd hp2 hpe
    · exact absurd hnil hpe

open Equiv.Whole.RelF3Excused in
open Equiv.Whole.RunHypF3 (Bad BadAccess BadRange BadAllocEnd BadAlign BadBound BadInbounds
  headAccess EvalTo ptrOf LogE) in
/-- `RelF3Excused.memBoundFails_bad` at `instrOkD5` (F5's `alloca` has no `num_elements` either). -/
theorem memBoundFails_bad5 (F : Equiv.Whole.RunHypF3.FTab) {y : VPos} {vi post} {names : List function_id} {libs : List function_id} {gl : List global_id} {ha : Bool}
    (hc : y.top.code = vi :: post) (hF : Equiv.Corr.instrOkD5 false names libs gl ha vi.1 = true)
    (hE : Equiv.Sim.InstrF3.MemBoundFails y.st.1 (Equiv.Sim.VInstr.locals y.st) vi) : BadBound F y := by
  obtain ⟨⟨iid, i⟩, md⟩ := vi
  cases iid <;> cases i <;> simp only [Equiv.Sim.InstrF3.MemBoundFails] at hE
  rename_i id t anns
  simp only [Equiv.Corr.instrOkD5, Bool.and_eq_true] at hF
  have hnone := Equiv.Corr.count_none_of_allocaAnnD hF.2
  obtain ⟨n, hn, hfail⟩ := hE
  simp only [Equiv.Sim.InstrF3.allocaCountV, hnone, Option.some.injEq] at hn
  subst hn
  refine ⟨id, t, anns, md, post, 1, hc, ?_, ?_⟩
  · simp only [Equiv.Whole.RunHypF3.AllocaCount, hnone]
  · intro hok
    obtain ⟨_, h2, h3, h4⟩ := hok
    simp only [Equiv.Whole.RunHypF3.nextAddr, Equiv.Bridge.Num.N_ofNat_toNat] at h4
    have e1 : ((1 : N) * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat =
        (1 : N).toNat * (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat :=
      Equiv.Bridge.Num.N_mul_toNat _ _
    rw [e1] at h2 h4
    have e2 : Equiv.Ops.LiveBound.VLive y.st.1 = Equiv.Whole.RunHypF3.vlive y.st.1 := rfl
    have e3 : Equiv.Ops.LiveBound.BV = Equiv.Whole.RunHypF3.BV := rfl
    rw [e2, e3] at hfail
    rcases hfail with h | h | h <;> omega

open Equiv.Whole.RelF3Excused in
open Equiv.Whole.RunHypF3 (Bad BadAccess BadRange BadAllocEnd BadAlign BadBound BadInbounds
  headAccess EvalTo ptrOf LogE) in
/-- `RelF4Walk.access_case_of_heap` at `memTyD5`. -/
theorem access_case_of_heap5 {F : Equiv.Whole.RunHypF3.FTab} {y : VPos} {μ : MemMap}
    {m : LLVM2Lean.IR.Mem}
    {t : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)} {w : Bool}
    (hh : headAccess y = some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e))
    (hmt : Equiv.Corr.memTyD5 t = true) (hok : Equiv.Corr.accessAnnOkD anns = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ y.st.1 m)
    (hP0 : ∀ i v, Maps.lookup i (Equiv.Sim.VInstr.locals y.st) = some v →
      ∀ p ∈ Equiv.Whole.RelF3.dvPtrs v, (∃ aid, p.2 = some [aid]) ∨ p.2 = some [])
    (hLM : Equiv.Whole.RelF3.LogMatch μ y m) (hS : HeapAt μ y m e)
    (hlpos : LogAlignPos y.log)
    (hLA : Equiv.Whole.RunHypF3.LogAligned y.log)
    (hE : ∃ a, Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals y.st) (some Equiv.Ops.ptrT) e = some a ∧
        ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat = 0 ∨
          Equiv.Sim.InstrF3.AccessExcused μ m a
            (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat
            (Equiv.Sim.InstrF3.accAlign t anns) w ∨
          Equiv.Sim.InstrF3.VAlignFails a anns)) :
    Bad F y := by
  have hn := Equiv.Sim.MemF5Helpers.memTyD5_storeSize_pos hmt
  obtain ⟨a, ha, hE⟩ := hE
  have hblk : ∀ addr aid, a = Equiv.Ops.vptr (addr, some [aid]) →
      ∃ le b k fam, y.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ m.meta? b = some k ∧
        k.kind = .heap fam ∧ k.hidden = false ∧ 0 < k.align ∧ μ.size aid ≤ k.size ∧ fam = .malloc := by
    intro addr aid hav
    subst hav
    obtain ⟨x, hx, hlx⟩ := atom_ptr_local ha rfl
    exact hS x addr aid hx hlx
  rcases hE with h0 | ⟨addr, aid, b, base, k, rfl, hb, hk, hBE⟩ | ⟨al, p, hal, hap, hfail, hpe⟩
  · omega
  · obtain ⟨le, b', k', fam, hl, hb', hk', hheap, hhid, hkpos, -, hfam⟩ := hblk addr aid rfl
    rw [hb] at hb'; simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hk] at hk'; cases hk'
    obtain ⟨b2, k2, hb2, hk2, hsz, hla⟩ := hLM aid le hl
    rw [hb] at hb2; simp only [Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, -⟩ := hb2
    rw [hk] at hk2; cases hk2
    exact access_bad_heap hh (evalTo_atom3 ha) hl hb hk (hM.inv.heapNotDead b k fam hk hheap) hhid
      hheap hfam hsz hla (hM.vab.base aid b le.base k hb hk).1 (accAlign_mem hok) hn hkpos hBE
  · subst hap
    rcases atom_ptr_cases ha with ⟨x, hx, hlx⟩ | hnil
    · rcases hP0 x _ hlx p (by simp [Equiv.Whole.RelF3.dvPtrs]) with hp1 | hp2
      · obtain ⟨aid, hpa⟩ := hp1
        obtain ⟨le, -, -, -, hl, -⟩ := hblk p.1 aid (by cases p; simp_all [Equiv.Ops.vptr])
        refine Or.inr (Or.inr (Or.inl ?_))
        refine ⟨t, _, _, e, _, p.1, aid, le, hh, evalTo_atom3 ha, ?_, hl, ?_⟩
        · obtain ⟨pa, pp⟩ := p
          simp only at hpa; subst hpa
          simp [ptrOf, Equiv.Bridge.VPtr.aid?]
        · intro hc
          have hk : Equiv.Whole.RunHypF3.accAlign t anns =
              Z.to_N (Vellvm.Semantics.Attributes.denote_int_syntax al) := by
            simp [Equiv.Whole.RunHypF3.accAlign, Vellvm.Semantics.Attributes.explicit_alignment, hal,
              Vellvm.Numeric.Rocqlib.option_map]
          have := Equiv.Whole.RunHypF3.ptrAligned_of_log p _ le (hLA aid le hl) (hlpos aid le hl) hc
          rw [hk, hfail] at this; cases this
      · exact absurd hp2 hpe
    · exact absurd hnil hpe

open Equiv.Whole.RelF3Excused in
open Equiv.Whole.RunHypF3 (Bad BadAccess BadRange BadAllocEnd BadAlign BadBound BadInbounds
  headAccess EvalTo ptrOf LogE) in
/-- `RelF4Walk.access_case_glob` at `memTyD5`. -/
theorem access_case_glob5 {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {x : VPos} {μ : MemMap}
    {genv : rmap dvalue} {mem0 mem : Mem}
    {t : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)} {w : Bool}
    (hh : headAccess x = some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e))
    (hst : w = true → GlueF4.headStore x = some (t, Equiv.Ops.ptrT, e))
    (hmt : Equiv.Corr.memTyD5 t = true) (hok : Equiv.Corr.accessAnnOkD anns = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ x.st.1 mem)
    (hLM : RelF3.LogMatch μ x mem) (hlp : Equiv.Whole.GlueF3.LogAlignPos x.log)
    (hLA : Equiv.Whole.RunHypF3.LogAligned x.log) (hGLog : GlueF4.GlobalsLogInv μ q genv mem0)
    (hFK : Equiv.Whole.GlueF3.FixedKept mem0 mem) (hg : globals x.st = genv)
    (hCG : GlueF4.ConstGlobals μ q genv mem) (hS : GlobAddr q μ mem x e)
    (hE : ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) genv (some Equiv.Ops.ptrT) e = some a ∧
        ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat = 0 ∨
          Equiv.Sim.InstrF3.AccessExcused μ mem a
            (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat
            (Equiv.Sim.InstrF3.accAlign t anns) w ∨
          Equiv.Sim.InstrF3.VAlignFails a anns)) :
    GlueF4.Bad4 q F x := by
  have hn := Equiv.Sim.MemF5Helpers.memTyD5_storeSize_pos hmt
  obtain ⟨addr, aid, b, base, k, hav, hlg, hb, hk, hal, hhid, hkind, hkpos⟩ := hS
  obtain ⟨a, ha, hE⟩ := hE
  rw [← hg, hav] at ha; cases ha
  obtain ⟨le, b2, k2, hl, hb2, hk2, hsz, hla, hlpos, hldvd⟩ :=
    gEntry_logG (q := q) hLM hlp hLA hGLog hFK hg hlg
  rw [hb] at hb2; simp only [Option.some.injEq, Prod.mk.injEq] at hb2
  obtain ⟨rfl, rfl⟩ := hb2
  rw [hk] at hk2; cases hk2
  have hv : EvalTo F (some Equiv.Ops.ptrT) e (GlueF4.withLogG q x).st
      (Equiv.Ops.vptr (addr, some [aid])) := evalTo_atom4 hav
  have hh' : headAccess (GlueF4.withLogG q x) =
      some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e) := hh
  rcases hE with h0 | ⟨addr', aid', b', base', k', he, hb', hk', hBE⟩ | ⟨al, p, hal', hap, hfail, hpe⟩
  · omega
  · simp only [Equiv.Ops.vptr, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [hb] at hb'; simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hk] at hk'; cases hk'
    rcases access_bad_glob hh' hv hl hal hhid hkind hsz hla (accAlign_mem hok) hn hkpos
        (hM.vab.base aid b le.base k hb hk).1 hBE with hbad | ⟨hw, hro⟩
    · exact .inl hbad
    · -- a write to a read-only global/const block: a `.const` block, a constant global
      have hc : k.kind = .const := by
        rcases hkind with h | h <;> simp [LLVM2Lean.IR.BlockMeta.readOnly, h] at hro ⊢
      obtain ⟨g, hgm, pv, hpv, hpa, hgc⟩ := hCG aid b le.base k hb hk hc
      refine .inr (.inl ⟨t, Equiv.Ops.ptrT, e, _, _, addr, pv.1, aid, g, hst hw, evalTo_atom4 hav,
        by simp [ptrOf, Equiv.Bridge.VPtr.aid?], hgm, hgc, by rw [hg]; exact hpv, ?_⟩)
      simp [ptrOf, hpa]
  · simp only [Equiv.Ops.vptr, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at hap
    subst hap
    refine .inl (Or.inr (Or.inr (Or.inl ⟨t, _, _, e, _, addr, aid, le, hh', hv,
      by simp [ptrOf, Equiv.Bridge.VPtr.aid?], hl, ?_⟩)))
    intro hc
    have hk : Equiv.Whole.RunHypF3.accAlign t anns =
        Z.to_N (Vellvm.Semantics.Attributes.denote_int_syntax al) := by
      simp [Equiv.Whole.RunHypF3.accAlign, Vellvm.Semantics.Attributes.explicit_alignment, hal',
        Vellvm.Numeric.Rocqlib.option_map]
    have := Equiv.Whole.RunHypF3.ptrAligned_of_log (addr, some [aid]) _ le (fun _ => hldvd) hlpos hc
    rw [hk, hfail] at this; cases this

open Equiv.Whole.RelF3Excused in
open Equiv.Whole.RunHypF3 (Bad BadAccess BadRange BadAllocEnd BadAlign BadBound BadInbounds
  headAccess EvalTo ptrOf LogE) in
/-- `RelF4Walk.excusedI3_bad4` at `instrOkD5`. -/
theorem excusedI3_bad5 {F : Equiv.Whole.RunHypF3.FTab} {y : VPos} {μ : MemMap}
    {m : LLVM2Lean.IR.Mem} {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {post : code dtyp}
    (hc : y.top.code = vi :: post) (hF : Equiv.Corr.instrOkD5 false names libs gl ha vi.1 = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ y.st.1 m)
    (hP0 : ∀ i v, Maps.lookup i (locals y.st) = some v →
      ∀ p ∈ Equiv.Whole.RelF3.dvPtrs v, (∃ aid, p.2 = some [aid]) ∨ p.2 = some [])
    (hLM : Equiv.Whole.RelF3.LogMatch μ y m)
    (hSt : ∀ e, headAddr4 vi.1.2 = some e → StackAt μ y m e)
    (hkpos : StackAlignPos μ m) (hlpos : LogAlignPos y.log)
    (hLA : Equiv.Whole.RunHypF3.LogAligned y.log)
    (hE : Equiv.Sim.InstrF3.ExcusedI3 μ y.st.1 m (locals y.st) vi) :
    Equiv.Whole.RunHypF3.Bad F y := by
  rcases hE with hE | hE
  · exact Or.inr (Or.inr (Or.inr (memBoundFails_bad5 F hc hF hE)))
  obtain ⟨⟨iid, i⟩, md⟩ := vi
  cases i with
  | INSTR_Load t pe anns =>
    obtain ⟨pt, e⟩ := pe
    cases iid with
    | IVoid _ => simp [Equiv.Corr.instrOkD5] at hF
    | IId id =>
      simp only [Equiv.Corr.instrOkD5, Bool.and_eq_true] at hF
      obtain ⟨⟨⟨hmt, hpt⟩, -⟩, hok⟩ := hF
      cases pt with
      | DTYPE_Base b =>
        cases b <;> simp [Equiv.Corr.ptrD] at hpt
        have hh : Equiv.Whole.RunHypF3.headAccess y =
            some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e) := by
          simp [Equiv.Whole.RunHypF3.headAccess, hc, Equiv.Ops.ptrT]
        exact access_case_of5 (F := F) (w := false) hh hmt hok hM hP0 hLM (hSt e rfl)
          hkpos hlpos hLA hE
      | _ => simp [Equiv.Corr.ptrD] at hpt
  | INSTR_Store tv pe anns =>
    obtain ⟨t, v⟩ := tv
    obtain ⟨pt, e⟩ := pe
    cases iid with
    | IId _ => simp [Equiv.Corr.instrOkD5] at hF
    | IVoid id =>
      simp only [Equiv.Corr.instrOkD5, Bool.and_eq_true] at hF
      obtain ⟨⟨⟨⟨hmt, -⟩, hpt⟩, -⟩, hok⟩ := hF
      cases pt with
      | DTYPE_Base b =>
        cases b <;> simp [Equiv.Corr.ptrD] at hpt
        have hh : Equiv.Whole.RunHypF3.headAccess y =
            some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e) := by
          simp [Equiv.Whole.RunHypF3.headAccess, hc, Equiv.Ops.ptrT]
        exact access_case_of5 (F := F) (w := true) hh hmt hok hM hP0 hLM (hSt e rfl)
          hkpos hlpos hLA hE
      | _ => simp [Equiv.Corr.ptrD] at hpt
  | INSTR_Op op =>
    cases op with
    | OP_GetElementPtr fl t pe idxs =>
      obtain ⟨pt, e⟩ := pe
      cases iid with
      | IVoid _ => simp [Equiv.Corr.instrOkD5] at hF
      | IId id =>
        simp only [Equiv.Corr.instrOkD5, Equiv.Corr.opOkD5, Bool.or_eq_true,
          Bool.and_eq_true] at hF
        have hpt : Equiv.Corr.ptrD pt = true := by
          rcases hF with hF | hF
          · simp [Equiv.Corr.opOkD] at hF
          · exact hF.1.1.1.1.2
        cases pt with
        | DTYPE_Base b =>
          cases b <;> simp [Equiv.Corr.ptrD] at hpt
          exact Or.inr (Or.inl (gep_case_of (F := F) hc hM hLM (hSt e rfl) hE))
        | _ => simp [Equiv.Corr.ptrD] at hpt
    | _ => simp [Equiv.Sim.InstrF3.ExcusedRest] at hE
  | _ => simp [Equiv.Sim.InstrF3.ExcusedRest] at hE

open Equiv.Whole.RelF3Excused in
open Equiv.Whole.RunHypF3 (Bad BadAccess BadRange BadAllocEnd BadAlign BadBound BadInbounds
  headAccess EvalTo ptrOf LogE) in
/-- `RelF4Walk.bad4_of_globAddr` at `instrOkD5`. -/
theorem bad4_of_globAddr5 {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {x : VPos} {μ : MemMap}
    {genv : rmap dvalue} {mem0 mem : Mem}
    {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {post : code dtyp}
    (hc : x.top.code = vi :: post)
    (hF : Equiv.Corr.instrOkD5 false names libs gl ha vi.1 = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ x.st.1 mem)
    (hLM : RelF3.LogMatch μ x mem) (hlp : Equiv.Whole.GlueF3.LogAlignPos x.log)
    (hLA : Equiv.Whole.RunHypF3.LogAligned x.log) (hGLog : GlueF4.GlobalsLogInv μ q genv mem0)
    (hFK : Equiv.Whole.GlueF3.FixedKept mem0 mem) (hg : globals x.st = genv)
    (hCG : GlueF4.ConstGlobals μ q genv mem)
    (hE : Equiv.Sim.CodeSim4.ExcusedI4 genv μ x.st.1 mem (locals x.st) vi)
    (hh : (headAddr4 vi.1.2).isSome = true)
    (hGA : ∀ e, headAddr4 vi.1.2 = some e → GlobAddr q μ mem x e) :
    GlueF4.Bad4 q F x := by
  obtain ⟨⟨iid, i⟩, md⟩ := vi
  cases i with
  | INSTR_Load t pe anns =>
    obtain ⟨pt, e⟩ := pe
    have hA := hGA e rfl
    cases iid with
    | IVoid _ => simp [Equiv.Corr.instrOkD5] at hF
    | IId id =>
      simp only [Equiv.Corr.instrOkD5, Bool.and_eq_true] at hF
      obtain ⟨⟨⟨hmt, hpt⟩, -⟩, hok⟩ := hF
      cases pt with
      | DTYPE_Base b =>
        cases b <;> simp [Equiv.Corr.ptrD] at hpt
        have hhd : Equiv.Whole.RunHypF3.headAccess x =
            some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e) := by
          simp [Equiv.Whole.RunHypF3.headAccess, hc, Equiv.Ops.ptrT]
        refine access_case_glob5 (F := F) (w := false) hhd (by simp) hmt hok hM hLM hlp hLA hGLog
          hFK hg hCG hA ?_
        rcases hE with h | h | h | h
        · rcases h with h | h
          · simp [Equiv.Sim.InstrF3.MemBoundFails] at h
          · simp only [Equiv.Sim.InstrF3.ExcusedRest] at h
            obtain ⟨a, ha, hr⟩ := h
            exact ⟨a, atomVal4_of_atomVal3 ha, hr⟩
        · simp [Equiv.Sim.CodeSim4.MallocBoundI] at h
        · simpa [Equiv.Sim.LocalsLive4.ExcusedRest4] using h
        · simp [Equiv.Sim.CodeSim4.MemIntrExcusedI] at h
      | _ => simp [Equiv.Corr.ptrD] at hpt
  | INSTR_Store tv pe anns =>
    obtain ⟨t, v⟩ := tv
    obtain ⟨pt, e⟩ := pe
    have hA := hGA e rfl
    cases iid with
    | IId _ => simp [Equiv.Corr.instrOkD5] at hF
    | IVoid id =>
      simp only [Equiv.Corr.instrOkD5, Bool.and_eq_true] at hF
      obtain ⟨⟨⟨⟨hmt, -⟩, hpt⟩, -⟩, hok⟩ := hF
      cases pt with
      | DTYPE_Base b =>
        cases b <;> simp [Equiv.Corr.ptrD] at hpt
        have hhd : Equiv.Whole.RunHypF3.headAccess x =
            some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e) := by
          simp [Equiv.Whole.RunHypF3.headAccess, hc, Equiv.Ops.ptrT]
        have hhs : GlueF4.headStore x = some (t, Equiv.Ops.ptrT, e) := by
          simp [GlueF4.headStore, hc, Equiv.Ops.ptrT]
        refine access_case_glob5 (F := F) (w := true) hhd (fun _ => hhs) hmt hok hM hLM hlp hLA
          hGLog hFK hg hCG hA ?_
        rcases hE with h | h | h | h
        · rcases h with h | h
          · simp [Equiv.Sim.InstrF3.MemBoundFails] at h
          · simp only [Equiv.Sim.InstrF3.ExcusedRest] at h
            obtain ⟨a, ha, hr⟩ := h
            exact ⟨a, atomVal4_of_atomVal3 ha, hr⟩
        · simp [Equiv.Sim.CodeSim4.MallocBoundI] at h
        · simpa [Equiv.Sim.LocalsLive4.ExcusedRest4] using h
        · simp [Equiv.Sim.CodeSim4.MemIntrExcusedI] at h
      | _ => simp [Equiv.Corr.ptrD] at hpt
  | INSTR_Op op =>
    cases op with
    | OP_GetElementPtr fl t pe idxs =>
      obtain ⟨pt, e⟩ := pe
      have hA := hGA e rfl
      cases iid with
      | IVoid _ => simp [Equiv.Corr.instrOkD5] at hF
      | IId id =>
        simp only [Equiv.Corr.instrOkD5, Equiv.Corr.opOkD5, Bool.or_eq_true,
          Bool.and_eq_true] at hF
        have hpt : Equiv.Corr.ptrD pt = true := by
          rcases hF with hF | hF
          · simp [Equiv.Corr.opOkD] at hF
          · exact hF.1.1.1.1.2
        cases pt with
        | DTYPE_Base b =>
          cases b <;> simp [Equiv.Corr.ptrD] at hpt
          refine .inl (Or.inr (Or.inl (gep_case_glob (F := F) hc hM hLM hlp hLA hGLog hFK hg hA ?_)))
          rcases hE with h | h | h | h
          · rcases h with h | h
            · simp [Equiv.Sim.InstrF3.MemBoundFails] at h
            · simp only [Equiv.Sim.InstrF3.ExcusedRest] at h
              obtain ⟨a, vs, ha, hvs, hr⟩ := h
              exact ⟨a, vs, atomVal4_of_atomVal3 ha, hvs, hr⟩
          · simp [Equiv.Sim.CodeSim4.MallocBoundI] at h
          · simpa [Equiv.Sim.LocalsLive4.ExcusedRest4] using h
          · simp [Equiv.Sim.CodeSim4.MemIntrExcusedI] at h
        | _ => simp [Equiv.Corr.ptrD] at hpt
    | _ => simp [headAddr4] at hh
  | _ => simp [headAddr4] at hh

/-! ## The excuse helpers -/

/-- **An F5 excuse whose address is `@g`, or a local holding a global/const pointer, is an excused
Vellvm segment over F5's machine** (`RelF4Walk.excused4_global` at `instrOkD5`, concluding
`ExcusedV5`). -/
theorem excused5_global {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab}
    {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL} {x : VPos} {μ : MemMap}
    {genv : rmap dvalue} {m : Module} {s : St} {ρ : Env} {ex : Option local_id}
    {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {post : code dtyp}
    (hS : SegAt F cv x) (hc : x.top.code = vi :: post)
    (hF : Equiv.Corr.instrOkD5 false names libs gl ha vi.1 = true)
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
    ExcusedV5 q F x cv := by
  obtain ⟨e, he, hA⟩ := hA
  obtain ⟨⟨hLF, -, -, hAO, -, -, hlp, hLA⟩, -, hFK, -⟩ := hI
  refine ⟨x, .refl x, hS, bad4_of_globAddr5 (F := F) hc hF hM hLF.2.2.2 hlp hLA hGLog hFK hg hCG hE
    (by rw [he]; rfl) fun e' he' => ?_⟩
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

/-- **An F5 excuse whose address is a local holding a heap pointer is an excused Vellvm segment over
F5's machine** (`RelF4Walk.excused4_heap` at `instrOkD5`, concluding `ExcusedV5`). -/
theorem excused5_heap {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab}
    {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL} {x : VPos} {μ : MemMap}
    {genv : rmap dvalue} {m : Module} {s : St} {ρ : Env} {ex : Option local_id}
    {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {post : code dtyp}
    (hS : SegAt F cv x) (hc : x.top.code = vi :: post)
    (hF : Equiv.Corr.instrOkD5 false names libs gl ha vi.1 = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ x.st.1 s.mem) (hI : InvF4 μ ex x cl ρ s.mem)
    (hL : LocalsLive4 μ s.mem ex (locals x.st) ρ)
    (hG : GlobalsLive4 μ m genv s) (hg : globals x.st = genv)
    (hE : Equiv.Sim.CodeSim4.ExcusedI4 genv μ x.st.1 s.mem (locals x.st) vi)
    (hA : ∃ e y addr aid, headAddr4 vi.1.2 = some e ∧ e = EXP_Ident (ID_Local y) ∧
        Maps.lookup y (locals x.st) = some (Equiv.Ops.vptr (addr, some [aid])) ∧
        HeapAid μ x s.mem aid) :
    ExcusedV5 q F x cv := by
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
  refine ⟨x, .refl x, hS, .inl (GlueF4.bad_withLogG ?_)⟩
  obtain ⟨⟨iid, i⟩, md⟩ := vi
  cases i with
  | INSTR_Load t pe anns =>
    obtain ⟨pt, e⟩ := pe
    simp only [headAddr4, Option.some.injEq] at he
    subst he
    cases iid with
    | IVoid _ => simp [Equiv.Corr.instrOkD5] at hF
    | IId id =>
      simp only [Equiv.Corr.instrOkD5, Bool.and_eq_true] at hF
      obtain ⟨⟨⟨hmt, hpt⟩, -⟩, hok⟩ := hF
      cases pt with
      | DTYPE_Base b =>
        cases b <;> simp [Equiv.Corr.ptrD] at hpt
        have hhd : Equiv.Whole.RunHypF3.headAccess x =
            some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, EXP_Ident (ID_Local y)) := by
          simp [Equiv.Whole.RunHypF3.headAccess, hc, Equiv.Ops.ptrT]
        refine access_case_of_heap5 (F := F) (w := false) hhd hmt hok hM hLF.1 hLF.2.2.2 hHA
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
    | IId _ => simp [Equiv.Corr.instrOkD5] at hF
    | IVoid id =>
      simp only [Equiv.Corr.instrOkD5, Bool.and_eq_true] at hF
      obtain ⟨⟨⟨⟨hmt, -⟩, hpt⟩, -⟩, hok⟩ := hF
      cases pt with
      | DTYPE_Base b =>
        cases b <;> simp [Equiv.Corr.ptrD] at hpt
        have hhd : Equiv.Whole.RunHypF3.headAccess x =
            some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, EXP_Ident (ID_Local y)) := by
          simp [Equiv.Whole.RunHypF3.headAccess, hc, Equiv.Ops.ptrT]
        refine access_case_of_heap5 (F := F) (w := true) hhd hmt hok hM hLF.1 hLF.2.2.2 hHA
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
      | IVoid _ => simp [Equiv.Corr.instrOkD5] at hF
      | IId id =>
        simp only [Equiv.Corr.instrOkD5, Equiv.Corr.opOkD5, Bool.or_eq_true,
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

/-- **An F5 excuse at the head instruction is an excused Vellvm segment over F5's machine**
(`RelF4Walk.excusedI4_excusedV4` at `instrOkD5`, concluding `ExcusedV5`): `MallocBoundI` and
`MemIntrExcusedI` are refuted by `hnc`; an address through `@g` or a global/const pointer is
`excused5_global`, through a heap pointer `excused5_heap`; otherwise the address is a stack
pointer and the excuse is F3's, `Bad` at `x`. -/
theorem excusedI5_excusedV5 {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab}
    {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL} {x : VPos} {μ : MemMap}
    {genv : rmap dvalue} {m : Module} {s : St} {ρ : Env} {ex : Option local_id}
    {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {post : code dtyp}
    (hS : SegAt F cv x) (hc : x.top.code = vi :: post)
    (hF : Equiv.Corr.instrOkD5 false names libs gl ha vi.1 = true)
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
    ExcusedV5 q F x cv := by
  by_cases hns : ∃ e, headAddr4 vi.1.2 = some e ∧ (Equiv.Sim.LocalsLive4.isGlobalD e = true ∨
      ∃ y addr aid, e = EXP_Ident (ID_Local y) ∧
        Maps.lookup y (locals x.st) = some (Equiv.Ops.vptr (addr, some [aid])) ∧
        (GlobalConstAid μ s.mem aid ∨ HeapAid μ x s.mem aid))
  · obtain ⟨e, he, hk⟩ := hns
    rcases hk with hgl | ⟨y, addr, aid, hy, hly, hgc | hh⟩
    · exact excused5_global hS hc hF hM hI hL hG hg hGLog hLG hE hxa hCG hGg hKA ⟨e, he, .inl hgl⟩
    · exact excused5_global hS hc hF hM hI hL hG hg hGLog hLG hE hxa hCG hGg hKA
        ⟨e, he, .inr ⟨y, addr, aid, hy, hly, hgc⟩⟩
    · exact excused5_heap hS hc hF hM hI hL hG hg hE ⟨e, y, addr, aid, he, hy, hly, hh⟩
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
  exact ⟨x, .refl x, hS, .inl (GlueF4.bad_withLogG (excusedI3_bad5 hc hF hM hLF.1 hLF.2.2.2 hSt hkpos hlpos hLA hE3))⟩

/-! ## Examples (rule 6)

The conclusion `ExcusedV5` and every premise but `hF` are the ones of F4's helpers, whose instances
are F4's (`ConstGlobalsExamples` for `hCG`, `RelF4Walk`'s callers `walk_step4_instr_gen`). The new
part is `hF` at `instrOkD5`: an F5 head that F4 does not admit.

* **Instance** `hF_loadDouble`: `%y = load double, ptr %p, align 8` is an F5 head (`memTyD5`).
* **Mutation** `not_instrOkD4_loadDouble`: the same head is not an F4 head (`memTyD` has no
  `double`), so `hF` at `instrOkD5` is a wider premise than F4's.
* **Mutation** `not_instrOkD5_loadFp80`: `x86_fp80` is not an F5 memory type, so `hF` is not
  vacuous.
-/

section Examples

/-- `%y = load double, ptr %p, align 8`. -/
def loadDouble : instr_id × instr dtyp :=
  (.IId (.Name (string% "y")), .INSTR_Load (.DTYPE_Base (.DTYPE_FP .FP_double))
    (.DTYPE_Base .DTYPE_Pointer, .EXP_Ident (.ID_Local (.Name (string% "p"))))
    [.ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))])

/-- `%y = load x86_fp80, ptr %p, align 8`. -/
def loadFp80 : instr_id × instr dtyp :=
  (.IId (.Name (string% "y")), .INSTR_Load (.DTYPE_Base (.DTYPE_FP .FP_x86_fp80))
    (.DTYPE_Base .DTYPE_Pointer, .EXP_Ident (.ID_Local (.Name (string% "p"))))
    [.ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))])

set_option maxRecDepth 10000 in
theorem hF_loadDouble : Equiv.Corr.instrOkD5 false [] [] [] true loadDouble = true := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem not_instrOkD4_loadDouble : Equiv.Corr.instrOkD4 false [] [] [] true loadDouble = false := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem not_instrOkD5_loadFp80 : Equiv.Corr.instrOkD5 false [] [] [] true loadFp80 = false := by
  decide +kernel

end Examples

end Equiv.Whole.ExcusedF5Walk
