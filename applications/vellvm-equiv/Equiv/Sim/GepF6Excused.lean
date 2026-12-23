import Equiv.Whole.RelF4Walk
import Equiv.Whole.RelF6
import Equiv.Whole.GlueF6Step
import Equiv.Whole.RunHypF6XFacts
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF4 (InvF4 LocalsInLogG GlobalConstAid HeapAid)
open Equiv.Whole.RelF4 (HeapAt GlobAddr gEntry_logG evalTo_atom4 atomVal4_of_not_global)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-!
# An excused F6 `getelementptr` is `Bad4`

`GepF6.gep_sim6A` takes `hnex`: at its head, `GepExcused` does not hold. The caller has `¬ Bad6`,
so it needs: an excused `gep` is `Bad4` (`gep_excused_bad4`). F5 proves this in
`ExcusedF5Walk` at `MemF3`/`InvF4`; this file proves it at `MemF6`/`InvF6`:

* `@g`, or a local holding a global/const pointer: `gep_case_glob6` (`RelF4Walk.gep_case_glob` at
  `MemF6`; it reads only `.inv.rel` and `.vab.base`);
* a local holding a heap pointer: `gep_case_of_heap6` (`RelF4Walk.gep_case_of_heap` at `MemF6`);
* otherwise a logged stack pointer (`LocalsLiveF6`'s stack arm): `gep_case_stack6`. A `gep` is not
  an access, so `F6.BadDangling` does not make the block alive, and `RelF3Excused.size_le_block`
  (alive blocks only) does not apply. Vellvm's size is at most the block's from **`StackSized`**,
  `MemF6.stackSz` field, so it is a premise here (`hSS`);
* G3 (`inbounds` off a nonzero null-provenance address) is `BadInboundsNull` as is.

Duplication: `gep_case_glob6`/`gep_case_of_heap6` are `RelF4Walk`'s with `MemF6` for `MemF3`;
`globPtr_of_name6` is `ExcusedF6.globPtr_of_name`;
`StackSized` is the text of `RelF6.StackSized`.
-/

namespace Equiv.Sim.GepF6Excused

/-- **Vellvm's size of a stack allocation is at most its block's**, alive or not (`RelF6.StackSized`,
the `MemF6.stackSz` field; the dead-block twin of `MemF6.sb`). -/
def StackSized (μ : MemMap) (m : LLVM2Lean.IR.Mem) : Prop :=
  ∀ aid b base k, μ.ι.blockOf aid = some (b, base) → m.meta? b = some k → k.kind = .stack →
    μ.size aid ≤ k.size

/-- The address operand `e`, a local holding a one-allocation pointer, is into a logged stack
block (`RelF3Excused.StackAt` without `alive`, `hidden`, `readOnly`). -/
def StackAt6 (μ : MemMap) (y : VPos) (m : LLVM2Lean.IR.Mem) (e : exp dtyp) : Prop :=
  ∀ x addr aid, e = EXP_Ident (ID_Local x) →
    Maps.lookup x (Equiv.Sim.VInstr.locals y.st) = some (Equiv.Ops.vptr (addr, some [aid])) →
    ∃ le b k, y.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ m.meta? b = some k ∧
      k.kind = .stack

open Equiv.Whole.RelF3Excused in
open Equiv.Whole.RunHypF3 (BadInbounds ptrOf) in
/-- **An excused flagged `getelementptr` off a (possibly dead) stack block is `BadInbounds`**:
`RelF3Excused.gep_case_of` with `StackSized` in place of `size_le_block`. -/
theorem gep_case_stack6 {F : Equiv.Whole.RunHypF3.FTab} {y : VPos} {μ : MemMap} {σ : Equiv.Bridge.VState}
    {m : LLVM2Lean.IR.Mem} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    {id : raw_id} {fl : gep_flags} {t : dtyp} {e : exp dtyp} {idxs : List (dtyp × exp dtyp)}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : y.top.code = ((IId id, INSTR_Op (OP_GetElementPtr fl t (Equiv.Ops.ptrT, e) idxs)), md) :: c)
    (hM : Equiv.Whole.RelF6.MemF6 μ σ m wild Ad) (hSS : StackSized μ m)
    (hLM : Equiv.Whole.RelF3.LogMatch μ y m) (hS : StackAt6 μ y m e)
    (hE : ∃ a vs, Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals y.st) (some Equiv.Ops.ptrT) e = some a ∧
        idxs.mapM (fun (t, x) => Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals y.st) (some t) x) = some vs ∧
        Equiv.Sim.InstrF3.GepExcused μ m fl t a vs) :
    BadInbounds F y := by
  obtain ⟨a, vs, ha, hvs, hGE⟩ := hE
  rcases hGE with ⟨hfl, addr, aid, b, base, k, steps, rfl, hb, hk, hst, hG⟩ |
    ⟨hin, hz, addr, steps, rfl, hne, hst⟩
  rotate_left
  · obtain ⟨hlen, hzip⟩ := mapM_atoms hvs
    exact Or.inr ⟨id, fl, t, Equiv.Ops.ptrT, e, idxs, md, c, addr, vs, steps, hc, hin,
      evalTo_atom3 ha, hne, hlen, fun ie w hm => evalTo_atom3 (hzip ie w hm), hst, hz⟩
  obtain ⟨x, hx, hlx⟩ := atom_ptr_local ha rfl
  obtain ⟨le, b', k', hl, hb', hk', hstk⟩ := hS x addr aid hx hlx
  rw [hb] at hb'; simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [hk] at hk'; cases hk'
  obtain ⟨b2, k2, hb2, hk2, hsz, -⟩ := hLM aid le hl
  have hle := hSS aid b le.base k hb hk hstk
  obtain ⟨hlen, hzip⟩ := mapM_atoms hvs
  refine Or.inl ⟨id, fl, t, Equiv.Ops.ptrT, e, idxs, md, c, _, vs, addr, aid, le, steps, hc, hfl,
    evalTo_atom3 ha, by simp [ptrOf, Equiv.Bridge.VPtr.aid?], hl, hlen,
    fun ie w hm => evalTo_atom3 (hzip ie w hm), hst, ?_⟩
  rcases hG with hG | hG
  · exact absurd (hM.vab.base aid b le.base k hb hk) hG
  · cases hio : Equiv.Whole.RunHypF3.gepInObject fl.gep_nuw
        (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0)
        (addr.toInt - le.base.toInt) le.size.toNat steps
    · rfl
    · rw [gepInObject_mono (by omega) hio] at hG; cases hG

open Equiv.Whole.RelF3Excused in
open Equiv.Whole.RunHypF3 (BadInbounds ptrOf) in
/-- `RelF4Walk.gep_case_of_heap` at `MemF6` (only `.vab.base` is read). -/
theorem gep_case_of_heap6 {F : Equiv.Whole.RunHypF3.FTab} {y : VPos} {μ : MemMap} {σ : Equiv.Bridge.VState}
    {m : LLVM2Lean.IR.Mem} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    {id : raw_id} {fl : gep_flags} {t : dtyp} {e : exp dtyp} {idxs : List (dtyp × exp dtyp)}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : y.top.code = ((IId id, INSTR_Op (OP_GetElementPtr fl t (Equiv.Ops.ptrT, e) idxs)), md) :: c)
    (hM : Equiv.Whole.RelF6.MemF6 μ σ m wild Ad)
    (hLM : Equiv.Whole.RelF3.LogMatch μ y m) (hS : HeapAt μ y m e)
    (hE : ∃ a vs, Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals y.st) (some Equiv.Ops.ptrT) e = some a ∧
        idxs.mapM (fun (t, x) => Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals y.st) (some t) x) = some vs ∧
        Equiv.Sim.InstrF3.GepExcused μ m fl t a vs) :
    BadInbounds F y := by
  obtain ⟨a, vs, ha, hvs, hGE⟩ := hE
  rcases hGE with ⟨hfl, addr, aid, b, base, k, steps, rfl, hb, hk, hst, hG⟩ |
    ⟨hin, hz, addr, steps, rfl, hne, hst⟩
  rotate_left
  · obtain ⟨hlen, hzip⟩ := mapM_atoms hvs
    exact Or.inr ⟨id, fl, t, Equiv.Ops.ptrT, e, idxs, md, c, addr, vs, steps, hc, hin,
      evalTo_atom3 ha, hne, hlen, fun ie w hm => evalTo_atom3 (hzip ie w hm), hst, hz⟩
  obtain ⟨x, hx, hlx⟩ := atom_ptr_local ha rfl
  obtain ⟨le, b', k', fam, hl, hb', hk', -, -, -, hle, -⟩ := hS x addr aid hx hlx
  rw [hb] at hb'; simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [hk] at hk'; cases hk'
  obtain ⟨b2, k2, hb2, hk2, hsz, -⟩ := hLM aid le hl
  obtain ⟨hlen, hzip⟩ := mapM_atoms hvs
  refine Or.inl ⟨id, fl, t, Equiv.Ops.ptrT, e, idxs, md, c, _, vs, addr, aid, le, steps, hc, hfl,
    evalTo_atom3 ha, by simp [ptrOf, Equiv.Bridge.VPtr.aid?], hl, hlen,
    fun ie w hm => evalTo_atom3 (hzip ie w hm), hst, ?_⟩
  rcases hG with hG | hG
  · exact absurd (hM.vab.base aid b le.base k hb hk) hG
  · cases hio : Equiv.Whole.RunHypF3.gepInObject fl.gep_nuw
        (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0)
        (addr.toInt - le.base.toInt) le.size.toNat steps
    · rfl
    · rw [gepInObject_mono (by omega) hio] at hG; cases hG

open Equiv.Whole.RelF3Excused in
open Equiv.Whole.RunHypF3 (ptrOf) in
/-- `RelF4Walk.gep_case_glob` at `MemF6` (only `.inv.rel` and `.vab.base` are read). -/
theorem gep_case_glob6 {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {x : VPos} {μ : MemMap}
    {genv : rmap dvalue} {mem0 m : LLVM2Lean.IR.Mem} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    {id : raw_id} {fl : gep_flags} {t : dtyp} {e : exp dtyp} {idxs : List (dtyp × exp dtyp)}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((IId id, INSTR_Op (OP_GetElementPtr fl t (Equiv.Ops.ptrT, e) idxs)), md) :: c)
    (hM : Equiv.Whole.RelF6.MemF6 μ x.st.1 m wild Ad)
    (hLM : Equiv.Whole.RelF3.LogMatch μ x m) (hlp : Equiv.Whole.GlueF3.LogAlignPos x.log)
    (hLA : Equiv.Whole.RunHypF3.LogAligned x.log) (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv mem0)
    (hFK : Equiv.Whole.GlueF3.FixedKept mem0 m) (hg : globals x.st = genv)
    (hS : GlobAddr q μ m x e)
    (hE : ∃ a vs, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) genv (some Equiv.Ops.ptrT) e = some a ∧
        idxs.mapM (fun (t', z) => Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals x.st) (some t') z) = some vs ∧
        Equiv.Sim.InstrF3.GepExcused μ m fl t a vs) :
    Equiv.Whole.RunHypF3.BadInbounds F (Equiv.Whole.GlueF4.withLogG q x) := by
  obtain ⟨addr0, aid0, b0, base0, k0, hav, hlg, hb0, hk0, hal0, -, hkind, -⟩ := hS
  obtain ⟨a, vs, ha, hvs, hGE⟩ := hE
  rw [← hg, hav] at ha; cases ha
  obtain ⟨hlen, hzip⟩ := mapM_atoms hvs
  rcases hGE with ⟨hfl, addr, aid, b, base, k, steps, he, hb, hk, hst, hG⟩ |
    ⟨hin, hz, addr, steps, he, hne, hst⟩
  rotate_left
  · simp only [Equiv.Ops.vptr, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq,
    ] at he
    cases he
  simp only [Equiv.Ops.vptr, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at he
  cases he
  rw [hb0] at hb; simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [hk0] at hk; cases hk
  obtain ⟨le, b2, k2, hl, hb2, hk2, hsz, -, -, -⟩ :=
    gEntry_logG (q := q) hLM hlp hLA hGLog hFK hg hlg
  rw [hb0] at hb2; simp only [Option.some.injEq, Prod.mk.injEq] at hb2
  obtain ⟨rfl, rfl⟩ := hb2
  rw [hk0] at hk2; cases hk2
  have hle := Equiv.Whole.RelF4.size_le_block_nf hM.inv.rel hb0 hk0 hal0
    (by rcases hkind with h | h <;> simp [h])
  refine Or.inl ⟨id, fl, t, Equiv.Ops.ptrT, e, idxs, md, c, _, vs, addr0, aid0, le, steps, hc, hfl,
    evalTo_atom4 hav, by simp [ptrOf, Equiv.Bridge.VPtr.aid?], hl, hlen,
    fun ie w hm => evalTo_atom3 (hzip ie w hm), hst, ?_⟩
  rcases hG with hG | hG
  · exact absurd (hM.vab.base aid0 b0 le.base k0 hb0 hk0) hG
  · cases hio : Equiv.Whole.RunHypF3.gepInObject fl.gep_nuw
        (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0)
        (addr0.toInt - le.base.toInt) le.size.toNat steps
    · rfl
    · rw [gepInObject_mono (by omega) hio] at hG; cases hG

/-- **The global/const pointer of an `@g` address** (as
`ExcusedF6.globPtr_of_name`: `RelF4Walk.globPtr_walk4` from the name's membership in
`globNamesD`). -/
theorem globPtr_of_name6 {ws : List Equiv.Corr.FnWit} {q : mcfg dtyp} {m : Module} {μ : MemMap}
    {genv : rmap dvalue} {s : St} (hC : Equiv.Corr.CorrWith ws q m)
    (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s) {g : raw_id}
    (hs : g ∈ Equiv.Corr.globNamesD q) : ∃ g0 ∈ q.m_globals,
      g0.g_ident = g ∧ ∃ pv, Maps.lookup g genv = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
        Equiv.Sim.LocalsLive4.GlobalPtr μ s.mem pv := by
  simp only [Equiv.Corr.globNamesD, List.mem_map] at hs
  obtain ⟨g0, hg0, hid⟩ := hs
  refine ⟨g0, hg0, hid, ?_⟩
  obtain ⟨gl, hgl, hr⟩ := Equiv.Whole.RelF4.forall2_left' hC.globals hg0
  obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hgl
  have hgi' : m.globals[i]? = some gl := by
    rw [Array.getElem?_eq_getElem (by simpa using hi)]; simp [← hgi]
  obtain ⟨pv, pl, hpv, -, -, hGP⟩ := hGL i gl hgi'
  have hn := hr.1; rw [hid] at hn; subst hn
  exact ⟨pv, hpv, hGP⟩

/-- **An excused F6 `getelementptr` is `Bad4`** (`ExcusedF5Walk`'s gep case at F6, for
`GepF6.gep_sim6A`'s `hnex`): through `@g` or a local holding a global/const pointer it is
`gep_case_glob6`; through a heap pointer `gep_case_of_heap6`; otherwise the base is a logged stack
pointer (`LocalsLiveF6`'s stack arm, possibly dead) or has null provenance, and `gep_case_stack6`
applies with `StackSized`. -/
theorem gep_excused_bad4 {ws : List Equiv.Corr.FnWit} {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab}
    {x : VPos} {μ : MemMap} {genv : rmap dvalue} {m : Module} {s : St} {ρ : Env}
    {ex : Option local_id} {cl : Equiv.Whole.GlueF1.SegL} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    {x0 : raw_id} {fl : gep_flags} {dt : dtyp} {e : exp dtyp} {idxs : List (dtyp × exp dtyp)}
    {md : List (metadata dtyp)} {post : code dtyp}
    (hc : x.top.code = ((IId x0, INSTR_Op (OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md) :: post)
    (hM : Equiv.Whole.RelF6.MemF6 μ x.st.1 s.mem wild Ad) (hI : Equiv.Whole.RelF6.InvF6 μ ex x cl ρ s.mem wild)
    (hSS : StackSized μ s.mem) (hxa : Equiv.Sim.InstrF3.NotArgv ex e)
    (hC : Equiv.Corr.CorrWith ws q m) (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s)
    (hgn : ∀ g, e = EXP_Ident (ID_Global g) → g ∈ Equiv.Corr.globNamesD q)
    (hg : globals x.st = genv) (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLG : LocalsInLogG q x ex)
    (hE : ∃ a vs, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) genv (some Equiv.Ops.ptrT) e = some a ∧
        idxs.mapM (fun (t, z) => Equiv.Sim.InstrF3.atomVal3 (locals x.st) (some t) z) = some vs ∧
        Equiv.Sim.InstrF3.GepExcused μ s.mem fl dt a vs) :
    Equiv.Whole.GlueF4.Bad4 q F x := by
  obtain ⟨⟨hLF, -, hHL, hAO, -, ⟨-, hlpos, hLA⟩, -⟩, -, hFK, -, hBS⟩ := hI
  have hKA : ∀ aid b r k, μ.ι.blockOf aid = some (b, r) → s.mem.meta? b = some k →
      (k.kind = .global ∨ k.kind = .const) → 0 < k.align :=
    fun _ _ _ _ hb hk _ => hBS.align_pos hb hk
  have hglob : ∀ (hA : GlobAddr q μ s.mem x e), Equiv.Whole.GlueF4.Bad4 q F x := fun hA =>
    .inl (Or.inr (Or.inl
      (gep_case_glob6 (F := F) hc hM hLF.2.2.2 hlpos hLA hGLog hFK hg hA hE)))
  -- `@g`
  by_cases hgl : Equiv.Sim.LocalsLive4.isGlobalD e = true
  · cases e with
    | EXP_Ident i =>
      cases i with
      | ID_Global g =>
        obtain ⟨g0, hg0, hid, pv, hpv, hGP⟩ := globPtr_of_name6 hC hGL (hgn g rfl)
        exact hglob (Equiv.Whole.RelF4.globAddr_global hg0 hid (by rw [hg]; exact hpv) hGP hKA)
      | ID_Local _ => simp [Equiv.Sim.LocalsLive4.isGlobalD] at hgl
    | _ => simp [Equiv.Sim.LocalsLive4.isGlobalD] at hgl
  have hng : Equiv.Sim.LocalsLive4.isGlobalD e = false := by simpa using hgl
  have hE3 : ∃ a vs, Equiv.Sim.InstrF3.atomVal3 (locals x.st) (some Equiv.Ops.ptrT) e = some a ∧
      idxs.mapM (fun (t, z) => Equiv.Sim.InstrF3.atomVal3 (locals x.st) (some t) z) = some vs ∧
      Equiv.Sim.InstrF3.GepExcused μ s.mem fl dt a vs := by
    obtain ⟨a, vs, ha, hvs, hr⟩ := hE
    exact ⟨a, vs, by rwa [atomVal4_of_not_global hng] at ha, hvs, hr⟩
  have hne : ∀ y, e = EXP_Ident (ID_Local y) → ex ≠ some y := fun y hy hex => hxa y hex hy
  have hmem : ∀ addr aid, aid ∈ Equiv.Whole.RelF3.dvAids (Equiv.Ops.vptr (addr, some [aid])) := by
    intro addr aid; simp [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?]
  -- a local holding a global/const or heap pointer
  by_cases hns : ∃ y addr aid, e = EXP_Ident (ID_Local y) ∧
      Maps.lookup y (locals x.st) = some (Equiv.Ops.vptr (addr, some [aid])) ∧
      (GlobalConstAid μ s.mem aid ∨ HeapAid μ x s.mem aid)
  · obtain ⟨y, addr, aid, rfl, hly, hgc | hh⟩ := hns
    · exact hglob (Equiv.Whole.RelF4.globAddr_local hly (hne y rfl) hLG hAO hgc hKA)
    · have hHA : HeapAt μ x s.mem (EXP_Ident (ID_Local y)) := by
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
      exact .inl (Equiv.Whole.GlueF4.bad_withLogG (Or.inr (Or.inl
        (gep_case_of_heap6 (F := F) hc hM hLF.2.2.2 hHA hE3))))
  -- otherwise a logged (possibly dead) stack pointer, or null provenance
  have hSA : StackAt6 μ x s.mem e := by
    intro y addr aid hy hly
    rcases hLF.2.2.1 y _ hly aid (hmem addr aid) with hgc | hh | ⟨le, b, k, hl, hb, hk, -, -, hst, -⟩
    · exact absurd ⟨y, addr, aid, hy, hly, .inl hgc⟩ hns
    · exact absurd ⟨y, addr, aid, hy, hly, .inr hh⟩ hns
    · exact ⟨le, b, k, hl, hb, hk, hst⟩
  exact .inl (Equiv.Whole.GlueF4.bad_withLogG (Or.inr (Or.inl
    (gep_case_stack6 (F := F) hc hM hSS hLF.2.2.2 hSA hE3))))

/-- **`Bad4` is refuted along `RunHypF6X`'s run** (clause 0, `RunHypF4At` over `Reach6`): what the
generic (`Bx`) gep arms read instead of `¬ Bad6`, whose first disjunct `Bad4` is. The gep arms use
one proof, `RunHypF6XFacts.not_bad4_X`. -/
theorem not_bad4_of_X {Adm : Prop} {p : Equiv.Fragment.Prog} (h : Equiv.Whole.F6.RunHypF6X Adm p)
    {F : Equiv.Whole.RunHypF3.FTab} {x : VPos} (hx : Equiv.Whole.F6.Reach6 p F x) :
    ¬ Equiv.Whole.GlueF4.Bad4 (Equiv.Corr.lower p) F x :=
  Equiv.Whole.RunHypF6XFacts.not_bad4_X h hx

/-- **`gep_hnex6` from `¬ Bad4`** (at any `Ad`): the form the generic arms use, with `¬ Bad4` from
`not_bad4_of_X`. `gep_hnex6` (below) is this at `¬ Bad6`'s first disjunct. -/
theorem gep_hnex6_bad4 {ws : List Equiv.Corr.FnWit} {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab}
    {x : VPos} {μ : MemMap} {genv : rmap dvalue} {m : Module} {s : St} {ρ : Env}
    {ex : Option local_id} {cl : Equiv.Whole.GlueF1.SegL} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    {x0 : raw_id} {fl : gep_flags} {dt : dtyp} {e : exp dtyp} {idxs : List (dtyp × exp dtyp)}
    {md : List (metadata dtyp)} {post : code dtyp}
    (hc : x.top.code = ((IId x0, INSTR_Op (OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md) :: post)
    (hB4 : ¬ Equiv.Whole.GlueF4.Bad4 q F x)
    (hM : Equiv.Whole.RelF6.MemF6 μ x.st.1 s.mem wild Ad) (hI : Equiv.Whole.RelF6.InvF6 μ ex x cl ρ s.mem wild)
    (hSS : StackSized μ s.mem) (hxa : Equiv.Sim.InstrF3.NotArgv ex e)
    (hC : Equiv.Corr.CorrWith ws q m) (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s)
    (hgn : ∀ g, e = EXP_Ident (ID_Global g) → g ∈ Equiv.Corr.globNamesD q)
    (hg : globals x.st = genv) (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLG : LocalsInLogG q x ex) :
    ∀ av vs, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some av →
      idxs.mapM (fun (t, z) => Equiv.Sim.InstrF3.atomVal3 (locals x.st) (some t) z) = some vs →
      ¬ Equiv.Sim.InstrF3.GepExcused μ s.mem fl dt av vs :=
  fun av vs ha hvs hG => hB4 (gep_excused_bad4 (F := F) hc hM hI hSS hxa hC hGL hgn hg hGLog
    hLG ⟨av, vs, ha, hvs, hG⟩)

/-- **`gep_sim6A`'s `hnex` from `¬ Bad6`**: at a `¬ Bad6` gep head, `GepExcused` fails for every
value of the base and the indices (`gep_excused_bad4`; `Bad4` is `Bad6`'s first disjunct). -/
theorem gep_hnex6 {ws : List Equiv.Corr.FnWit} {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab}
    {x : VPos} {μ : MemMap} {genv : rmap dvalue} {m : Module} {s : St} {ρ : Env}
    {ex : Option local_id} {cl : Equiv.Whole.GlueF1.SegL} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    {x0 : raw_id} {fl : gep_flags} {dt : dtyp} {e : exp dtyp} {idxs : List (dtyp × exp dtyp)}
    {md : List (metadata dtyp)} {post : code dtyp}
    (hc : x.top.code = ((IId x0, INSTR_Op (OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md) :: post)
    (hB : ¬ Equiv.Whole.GlueF6Step.Bad6 q F x)
    (hM : Equiv.Whole.RelF6.MemF6 μ x.st.1 s.mem wild Ad) (hI : Equiv.Whole.RelF6.InvF6 μ ex x cl ρ s.mem wild)
    (hSS : StackSized μ s.mem) (hxa : Equiv.Sim.InstrF3.NotArgv ex e)
    (hC : Equiv.Corr.CorrWith ws q m) (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s)
    (hgn : ∀ g, e = EXP_Ident (ID_Global g) → g ∈ Equiv.Corr.globNamesD q)
    (hg : globals x.st = genv) (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLG : LocalsInLogG q x ex) :
    ∀ av vs, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some av →
      idxs.mapM (fun (t, z) => Equiv.Sim.InstrF3.atomVal3 (locals x.st) (some t) z) = some vs →
      ¬ Equiv.Sim.InstrF3.GepExcused μ s.mem fl dt av vs :=
  gep_hnex6_bad4 hc (fun b => hB (.inl b)) hM hI hSS hxa hC hGL hgn hg hGLog hLG

end Equiv.Sim.GepF6Excused
