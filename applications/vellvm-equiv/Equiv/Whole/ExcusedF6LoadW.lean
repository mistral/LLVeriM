import Equiv.Whole.ExcusedF6Load
import Equiv.Whole.RelF6LiveW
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
open Equiv.Whole.RelF4 (InvF4 LocalsInLogG GlobalConstAid HeapAid headAddr4)
open Equiv.Whole.RelF4 (HeapAt GlobAddr access_bad_heap access_bad_glob gEntry_logG evalTo_atom4 atomVal4_of_atomVal3 atomVal4_of_not_global)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-!
# an excused `load` is `Bad4` at `wild := true`

`ExcusedF6Load.load_excused_bad4` reads `InvF6 … false`: its access leaves `access_case_of6` and
`access_case_of_heap6` take (L0) at `false` for every local (`hP0`), and use it only at the
operand's local, in Vellvm's align-failure branch, to get one allocation id. At `wild := true`
(L0) admits `p.2 = none` at any local, but `¬ F6.BadWild` excludes it at the accessed operand
(`RelF6LiveW.aidOpd_access`). This file restates the two leaves with `hP0` at the operand only
(`aid? p ≠ none`), and `load_excused_bad4W` over `InvF6 … wild` with `¬ F6.BadWild`.

Duplication: `access_case_of6W`/`access_case_of_heap6W`/`load_excused_bad4W` are
`ExcusedF6Load`'s proofs with that one premise changed. For the F6a forms, `hP0` at `false` gives
the operand form, except at a `some []` local, which the align-failure branch refutes separately.

Lock flag: all three take `MemF6 … wM` at any `wM` (as does `access_case_glob6W`, the base
`access_case_glob6` restated). They read only `MemF6`'s `vab.base`, `inv.heapNotDead`, `live` and
`owned`, none of which mentions the lock, so `CodeStep6`'s `MemF6 … true` feeds them directly.
-/

namespace Equiv.Whole.ExcusedF6

/-- A pointer with an allocation id has exactly one. -/
theorem aid_of_ne {q : Equiv.Bridge.VPtr} (h : Equiv.Bridge.VPtr.aid? q ≠ none) :
    ∃ aid, q.2 = some [aid] := by
  obtain ⟨a, pr⟩ := q
  match pr, h with
  | some [aid], _ => exact ⟨aid, rfl⟩
  | none, h => exact absurd rfl h
  | some [], h => exact absurd rfl h
  | some (_ :: _ :: _), h => exact absurd rfl h

open Equiv.Whole.RelF3Excused in
open Equiv.Whole.RunHypF3 (Bad BadAccess BadRange BadAllocEnd BadAlign BadBound BadInbounds
  headAccess EvalTo ptrOf LogE) in
/-- `ExcusedF6.access_case_of6` with `hP0` read only at the operand's local, as `aid? ≠ none` (at
`wild := true` other locals may hold a wild pointer; `¬ F6.BadWild` gives it at the operand). -/
theorem access_case_of6W {F : Equiv.Whole.RunHypF3.FTab} {y : VPos} {μ : MemMap}
    {m : LLVM2Lean.IR.Mem}
    {t : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)} {w : Bool}
    (hh : headAccess y = some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e))
    (hn : 0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat) (hok : Equiv.Corr.accessAnnOkD anns = true)
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {wM : Bool} (hM : Equiv.Whole.RelF6.MemF6 μ y.st.1 m wM Ad)
    (hP0 : ∀ i (p : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local i) →
      Maps.lookup i (Equiv.Sim.VInstr.locals y.st) = some (Equiv.Ops.vptr p) →
      Equiv.Bridge.VPtr.aid? p ≠ none)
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
    · obtain ⟨aid, hpa⟩ := aid_of_ne (hP0 x p hx hlx)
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
    · exact absurd hnil hpe

open Equiv.Whole.RelF3Excused in
open Equiv.Whole.RunHypF3 (Bad BadAccess BadRange BadAllocEnd BadAlign BadBound BadInbounds
  headAccess EvalTo ptrOf LogE) in
/-- `ExcusedF6.access_case_of_heap6` with `hP0` read only at the operand's local (as `access_case_of6W`). -/
theorem access_case_of_heap6W {F : Equiv.Whole.RunHypF3.FTab} {y : VPos} {μ : MemMap}
    {m : LLVM2Lean.IR.Mem}
    {t : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)} {w : Bool}
    (hh : headAccess y = some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e))
    (hn : 0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat) (hok : Equiv.Corr.accessAnnOkD anns = true)
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {wM : Bool} (hM : Equiv.Whole.RelF6.MemF6 μ y.st.1 m wM Ad)
    (hP0 : ∀ i (p : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local i) →
      Maps.lookup i (Equiv.Sim.VInstr.locals y.st) = some (Equiv.Ops.vptr p) →
      Equiv.Bridge.VPtr.aid? p ≠ none)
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
    · obtain ⟨aid, hpa⟩ := aid_of_ne (hP0 x p hx hlx)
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
    · exact absurd hnil hpe

open Equiv.Whole.RelF3Excused in
open Equiv.Whole.RunHypF3 (Bad BadAccess BadRange BadAllocEnd BadAlign BadBound BadInbounds
  headAccess EvalTo ptrOf LogE) in
/-- `ExcusedF6.access_case_glob6` at any lock flag `wM`: the proof reads only `MemF6.vab.base`,
which does not depend on the lock. -/
theorem access_case_glob6W {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {x : VPos} {μ : MemMap}
    {genv : rmap dvalue} {mem0 mem : Mem}
    {t : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)} {w : Bool}
    (hh : headAccess x = some (t, Equiv.Whole.RunHypF3.accAlign t anns, Equiv.Ops.ptrT, e))
    (hst : w = true → GlueF4.headStore x = some (t, Equiv.Ops.ptrT, e))
    (hn : 0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat) (hok : Equiv.Corr.accessAnnOkD anns = true)
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {wM : Bool} (hM : Equiv.Whole.RelF6.MemF6 μ x.st.1 mem wM Ad)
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
/-- **An excused F6 `load` is `Bad4`, at any `wild`** (`ExcusedF6.load_excused_bad4` over
`InvF6 … wild`, with `¬ F6.BadWild`): the operand's local holds a one-allocation pointer
(`RelF6LiveW.aidOpd_access`), which is all the access leaves read of (L0)
(`access_case_of6W`/`access_case_of_heap6W`), and the stack pointer is live by
`RelF6LiveW.livePtr4_accessW_memF6`. -/
theorem load_excused_bad4W {ws : List Equiv.Corr.FnWit} {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab}
    {x : VPos} {μ : MemMap} {genv : rmap dvalue} {m : Module} {s : St} {ρ : Env}
    {ex : Option local_id} {cl : Equiv.Whole.GlueF1.SegL}
    {x0 : raw_id} {dt : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd}
    {post : code dtyp}
    (hc : x.top.code = ((IId x0, INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns), md) :: post)
    (hn : 0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat)
    (hok : Equiv.Corr.accessAnnOkD anns = true)
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {wM : Bool} (hM : Equiv.Whole.RelF6.MemF6 μ x.st.1 s.mem wM Ad) {wild : Bool} (hI : Equiv.Whole.RelF6.InvF6 μ ex x cl ρ s.mem wild)
    (hD : ¬ Equiv.Whole.F6.BadDangling F x) (hW : ¬ Equiv.Whole.F6.BadWild F x) (hxa : Equiv.Sim.InstrF3.NotArgv ex e)
    (hC : Equiv.Corr.CorrWith ws q m) (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s)
    (hgn : ∀ g, e = EXP_Ident (ID_Global g) → g ∈ Equiv.Corr.globNamesD q)
    (hg : globals x.st = genv) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLG : LocalsInLogG q x ex) (hCG : GlueF4.ConstGlobals μ q genv s.mem)
    (hE : Equiv.Sim.LocalsLive4.ExcusedRest4 genv μ s.mem (locals x.st)
      ((IId x0, INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns), md)) :
    GlueF4.Bad4 q F x := by
  have hLive := hI.1
  obtain ⟨⟨hLF, -, hHL, hAO, -, ⟨hkpos, hlpos, hLA⟩, -⟩, -, hFK, -, hBS⟩ := hI
  have hhd : Equiv.Whole.RunHypF3.headAccess x =
      some (dt, Equiv.Whole.RunHypF3.accAlign dt anns, Equiv.Ops.ptrT, e) := by
    simp [Equiv.Whole.RunHypF3.headAccess, hc, Equiv.Ops.ptrT]
  have hKA : ∀ aid b r k, μ.ι.blockOf aid = some (b, r) → s.mem.meta? b = some k →
      (k.kind = .global ∨ k.kind = .const) → 0 < k.align :=
    fun _ _ _ _ hb hk _ => hBS.align_pos hb hk
  simp only [Equiv.Sim.LocalsLive4.ExcusedRest4] at hE
  have hglob : ∀ (hA : GlobAddr q μ s.mem x e), GlueF4.Bad4 q F x := fun hA =>
    access_case_glob6W (F := F) (w := false) hhd (by simp) hn hok hM hLF.2.2.2 hlpos hLA hGLog
      hFK hg hCG hA hE
  -- `@g`
  by_cases hgl : Equiv.Sim.LocalsLive4.isGlobalD e = true
  · cases e with
    | EXP_Ident i =>
      cases i with
      | ID_Global g =>
        obtain ⟨g0, hg0, hid, pv, hpv, hGP⟩ := globPtr_of_name hC hGL (hgn g rfl)
        exact hglob (Equiv.Whole.RelF4.globAddr_global hg0 hid (by rw [hg]; exact hpv) hGP hKA)
      | ID_Local _ => simp [Equiv.Sim.LocalsLive4.isGlobalD] at hgl
    | _ => simp [Equiv.Sim.LocalsLive4.isGlobalD] at hgl
  have hng : Equiv.Sim.LocalsLive4.isGlobalD e = false := by simpa using hgl
  have hne : ∀ y, e = EXP_Ident (ID_Local y) → ex ≠ some y := fun y hy hex => hxa y hex hy
  have hP0 : ∀ i (p : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local i) →
      Maps.lookup i (locals x.st) = some (Equiv.Ops.vptr p) → Equiv.Bridge.VPtr.aid? p ≠ none := by
    have ho : ((DTYPE_Base DTYPE_Pointer : dtyp), e) ∈ Equiv.Whole.F6.headAccessOps x := by
      simp [Equiv.Whole.F6.headAccessOps, Equiv.Whole.RunHypF3.headAccess, hc]
    exact fun i p hi hl => Equiv.Whole.RelF6.aidOpd_access hW ho ex i p hi hl (hne i hi)
  have hmem : ∀ addr aid, aid ∈ RelF3.dvAids (Equiv.Ops.vptr (addr, some [aid])) := by
    intro addr aid; simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?]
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
      refine .inl (GlueF4.bad_withLogG ?_)
      obtain ⟨a, ha, hr⟩ := hE
      exact access_case_of_heap6W (F := F) (w := false) hhd hn hok hM hP0 hLF.2.2.2 hHA hlpos hLA
        ⟨a, by rwa [atomVal4_of_not_global hng] at ha, hr⟩
  -- otherwise a logged stack pointer, alive as it is accessed
  have hSA : StackAt μ x s.mem e := by
    intro y addr aid hy hly
    have hl1 := hLF.2.2.1 y _ hly aid (hmem addr aid)
    rcases hl1 with hgc | hh | ⟨le, b, k, hl, hb, hk, hhid, hro, hst, -⟩
    · exact absurd ⟨y, addr, aid, hy, hly, .inl hgc⟩ hns
    · exact absurd ⟨y, addr, aid, hy, hly, .inr hh⟩ hns
    have ho : ((DTYPE_Base DTYPE_Pointer : dtyp), e) ∈ Equiv.Whole.F6.headAccessOps x := by
      simp [Equiv.Whole.F6.headAccessOps, Equiv.Whole.RunHypF3.headAccess, hc]
    have hLP := Equiv.Whole.RelF6.livePtr4_accessW_memF6 hLive hM hD hW ho hy
      (by simpa [Equiv.Ops.vptr] using hly) (hne y hy)
    refine ⟨le, b, k, hl, hb, hk, ?_, hhid, hro, hst⟩
    rcases hLP with ⟨a', aid', b', r', k', hp, hb', hk', -, hal, -⟩ | ⟨a', aid', b', r', k', fam, hp, hb', hk', hh', -⟩ |
        ⟨a', aid', b', r', k', hp, hb', hk', hgk, -⟩ | hp
    · simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at hp
      obtain ⟨rfl, rfl⟩ := hp
      rw [hb] at hb'; simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [hk] at hk'; cases hk'; exact hal
    · simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at hp
      obtain ⟨rfl, rfl⟩ := hp
      rw [hb] at hb'; simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [hk] at hk'; cases hk'; rw [hst] at hh'; cases hh'
    · simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at hp
      obtain ⟨rfl, rfl⟩ := hp
      rw [hb] at hb'; simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [hk] at hk'; cases hk'; rw [hst] at hgk; rcases hgk with h | h <;> cases h
    · simp at hp
  obtain ⟨a, ha, hr⟩ := hE
  exact .inl (GlueF4.bad_withLogG (access_case_of6W (F := F) (w := false) hhd hn hok hM hP0
    hLF.2.2.2 hSA hkpos hlpos hLA ⟨a, by rwa [atomVal4_of_not_global hng] at ha, hr⟩))

end Equiv.Whole.ExcusedF6
