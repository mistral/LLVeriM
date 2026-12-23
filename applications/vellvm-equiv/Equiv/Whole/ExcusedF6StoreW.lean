import Equiv.Whole.ExcusedF6LoadW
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
# Full classes load/store: an excused `store` is `Bad4` at `wild := true`

`ExcusedF6Store.store_excused_bad4` reads `InvF6 … false` and `MemF6 … false`. At the store class's
`CodeStep6 … true` the memory is `MemF6 … true` and the invariant `InvF6 … true`. The three access
leaves read only `MemF6`'s `vab.base` and `inv.heapNotDead`, which do not depend on the lock's
`wild`, and (L0) only at the operand's local, which `¬ F6.BadWild` gives
(`RelF6LiveW.aidOpd_access`). So:

* `store_excused_bad4W`: `ExcusedF6LoadW.load_excused_bad4W` for the `store` head, at a write
  (`w := true`; `ExcusedF6LoadW.access_case_glob6W` reads the head as a store for a `constant`
  global). The three access leaves are `ExcusedF6LoadW`'s `access_case_of6W`,
  `access_case_of_heap6W` and `access_case_glob6W`, which take `MemF6 … wM` for any `wM`.

Duplication: `store_excused_bad4W` is `ExcusedF6Store.store_excused_bad4`'s proof with the access
leaves at `wild`.
-/

namespace Equiv.Whole.ExcusedF6

open Equiv.Whole.RelF3Excused in
/-- **An excused F6 `store` is `Bad4`, at any `wild` and memory form `wM`**
(`ExcusedF6Store.store_excused_bad4` over `InvF6 … wild` and `MemF6 … wM`, with `¬ F6.BadWild`;
`ExcusedF6LoadW.load_excused_bad4W` at a write, `w := true`). -/
theorem store_excused_bad4W {ws : List Equiv.Corr.FnWit} {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab}
    {x : VPos} {μ : MemMap} {genv : rmap dvalue} {m : Module} {s : St} {ρ : Env}
    {ex : Option local_id} {cl : Equiv.Whole.GlueF1.SegL}
    {n : int_ast} {dt : dtyp} {v e : exp dtyp} {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd}
    {post : code dtyp}
    (hc : x.top.code = ((IVoid n, INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) :: post)
    (hn : 0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat)
    (hok : Equiv.Corr.accessAnnOkD anns = true)
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {wM : Bool} (hM : Equiv.Whole.RelF6.MemF6 μ x.st.1 s.mem wM Ad) {wild : Bool} (hI : Equiv.Whole.RelF6.InvF6 μ ex x cl ρ s.mem wild)
    (hD : ¬ Equiv.Whole.F6.BadDangling F x) (hW : ¬ Equiv.Whole.F6.BadWild F x) (hxa : Equiv.Sim.InstrF3.NotArgv ex e)
    (hC : Equiv.Corr.CorrWith ws q m) (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s)
    (hgn : ∀ g, e = EXP_Ident (ID_Global g) → g ∈ Equiv.Corr.globNamesD q)
    (hg : globals x.st = genv) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLG : LocalsInLogG q x ex) (hCG : GlueF4.ConstGlobals μ q genv s.mem)
    (hE : Equiv.Sim.LocalsLive4.ExcusedRest4 genv μ s.mem (locals x.st)
      ((IVoid n, INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md)) :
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
    access_case_glob6W (F := F) (w := true) hhd (fun _ => by simp [GlueF4.headStore, hc, Equiv.Ops.ptrT]) hn hok hM hLF.2.2.2 hlpos hLA hGLog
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
      exact access_case_of_heap6W (F := F) (w := true) hhd hn hok hM hP0 hLF.2.2.2 hHA hlpos hLA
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
    have hLP := Equiv.Whole.RelF6.livePtr4_accessW hLive hM.live hM.owned hD hW ho hy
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
  exact .inl (GlueF4.bad_withLogG (access_case_of6W (F := F) (w := true) hhd hn hok hM hP0
    hLF.2.2.2 hSA hkpos hlpos hLA ⟨a, by rwa [atomVal4_of_not_global hng] at ha, hr⟩))

end Equiv.Whole.ExcusedF6
