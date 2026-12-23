import Equiv.Whole.ArgvSealedF6Entry6
import Equiv.Whole.EntryF6PtrInit

/-!
# `MemInLogG6Stmt`

`EntryF6Ptr.MemInLogG6Stmt` (the globals' log is closed at F6's entry) for every `InF6` program
with a correspondence. At the entry the alloca log is empty, so `logG q x aid` is defined exactly when
`aid` is the allocation id of a global's pointer in Vellvm's global environment (`GlobAid`,
`logG_isSome_iff`). The F4 proof (`EntryConjF4.memInLogG_entry_main0L`/`_argcL`) shows a global's
bytes carry no id at all, from `side_L`'s `NoFrag`; at F6 a pointer global (`@p = global ptr @g`)
holds `@g`'s id. This file proves the weaker closure the statement asks for, on Vellvm's side only
(the LLVM2Lean run premises are not needed):

* `ownCleanG_entry`: at every `VPre (lower p) s0`, every byte not owned by `argv` carries only
  `GlobAid` ids. The run is `ArgvSealedF6.entrySealed_of_F6`'s (`build_env_split6`): `argv`'s bytes,
  poison allocations, then stores of initialisers whose deep ids are `GlobAid` (`atomDeepG6`:
  `atomDeep6` with its `genv` premise restricted to the globals, since an F5 atom names only
  globals, `atomD5`'s `gl.contains`);
* a `GlobAid` id is not `argv`'s (`EntrySealed`'s clause 3), so `memClosedG_entry`: every byte
  owned by a `GlobAid` id carries only `GlobAid` ids;
* `memInLogG_main0`: `@main`'s varargs block is fresh (its id is above the counter, so not a
  global's) and its store writes only that block; `memInLogG_argc`: the memory is `s0`'s;
* `memInLogG6`: `MemInLogG6Stmt`.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.EntryF6PtrMemLog

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Global
open Equiv.Corr (CorrP lower)
open Equiv.Fragment (InF6)
open Equiv.Bridge Equiv.Ops Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitF4
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Whole.RelF6 (ArgvAid)
open Equiv.Whole.AidsDeep (dvAidsDeep)
open Equiv.Whole.EntryF6Defs (GlobInitPtr6 GInit6 iniOf6)
open Equiv.Whole.EntryF6PtrLeaves (topRet_ret_inv topRet_bind_inv topRet_eou_inv topRet_gread_inv
  topRet_lread_none lookup_empty_none)
open Equiv.Whole.ArgvSealedF6 (OwnCleanS IniCleanS ownCleanS_a4 ownCleanS_allocStacks
  iniCleanS_of_deep ownCleanS_stores EntrySealed entrySealed_of_F6 int_lit_deep float_lit_deep null_deep)
open Vellvm.Semantics.MemoryBytes (memory_byte poison_memory_byte)

set_option autoImplicit false

/-! ## The globals' ids -/

/-- `k` is the allocation id of a global of `q` in `genv`. -/
def GlobAid (q : mcfg dtyp) (genv : global_env) (k : N) : Prop :=
  ∃ g ∈ q.m_globals, ∃ addr, Maps.lookup g.g_ident genv = some (vptr (addr, some [k]))

/-- A value with a pointer and an id is that pointer. -/
theorem ptrOf_eq {gv : dvalue} {addr : Z} {aid : N} (h : Equiv.Whole.RunHypF3.ptrOf gv = some (addr, aid)) :
    gv = vptr (addr, some [aid]) := by
  match gv, h with
  | DVALUE_Base (DVALUE_Pointer (a, some [k])), h =>
    simp only [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | DVALUE_Base (DVALUE_Pointer (a, none)), h => simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?] at h
  | DVALUE_Base (DVALUE_Pointer (a, some [])), h => simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?] at h
  | DVALUE_Base (DVALUE_Pointer (a, some (_ :: _ :: _))), h =>
    simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?] at h

/-- With an empty alloca log, `logG` is defined exactly at the globals' ids. -/
theorem logG_isSome_iff {q : mcfg dtyp} {x : Equiv.Whole.RunHypF3.VPos} (hlog : ∀ aid, x.log aid = none)
    (aid : N) : (Equiv.Whole.GlueF4.logG q x aid).isSome = true ↔ GlobAid q x.st.2.2 aid := by
  simp only [Equiv.Whole.GlueF4.logG, hlog, Option.none_or, Equiv.Whole.GlueF4.globalLogE,
    List.findSome?_isSome_iff]
  constructor
  · rintro ⟨g, hg, hs⟩
    refine ⟨g, hg, ?_⟩
    split at hs
    · rename_i gv hgv
      split at hs
      · rename_i addr aid' hp
        split at hs
        · rename_i he
          subst he
          exact ⟨addr, hgv.trans (congrArg some (ptrOf_eq hp))⟩
        · cases hs
      · cases hs
    · cases hs
  · rintro ⟨g, hg, addr, hl⟩
    refine ⟨g, hg, ?_⟩
    simp only [Equiv.Sim.VInstr.globals] at hl ⊢
    rw [hl]
    simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?]

/-- **`MemInLogG` from the globals' ids**: with an empty alloca log, it holds if every byte owned by
a global's id carries only globals' ids. -/
theorem memInLogG_of {q : mcfg dtyp} {x : Equiv.Whole.RunHypF3.VPos} (hlog : ∀ aid, x.log aid = none)
    (hM : ∀ z mb w, read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory z = some (mb, some w) →
      GlobAid q x.st.2.2 w → ∀ k ∈ Equiv.Whole.GlueF4.mbAids mb, GlobAid q x.st.2.2 k) :
    Equiv.Whole.GlueF4.MemInLogG q x := by
  intro a mb aid0 hr hl aid ha
  exact (logG_isSome_iff hlog aid).2 (hM a mb aid0 hr ((logG_isSome_iff hlog aid0).1 hl) aid ha)

/-! ## The deep ids of an F5 atom's value, over the globals only -/

mutual
/-- **`ArgvSealedF6.atomDeep6`, with `genv`'s premise only at the globals**: an F5 atom names only
globals (`atomD5`'s `gl.contains`), so only their values matter. -/
theorem atomDeepG6 {S : N → Prop} {gl : List global_id} {genv : global_env}
    (hglob : ∀ h, gl.contains h = true → ∀ v, Maps.lookup h genv = some v → ∀ k ∈ dvAidsDeep v, S k)
    (dt : dtyp) (e : exp dtyp) (ha : Equiv.Corr.atomD5 gl e = true) (s s' : FusedS) (v : dvalue)
    (hl : ∀ x, Maps.lookup x s.2.1.1.stack_vars = none) (hs : s.2.2 = genv)
    (hev : TopRet (Vellvm.Semantics.Denotation.denote_exp (some dt) e) s s' v) :
    s' = s ∧ ∀ k ∈ dvAidsDeep v, S k := by
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g =>
      simp only [Vellvm.Semantics.Denotation.denote_exp, Vellvm.Semantics.Denotation.lookup_id] at hev
      obtain ⟨rfl, hlk⟩ := topRet_gread_inv hev
      exact ⟨rfl, hglob g (by simpa [Equiv.Corr.atomD5] using ha) v (hs ▸ hlk)⟩
    | ID_Local x =>
      simp only [Vellvm.Semantics.Denotation.denote_exp, Vellvm.Semantics.Denotation.lookup_id] at hev
      exact (topRet_lread_none hev (hl x)).elim
  | EXP_Integer n =>
    simp only [Vellvm.Semantics.Denotation.denote_exp] at hev
    obtain ⟨hr, rfl⟩ := topRet_eou_inv hev
    exact ⟨rfl, by rw [int_lit_deep _ _ _ hr]; simp⟩
  | EXP_Float f =>
    simp only [Vellvm.Semantics.Denotation.denote_exp] at hev
    obtain ⟨hr, rfl⟩ := topRet_eou_inv hev
    exact ⟨rfl, by rw [float_lit_deep _ _ _ hr]; simp⟩
  | EXP_Bool b =>
    cases b <;> simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq] at hev <;>
      obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev <;> exact ⟨rfl, by simp [dvAidsDeep]⟩
  | EXP_Null =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, by rw [null_deep]; simp⟩
  | EXP_Zero_initializer =>
    simp only [Vellvm.Semantics.Denotation.denote_exp] at hev
    obtain ⟨hr, rfl⟩ := topRet_eou_inv hev
    exact ⟨rfl, by rw [Equiv.Whole.AidsDeep.deep_default _ _ hr]; simp⟩
  | EXP_Undef =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, by rw [Equiv.Whole.AidsDeep.deep_poison]; simp⟩
  | EXP_Poison =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, by rw [Equiv.Whole.AidsDeep.deep_poison]; simp⟩
  | EXP_Struct es =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomDeepG6L hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    refine ⟨rfl, fun k hk => ?_⟩
    obtain ⟨w, hw, hk⟩ := Equiv.Whole.AidsDeep.deep_canon hk
    exact hvs w hw k hk
  | EXP_Array es =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomDeepG6L hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    refine ⟨rfl, fun k hk => ?_⟩
    obtain ⟨w, hw, hk⟩ := Equiv.Whole.AidsDeep.deep_canon hk
    exact hvs w hw k hk
  | EXP_Vector es =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomDeepG6L hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    refine ⟨rfl, fun k hk => ?_⟩
    obtain ⟨w, hw, hk⟩ := Equiv.Whole.AidsDeep.deep_canon hk
    exact hvs w hw k hk
  | EXP_Cstring es =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomDeepG6L hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    refine ⟨rfl, fun k hk => ?_⟩
    simp only [dvAidsDeep] at hk
    obtain ⟨w, hw, hk⟩ := Equiv.Whole.AidsDeep.mem_dvAidsDeepL_iff.1 hk
    exact hvs w hw k hk
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at ha
/-- `atomDeepG6` over a list. -/
theorem atomDeepG6L {S : N → Prop} {gl : List global_id} {genv : global_env}
    (hglob : ∀ h, gl.contains h = true → ∀ v, Maps.lookup h genv = some v → ∀ k ∈ dvAidsDeep v, S k)
    (es : List (dtyp × exp dtyp)) (ha : Equiv.Corr.atomD5L gl es = true) (s s' : FusedS) (vs : List dvalue)
    (hl : ∀ x, Maps.lookup x s.2.1.1.stack_vars = none) (hs : s.2.2 = genv)
    (hev : TopRet (Vellvm.Utils.ListUtil.map_monad
      (fun te => Vellvm.Semantics.Denotation.denote_exp (some te.1) te.2) es) s s' vs) :
    s' = s ∧ ∀ v ∈ vs, ∀ k ∈ dvAidsDeep v, S k := by
  match es, ha with
  | [], _ =>
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, by simp⟩
  | (t, e) :: es, ha =>
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at ha
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq] at hev
    obtain ⟨s1, a, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, ha1⟩ := atomDeepG6 hglob t e ha.1.2 s s1 a hl hs h1
    obtain ⟨s2, as, h3, h4⟩ := topRet_bind_inv h2
    obtain ⟨rfl, has⟩ := atomDeepG6L hglob es ha.2 s1 s2 as hl hs h3
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h4
    refine ⟨rfl, fun w hw => ?_⟩
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ha1
    · exact has w hw
end

/-! ## The entry memory -/

/-- **Bytes not owned by `argv` carry only globals' ids** at every `VPre` state of an `InF6` program
(`entrySealed_of_F6`'s run, at `S := GlobAid`). -/
theorem ownCleanG_entry {p : Equiv.Fragment.Prog} (hp : InF6 p) (hgi : GlobInitPtr6 (lower p))
    {s0 : FusedS} (hV : VPre (lower p) s0) : OwnCleanS (GlobAid (lower p) s0.2.2) (memV s0.1) := by
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1' h1
  have hok := Equiv.Whole.EntryF6PtrLow.globalOkD6 p hp
  obtain ⟨sA, ys, ws, s', hr, hva, -, -, hvs, hst, -, -, -, hGB, hgi6⟩ :=
    Equiv.Whole.EntryF6PtrA.build_env_split6 (lower p) (Equiv.Whole.BaFX.mcfg_ba_F6 p hp) s1'
      (Equiv.Whole.EntryF6.nodup_of_F6 hp) (Equiv.Whole.EntryF6PtrLeaves.alias_of_F6 hp)
      (fun g hg => Equiv.Whole.EntryF6PtrA.dtyp_eqb_void_of_memTyD6 (hok g hg).2) hgi hA
  obtain ⟨rfl, -⟩ := TopRet_det hr h2
  have hspec := VAllocs.spec hva
  -- a global's value is its pointer, whose one id is a global's
  have hG : ∀ h, ((lower p).m_globals.map (·.g_ident)).contains h = true →
      ∀ v, Maps.lookup h s'.2.2 = some v → ∀ k ∈ dvAidsDeep v, GlobAid (lower p) s'.2.2 k := by
    intro h hh v hv k hk
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 hh)
    obtain ⟨addr, aid, hl⟩ := hGB g hg
    have e : v = vptr (addr, some [aid]) := Option.some.inj (hv.symm.trans hl)
    subst e
    have e : k = aid := by simpa [dvAidsDeep, VPtr.aid?] using hk
    subst e
    exact ⟨g, hg, addr, hl⟩
  have hOA : OwnCleanS (GlobAid (lower p) s'.2.2) (memV sA.1) := by
    have e : memV sA.1 = memV (Equiv.Bridge.VState.allocStacks s1'.1 ys) :=
      congrArg Memory_stack_memory hspec.2.2.2.2.2
    rw [e]; exact ownCleanS_allocStacks _ ys _ (h4 ▸ ownCleanS_a4 _)
  have hws : ∀ w ∈ ws, IniCleanS (GlobAid (lower p) s'.2.2) w := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hi' : i < (lower p).m_globals.length := hst.1 ▸ hi
    have hg := List.getElem_mem hi'
    obtain ⟨-, -, e3⟩ := hst.2 _ (mem_zip_getElem _ _ i hi' hi)
    refine iniCleanS_of_deep ?_
    rw [e3]
    obtain ⟨e, he, hrun, -, -⟩ := hgi6 _ hg
    let s : FusedS := (s'.1, ((Build_stack_frame Maps.empty none none, []), s'.2.2))
    exact (atomDeepG6 hG _ e ((hok _ hg).1 e he) s s _ (fun x => lookup_empty_none x) rfl
      (hrun s rfl)).2
  exact ownCleanS_stores hvs hws hOA
/-- A global's id is not `argv`'s and is at most the counter (`EntrySealed`'s clause 3). -/
theorem globAid_low {q : mcfg dtyp} {s0 : FusedS} (hS : EntrySealed s0) {k : N}
    (hk : GlobAid q s0.2.2 k) : ¬ ArgvAid k ∧ k.toNat ≤ s0.1.state_provenance.toNat := by
  obtain ⟨g, -, addr, hl⟩ := hk
  exact hS.2.2 _ _ hl k (by simp [dvAidsDeep, VPtr.aid?])

/-- **The globals' bytes carry only globals' ids** at every `VPre` state of an `InF6` program. -/
theorem memClosedG_entry {p : Equiv.Fragment.Prog} (hp : InF6 p) (hgi : GlobInitPtr6 (lower p))
    {s0 : FusedS} (hV : VPre (lower p) s0) :
    ∀ z mb w, read_byte_raw_mem (memV s0.1) z = some (mb, some w) → GlobAid (lower p) s0.2.2 w →
      ∀ k ∈ Equiv.Whole.GlueF4.mbAids mb, GlobAid (lower p) s0.2.2 k := by
  intro z mb w hz hw k hk
  obtain ⟨w', hw', hcl⟩ := ownCleanG_entry hp hgi hV z _ hz
  cases hw'
  exact hcl (globAid_low (entrySealed_of_F6 hp hgi hV) hw).1 k hk

/-! ## The two entry positions -/

/-- **`MemInLogG` at `i32 @main(i32, ptr)`'s entry**: the position's memory and globals are `s0`'s. -/
theorem memInLogG_argc {p : Equiv.Fragment.Prog} (hp : InF6 p) (hgi : GlobInitPtr6 (lower p))
    {s0 : FusedS} (hV : VPre (lower p) s0) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (pv : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    Equiv.Whole.GlueF4.MemInLogG (lower p) (Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pv) :=
  memInLogG_of (fun _ => rfl) (fun z mb w hz => memClosedG_entry hp hgi hV z mb w hz)

/-- **`MemInLogG` at `i32 @main()`'s entry**: `@main`'s varargs block is fresh, so its id is above
the counter and not a global's; its store writes only that block, so every other byte is `s0`'s. -/
theorem memInLogG_main0 {p : Equiv.Fragment.Prog} (hp : InF6 p) (hgi : GlobInitPtr6 (lower p))
    {s0 : FusedS} (hV : VPre (lower p) s0) {σ1 σ2 : state} {va : Vellvm.Semantics.Interfaces.Pointer.ptr}
    (hA : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Alloca Equiv.Sim.VInstr.mainVaT 1 none))
      (mkState (Equiv.Sim.VInstr.pushMS s0.1.state_memory_stack) s0.1.state_provenance) =
        Ret (σ1, DVALUE_Base (DVALUE_Pointer va)))
    (hS : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Store Equiv.Sim.VInstr.mainVaT (DVALUE_Base (DVALUE_Pointer va))
        (canonicalize_agg Equiv.Sim.VInstr.mainVaT
          (List.map Prod.snd (Equiv.Sim.VInstr.mainArgs (Z.ofInt 8, some [N.ofNat 1])))))) σ1 =
        Ret (σ2, ()))
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) :
    Equiv.Whole.GlueF4.MemInLogG (lower p) (Equiv.Whole.GlueF3.mainPos0 df b0 s0 σ2 va) := by
  have hES := entrySealed_of_F6 hp hgi hV
  have hM0 := memClosedG_entry hp hgi hV
  refine memInLogG_of (fun _ => rfl) ?_
  change ∀ z mb w, read_byte_raw_mem (memV σ2) z = some (mb, some w) → GlobAid (lower p) s0.2.2 w →
    ∀ k ∈ Equiv.Whole.GlueF4.mbAids mb, GlobAid (lower p) s0.2.2 k
  have hA' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ rfl, Equiv.Ops.AllocaAux.bytes_eq] at hA'
  injection hA' with hA'
  injection hA' with hσ1 hva
  injection hva with hva
  injection hva with hva
  subst hva
  generalize hpv : Vellvm.Semantics.Interfaces.Provenance.next_provenance s0.1.state_provenance = aid at *
  have hlt : s0.1.state_provenance.toNat < aid.toNat := by
    rw [← hpv]; exact Equiv.Ops.next_provenance_toNat_gt _
  obtain ⟨wb, hw⟩ := Equiv.Ops.runMemE_store_write σ1 _ _ aid _
    (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS)
  have hpres := Equiv.Ops.MemInvInitF4.write_bytes_pres σ1 _ aid wb hw
  clear hA hS hw
  generalize Vellvm.Semantics.Handlers.next_key_with_alignment _ _ = adr at *
  generalize hby : List.replicate _ _ = bytes at hσ1
  subst hby hσ1
  intro z mb w hz hgw k hk
  have hwl := (globAid_low hES hgw).2
  have hwa : w ≠ aid := fun h => by subst h; omega
  have hm := (hpres z).1
  rw [hz] at hm
  rcases Equiv.Ops.read_allocStack_poison
      { state_memory_stack := Equiv.Sim.VInstr.pushMS s0.1.state_memory_stack, state_provenance := aid }
      (aid, adr, _) z with ⟨-, e⟩ | ⟨-, e⟩
  · rw [e] at hm
    simp only [Option.map_some, Option.some.injEq] at hm
    exact absurd (Option.some.inj hm) hwa
  · rw [e] at hm
    change Option.map Prod.snd (some (mb, some w)) = Option.map Prod.snd (read_byte_raw_mem (memV s0.1) z) at hm
    cases h0 : read_byte_raw_mem (memV s0.1) z with
    | none => rw [h0] at hm; cases hm
    | some b =>
      obtain ⟨mb0, o0⟩ := b
      rw [h0] at hm
      simp only [Option.map_some, Option.some.injEq] at hm
      subst hm
      have e2 := ((hpres z).2 w ((congrArg (Option.map Prod.snd) e).trans (by
          change Option.map Prod.snd (read_byte_raw_mem (memV s0.1) z) = _; rw [h0]; rfl))
        hwa).trans e
      rw [hz] at e2
      change _ = read_byte_raw_mem (memV s0.1) z at e2
      rw [h0] at e2
      simp only [Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨rfl, -⟩ := e2
      exact hM0 z mb w h0 hgw k hk

/-! ## `MemInLogG6Stmt` -/

/-- **`EntryF6Ptr.MemInLogG6Stmt`**: the globals' log is closed at F6's entry, for every `InF6`
program with a correspondence. The LLVM2Lean run premises are not needed. -/
theorem memInLogG6 : Equiv.Whole.EntryF6Ptr.MemInLogG6Stmt := by
  intro p m hp hc s0 hV
  have hgi := Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc
  exact ⟨fun _ _ _ σ1 σ2 va hA hS df b0 => memInLogG_main0 hp hgi hV hA hS df b0,
    fun _ _ _ _ _ df b0 pv => memInLogG_argc hp hgi hV df b0 pv⟩

end Equiv.Whole.EntryF6PtrMemLog

