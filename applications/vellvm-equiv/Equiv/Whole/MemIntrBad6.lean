import Equiv.Whole.MemIntrF6
import Equiv.Whole.WalkLibF4
import Equiv.Whole.CallStepF6

/-!
# An excused memory-intrinsic access at F6 is `Bad6`

The F6 twins of F4's excused memory-intrinsic glue, for `MemIntrF6.memIntrStep6`'s dispatch:

* `memIntrExcusedI_bad6`: `RelF4Walk.memIntrExcusedI_bad` with `InvF6` for `InvF4`. A
  `CodeSim4.MemIntrExcusedI` at the head is `GlueF4.BadIntrAccess`, so `Bad4 ⊂ Bad6`. The proof is
  F4's. It reads `InvF6`'s `LogMatch` (`hI.1.1.2.2.2`) and `StackLogged` (`hI.1.2.1`), which sit
  where `InvF4` has them. F4's `MemF3` and `GlobalsLive4` premises, which its proof does not read,
  and its `CorrWith` premise, are dropped.
* `excused_memIntr6`: `WalkLibF4.excused_memIntr4` at F6, through `GlueF6Step.excusedV6_of_bad`
  (`Bad4`'s `BadIntrAccess` summand). `HeapLoggedX` comes from `InvF6`'s `HeapLogged`, and
  `GlobalLoggedX` from `InvF6`'s `LogMatch`/`AlignInv`/`FixedKept` with the segment entry's
  `GlobalsLogInv` (`RelF4.globalLoggedX_of`). `ConstBlocksGlobal` comes from `MidBlockF6`'s
  `ConstGlobals` conjunct, as at `WalkLibF4`'s F4 site.
* `opdsInLogG_memIntr6`: `WalkLibF4.opdsInLogG_memIntr` with F6's call check `callOkD5` (its
  arguments are `tatomD5`) for `instrOkD4`. It goes through `atomAids5`, which is
  `RelF4.atomAids4` at `atomD5`. The one new case, a floating-point literal, carries no allocation
  id (`floatLit_aids`). `KeepS.atom5` is `RelF4.KeepS.atom4` at `atomD5` in the same way.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.MemIntrBad6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open LLVM2Lean.IR (Env Module Mem St)
open Equiv.Whole.RunHypF3 (VPos SegAt FTab)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF4 (HeapLoggedX GlobalLoggedX OpdsInLogG ConstBlocksGlobal GlobPtrs LocalsInLogG)
open Equiv.Whole.RelF6 (InvF6)
open Equiv.Whole.GlueF6Step (ExcusedV6)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **An excused memory-intrinsic access at the head is `BadIntrAccess`, F6**
(`RelF4Walk.memIntrExcusedI_bad` with `InvF6`). -/
theorem memIntrExcusedI_bad6 {q : mcfg dtyp} {wild : Bool}
    {F : FTab} {cl : SegL} {x : VPos} {μ : MemMap}
    {genv : rmap dvalue} {s : St} {ρ : Env} {ex : Option local_id}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {post : code dtyp}
    (hc : x.top.code = vi :: post)
    (hI : InvF6 μ ex x cl ρ s.mem wild) (hg : globals x.st = genv)
    (hH : HeapLoggedX μ s.mem x) (hGL : GlobalLoggedX q μ s.mem x) (hOL : OpdsInLogG q x genv vi)
    (hK : ConstBlocksGlobal q μ s.mem genv)
    (hE : Equiv.Sim.CodeSim4.MemIntrExcusedI genv μ s.mem (locals x.st) vi) :
    GlueF4.BadIntrAccess q F x := by
  unfold Equiv.Sim.CodeSim4.MemIntrExcusedI at hE
  split at hE
  · rename_i _ _ _ sn args _ _ _
    obtain ⟨i, a, w, tl, el, lv, lb, av, hi, hmem, h2, hlv, hlb, hpos, hav, hX⟩ := hE
    obtain ⟨addr, aid, b, base, k, rfl, hb, hk, hX⟩ := hX
    refine ⟨i, args.map Prod.fst, a, w, tl, el, lv, lb, Equiv.Ops.vptr (addr, some [aid]), addr, aid,
      ?_, hmem, h2, ?_, hlb, hpos,
      ?_, by simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?], ?_⟩
    · simp [GlueF4.headMemIntr, hc, hi]
    · refine Equiv.Whole.RelF3Excused.evalTo_atom3 ?_
      cases el <;> first
        | exact hlv
        | (simp [Equiv.Sim.InstrF2.atomVal2, atomVal] at hlv; done)
    · intro T O r _ kk
      exact Equiv.Sim.InstrF4Mem.VRun_atom4 r _ _ kk _ _ (by rw [hg]; exact hav)
    · have hn : (((dvalue_base_int_unsigned lb).toInt.toNat : Nat) : Int) =
          (dvalue_base_int_unsigned lb).toInt := Int.toNat_of_nonneg (Int.le_of_lt hpos)
      rcases hX with hX | ⟨hkd, hX⟩ | ⟨hw, hkc⟩
      · exact .inl (by rwa [hn] at hX)
      · obtain ⟨le, hle, hbase, hsz⟩ : ∃ le, GlueF4.logG q x aid = some le ∧ le.base = base ∧
            le.size.toNat = μ.size aid := by
          have hlog : (GlueF4.logG q x aid).isSome = true :=
            hOL a (by simpa [Equiv.Corr.instrOpdsD] using Equiv.Whole.RelF4.mem_of_intrAccesses hmem) _ hav aid
              (by simp [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?])
          have hlogged : ∀ le, x.log aid = some le →
              ∃ le, GlueF4.logG q x aid = some le ∧ le.base = base ∧ le.size.toNat = μ.size aid := by
            intro le hle
            obtain ⟨b', k', hb', -, hsz, -⟩ := hI.1.1.2.2.2 aid le hle
            have hbb := (Prod.mk.inj (Option.some.inj (hb.symm.trans hb'))).2
            exact ⟨le, GlueF4.logExt_logG q x aid le hle, hbb.symm, hsz⟩
          rcases hkd with hkd | ⟨fam, hkd⟩ | hkd | hkd
          · obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 (hI.1.2.1 aid b base k hb hk hkd)
            exact hlogged le hle
          · obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 (hH aid b base k fam hb hk hkd)
            exact hlogged le hle
          · exact hGL aid b base k hb hk (.inl hkd) hlog
          · exact hGL aid b base k hb hk (.inr hkd) hlog
        refine .inr (.inl ⟨le, hle, ?_⟩)
        rw [hbase, hsz]
        exact hX
      · obtain ⟨g, gv, gaddr, hgm, hgc, hgl, hgp⟩ := hK aid b base k hb hk hkc
        exact .inr (.inr ⟨hw, g, gv, gaddr, hgm, hgc, by rw [hg]; exact hgl, hgp⟩)
  · exact hE.elim

/-- **A bad memory-intrinsic access at the head is excused, F6** (`WalkLibF4.excused_memIntr4`
at F6: `Bad4`'s `BadIntrAccess` summand of `Bad6`, at the position itself). -/
theorem excused_memIntr6 {q : mcfg dtyp}
    {F : FTab} {cv : SegV} {cl : SegL} {x : VPos}
    {vi : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} {μ : MemMap} {s : St} {genv : rmap dvalue}
    {ρ : Env} {ex : Option local_id}
    (hS : SegAt F cv x) (hc : x.top.code = vi :: c)
    (hI : InvF6 μ ex x cl ρ s.mem) (hg : globals x.st = genv)
    (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem) (hOL : OpdsInLogG q x genv vi)
    (hCG : GlueF4.ConstGlobals μ q genv s.mem)
    (h : Equiv.Sim.CodeSim4.MemIntrExcusedI genv μ s.mem (locals x.st) vi) :
    ExcusedV6 q F x cv :=
  GlueF6Step.excusedV6_of_bad hS (.inl (.inr (.inr (.inr (.inr (.inl
    (memIntrExcusedI_bad6 hc hI hg
      (fun aid b r k fam hb hk hkind => (hI.1.2.2.1 aid b r k fam hb hk hkind).1)
      (RelF4.globalLoggedX_of hI.1.1.2.2.2 hI.1.2.2.2.2.2.1.2.1 hI.1.2.2.2.2.2.1.2.2 hGLog hI.2.2.1 hg) hOL
      (fun aid b r k hb hk hc => by
        obtain ⟨g, hg, pv, hf, ha, hgc⟩ := hCG aid b r k hb hk hc
        exact ⟨g, _, pv.1, hg, hgc, hf, by simp [Equiv.Whole.RunHypF3.ptrOf, ha]⟩) h)))))))

/-! ## F5 atoms: `KeepS` and the origin of their allocation ids -/

section Atoms5
open Equiv.Whole.RelF4
open Equiv.Whole.RelF3 (dvAids dvPtrs dvAids_nil_of_dvPtrs dvPtrs_int dvPtrs_default)
open Vellvm.Semantics.EOU Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Intrinsics

/-- A floating-point literal's value carries no allocation id. -/
theorem floatLit_aids (dt : dtyp) (f : float_syntax) (v : dvalue)
    (h : denote_float_syntax_as_float dt f = raise_ret v) : dvAids v = [] := by
  unfold denote_float_syntax_as_float at h
  split at h
  · cases hf : Vellvm.Semantics.VellvmFloats.float32_of_float_syntax f <;>
      simp only [hf] at h <;> cases h <;> rfl
  · cases hf : Vellvm.Semantics.VellvmFloats.float_of_float_syntax f <;>
      simp only [hf] at h <;> cases h <;> rfl
  · cases h
  · cases h

open Equiv.Sim.InstrF2 in
mutual
/-- An F5 atom's run keeps the state (`RelF4.KeepS.atom4` at `atomD5`). -/
theorem KeepS.atom5 (ctx : CallE ~> CFGtop) (gl : List global_id) (dt : dtyp) (e : exp dtyp)
    (h : Equiv.Corr.atomD5 gl e = true) : KeepS ctx (denote_exp' (some dt) e) := by
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g => rw [Equiv.Sim.Call.denote_exp'_global]; exact KeepS.gread ctx g
    | ID_Local x => rw [denote_exp'_local]; exact KeepS.lread ctx x
  | EXP_Integer n => rw [denote_exp'_int]; exact KeepS.eou ctx _
  | EXP_Bool b => cases b
                  · rw [denote_exp'_false]; exact KeepS.ret ctx _
                  · rw [denote_exp'_true]; exact KeepS.ret ctx _
  | EXP_Null => rw [Equiv.Sim.InstrF3.denote_exp'_null]; exact KeepS.ret ctx _
  | EXP_Zero_initializer => rw [denote_exp'_zero]; exact KeepS.eou ctx _
  | EXP_Undef => rw [denote_exp'_undef]; exact KeepS.ret ctx _
  | EXP_Poison => rw [denote_exp'_poison]; exact KeepS.ret ctx _
  | EXP_Struct es =>
    rw [denote_exp'_struct]
    exact KeepS.bind (KeepS.atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => KeepS.ret ctx _
  | EXP_Array es =>
    rw [denote_exp'_array]
    exact KeepS.bind (KeepS.atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => KeepS.ret ctx _
  | EXP_Vector es =>
    rw [denote_exp'_vector]
    exact KeepS.bind (KeepS.atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => KeepS.ret ctx _
  | EXP_Cstring es =>
    rw [denote_exp'_cstring]
    exact KeepS.bind (KeepS.atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => KeepS.ret ctx _
  | EXP_Float f => rw [Equiv.Sim.OpdF5.denote_exp'_float]; exact KeepS.eou ctx _
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at h
theorem KeepS.atom5L (ctx : CallE ~> CFGtop) (gl : List global_id) (es : List (dtyp × exp dtyp))
    (h : Equiv.Corr.atomD5L gl es = true) :
    KeepS ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) := by
  match es, h with
  | [], _ => simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]; exact KeepS.ret ctx _
  | (t, e) :: es, h =>
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at h
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact KeepS.bind (KeepS.atom5 ctx gl t e h.1.2) fun _ =>
      KeepS.bind (KeepS.atom5L ctx gl es h.2) fun _ => KeepS.ret ctx _
end

open Equiv.Sim.InstrF2 in
mutual
/-- An allocation id of an F5 atom's value is a mentioned local's or a global's
(`RelF4.atomAids4` at `atomD5`). -/
theorem atomAids5 (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (x : RunHypF3.VPos) (hgp : GlobPtrs q x) (dt : dtyp)
    (e : exp dtyp) (h : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) e = true) (s1 : FusedS) (v : dvalue)
    (hev : TauTo (VRun ctx (denote_exp' (some dt) e) x.st) (Ret (s1, v))) :
    ∀ aid ∈ dvAids v, AidOrig q x (fun y => Equiv.Corr.mentionsD y e) aid := by
  intro aid ha
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g =>
      rw [Equiv.Sim.Call.denote_exp'_global] at hev
      have hg : g ∈ Equiv.Corr.globNamesD q := by
        simpa [Equiv.Corr.atomD5] using h
      exact aidOrig_global hgp hg (vrun_gread_ret hev) _ ha
    | ID_Local y =>
      rw [denote_exp'_local] at hev
      exact .inl ⟨y, v, vrun_lread_ret hev, by simp [Equiv.Corr.mentionsD], ha⟩
  | EXP_Integer n =>
    rw [denote_exp'_int] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    rw [dvAids_nil_of_dvPtrs (by rw [dvPtrs_int _ _ _ hr]; simp)] at ha; cases ha
  | EXP_Bool b =>
    cases b
    · rw [denote_exp'_false] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; simp [dvAids] at ha
    · rw [denote_exp'_true] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; simp [dvAids] at ha
  | EXP_Null =>
    rw [Equiv.Sim.InstrF3.denote_exp'_null] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    rw [dvAids_nil_of_dvPtrs (by intro p hp; simp [dvPtrs] at hp; subst hp; rfl)] at ha; cases ha
  | EXP_Zero_initializer =>
    rw [denote_exp'_zero] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    rw [dvAids_nil_of_dvPtrs (dvPtrs_default _ _ hr)] at ha; cases ha
  | EXP_Undef => rw [denote_exp'_undef] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; rw [dvAids_poison] at ha; cases ha
  | EXP_Poison => rw [denote_exp'_poison] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; rw [dvAids_poison] at ha; cases ha
  | EXP_Struct es =>
    rw [denote_exp'_struct] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    obtain ⟨w, hw, ha⟩ := aid_canon ha
    exact (atomAids5L ctx q x hgp es (by simpa [Equiv.Corr.atomD5] using h) s' vs h1 w hw aid ha).mono
      (fun y hy => by simpa [Equiv.Corr.mentionsD] using hy)
  | EXP_Array es =>
    rw [denote_exp'_array] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    obtain ⟨w, hw, ha⟩ := aid_canon ha
    exact (atomAids5L ctx q x hgp es (by simpa [Equiv.Corr.atomD5] using h) s' vs h1 w hw aid ha).mono
      (fun y hy => by simpa [Equiv.Corr.mentionsD] using hy)
  | EXP_Vector es =>
    rw [denote_exp'_vector] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    obtain ⟨w, hw, ha⟩ := aid_canon ha
    exact (atomAids5L ctx q x hgp es (by simpa [Equiv.Corr.atomD5] using h) s' vs h1 w hw aid ha).mono
      (fun y hy => by simpa [Equiv.Corr.mentionsD] using hy)
  | EXP_Cstring es =>
    rw [denote_exp'_cstring] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    simp only [dvAids] at ha
    obtain ⟨w, hw, ha⟩ := mem_dvAidsL_iff.1 ha
    exact (atomAids5L ctx q x hgp es (by simpa [Equiv.Corr.atomD5] using h) s' vs h1 w hw aid ha).mono
      (fun y hy => by simpa [Equiv.Corr.mentionsD] using hy)
  | EXP_Float f =>
    rw [Equiv.Sim.OpdF5.denote_exp'_float] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    rw [floatLit_aids dt f v hr] at ha; cases ha
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at h
theorem atomAids5L (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (x : RunHypF3.VPos) (hgp : GlobPtrs q x)
    (es : List (dtyp × exp dtyp)) (h : Equiv.Corr.atomD5L (Equiv.Corr.globNamesD q) es = true)
    (s1 : FusedS) (vs : List dvalue)
    (hev : TauTo (VRun ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) x.st)
      (Ret (s1, vs))) :
    ∀ w ∈ vs, ∀ aid ∈ dvAids w, AidOrig q x (fun y => Equiv.Corr.mentionsDL y es) aid := by
  match es, h with
  | [], _ =>
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq] at hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    intro w hw; cases hw
  | (t, e) :: es, h =>
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at h
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq] at hev
    obtain ⟨s', a, h1, h2⟩ := vrun_bind_ret hev
    have hs' := KeepS.atom5 ctx _ t e h.1.2 _ _ _ h1; subst hs'
    obtain ⟨s'', as, h3, h4⟩ := vrun_bind_ret h2
    obtain ⟨rfl, -⟩ := vrun_ret_ret h4
    intro w hw aid ha
    rcases List.mem_cons.1 hw with rfl | hw
    · exact (atomAids5 ctx q x hgp t e h.1.2 _ _ h1 aid ha).mono
        (fun y hy => by simp [Equiv.Corr.mentionsDL, hy])
    · exact (atomAids5L ctx q x hgp es h.2 _ _ h3 w hw aid ha).mono
        (fun y hy => by simp [Equiv.Corr.mentionsDL, hy])
end

end Atoms5

/-- **A memory intrinsic's operands are in `logG`, F6** (`WalkLibF4.opdsInLogG_memIntr` with
`callOkD5`): each argument is an F5 atom (`tatomD5`), so an allocation of its value is a non-`argv`
local's (`atomAids5`; `hxa`), which `LocalsInLogG` puts in `logG`, or a global's `genv` pointer's,
which is `globalLogE`'s. -/
theorem opdsInLogG_memIntr6 (ctx : CallE ~> CFGtop) {q : mcfg dtyp} {x : VPos} {ex : Option local_id}
    {genv : rmap dvalue} {μ : MemMap} {mem : Mem} {names libs : List function_id} {ha : Bool}
    {vi : Equiv.Whole.RunHypF3.VInstrT} (hgp : GlobPtrs q x) (hg : globals x.st = genv)
    (hLG : LocalsInLogG q x ex)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y vi.1.2 = false)
    (hF : Equiv.Corr.callOkD5 names libs (Equiv.Corr.globNamesD q) ha vi.1.1 vi.1.2 = true)
    (h : Equiv.Sim.CodeSim4.MemIntrExcusedI genv μ mem (locals x.st) vi) :
    OpdsInLogG q x genv vi := by
  unfold Equiv.Sim.CodeSim4.MemIntrExcusedI at h
  split at h
  · rename_i args _ _ _
    intro a hmem av hav aid haid
    simp only [Equiv.Corr.instrOpdsD, List.mem_map] at hmem
    obtain ⟨⟨⟨t, e⟩, pa⟩, hp, rfl⟩ := hmem
    have hA : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) e = true := by
      simp only [Equiv.Corr.callOkD5, Bool.and_eq_true, List.all_eq_true] at hF
      have := hF.1.1.1.1.1.2 _ hp
      simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at this
      exact this.1.2
    rw [← hg] at hav
    have hev := Equiv.Sim.InstrF4Mem.VRun_atom4 (VRunner ctx dvalue) (some t) e Ret x.st av hav
    simp only [VRunner, ITree.bind_ret_r, VRun_ret] at hev
    rcases atomAids5 ctx q x hgp t e hA x.st av hev aid haid with ⟨y, u, hl, hm, hu⟩ | hgl
    · refine hLG y u hl (fun he => ?_) aid hu
      have := hxa y he
      simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at this
      have := this.2 _ hp
      simp_all
    · simp only [GlueF4.logG]
      cases hx : x.log aid <;> simp [hgl]
  · exact h.elim

end Equiv.Whole.MemIntrBad6
