import Equiv.Ops.InitModuleNoOom
import Equiv.Ops.MemInvInitF4N
import Equiv.Ops.MemInvInitF4Mod
import Equiv.Corr.FragmentF4Low

/-!
# LLVM2Lean's set-up returns on F4

`InitModuleNoOom`'s `initModule_ret`/`mainSetupL_ret` at an F4 pair: `InF4 p`, `CorrP p m` and
`InF4D (lower p)` (whose globals clause bounds `lowBoundD` below `2^21`) give their premises.
* plain globals and initialisers: `GlobalRel` and `MemInvInitF4.global_init`;
* the bytes: `allocSize ≤ 2·storeSize` (`LiveBound`), `storeSize = SS g_typ` (`LayEq`), and
  `lowBound ≥ 21 + Σ (align + SS)`, so the globals take at most `2·(lowBound − 21) < 2^22 − 42`
  bytes and `argv`'s 21 bytes (`"todo"`) still fit in `PlaceOk.B = 2^22`;
* the alignments: F4's globals carry no `align` (`globalAnnOk`), so the block is aligned at
  `globalAlign ≤ max 16 (max 8 abiAlign)`, and `abiAlign` is Vellvm's preferred alignment, a summand
  of `lowBound`.
-/

namespace Equiv.Ops.InitModuleNoOomF4

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L Equiv.Ops.PlaceOk Equiv.Ops.InitModuleNoOom
open Equiv.Ops.MemInvInitF4

theorem prefAlign_le : (t : Ty) → t.prefAlign ≤ max 8 t.abiAlign
  | .arr n e => by
    have h := prefAlign_le e
    have : (Ty.arr n e).abiAlign = e.abiAlign := rfl
    simp only [Ty.prefAlign, this]; exact h
  | .struct p fs => by simp [Ty.prefAlign]
  | .void | .int _ | .byte _ | .fp _ | .ptr _ | .vec _ _ => by
    simp only [Ty.prefAlign]; exact Nat.le_max_right _ _

/-- A global of `ModF4`'s: its LLVM2Lean type is `Good` at its Vellvm type. -/
theorem good_of_rel {q : mcfg dtyp} {m : Module} (hM : ModF4 q m) {g : global dtyp} {gl : Global}
    (hg : g ∈ q.m_globals) (hr : Equiv.Corr.GlobalRel m g gl) :
    Equiv.Ops.LayoutMemTy.Good g.g_typ gl.ty := by
  obtain ⟨t, ht⟩ : ∃ t, Equiv.Ops.LayoutMemTy.Good g.g_typ t := by
    rcases hM.ok g hg with h | h
    · exact Equiv.Ops.LayoutMemTy.good _ h.2
    · exact Equiv.Ops.GInitF5.good_of_memTyD5 _ h.2
  have : t = gl.ty := Equiv.Bridge.TyRel.unique (Equiv.Bridge.toTy?_eq_some_iff.mp ht.1) hr.2.1
  subst this; exact ht

/-- **The globals' bytes**: twice the Vellvm costs bound LLVM2Lean's block sizes, and each
alignment is within one cost. -/
theorem gsum_le {m : Module} : ∀ {gs : List (global dtyp)} {gls : List Global},
    Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) gs gls →
    (∀ g ∈ gs, ∃ gl, Equiv.Corr.GlobalRel m g gl ∧ Equiv.Ops.LayoutMemTy.Good g.g_typ gl.ty) →
    gsum gls ≤ 2 * (gs.map gcost).sum
  | _, _, .nil, _ => by simp [gsum]
  | g :: gs, gl :: gls, .cons hr hrs, hG => by
    have ih := gsum_le hrs fun g' hg' => hG g' (List.mem_cons_of_mem _ hg')
    obtain ⟨gl', hr', hgd⟩ := hG g List.mem_cons_self
    have : gl'.ty = gl.ty := Equiv.Bridge.TyRel.unique hr'.2.1 hr.2.1
    rw [this] at hgd
    have h1 := Equiv.Ops.LiveBound.allocSize_le_two_mul_storeSize gl.ty
    have h2 : gl.ty.storeSize = MainEntryF4.SS g.g_typ := hgd.2.1.1.symm
    have h3 : MainEntryF4.SS g.g_typ ≤ gcost g := Nat.le_add_left _ _
    rw [gsum_cons]; simp only [List.map_cons, List.sum_cons]; omega

end Equiv.Ops.InitModuleNoOomF4

namespace Equiv.Ops.InitModuleNoOomF4
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes LLVM2Lean.IR Equiv.Ops.MemInvInitF4
open Vellvm.Syntax.CFG LLVM2Lean FVM Equiv.Sim.L Equiv.Ops.PlaceOk Equiv.Ops.InitModuleNoOom

theorem find_align_none : ∀ (as : List (annotation typ)), as.all Equiv.FragX.globalAnnOk = true →
    ∀ f : typ → dtyp, Vellvm.Utils.ListUtil.find_option ann_align
      (as.map (Vellvm.Syntax.Traversal.tfmap (T := annotation) f)) = none
  | [], _, _ => rfl
  | a :: as, h, f => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ha, hs⟩ := h
    have ih := find_align_none as hs f
    simp only [List.map_cons, Vellvm.Utils.ListUtil.find_option]
    cases a <;> simp only [Equiv.FragX.globalAnnOk] at ha <;> first
      | (exact absurd ha (by decide))
      | exact ih

/-- **F4's globals have no `align` annotation** (`globalOk`'s `globalAnnOk`). -/
theorem noAlign_of_inF4 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF4 p) :
    ∀ g ∈ (Equiv.Corr.lower p).m_globals,
      Vellvm.Utils.ListUtil.find_option ann_align g.g_annotations = none := by
  have hp' := hp
  unfold Equiv.Fragment.InF4 Equiv.FragX.f4? Equiv.FragX.f4fr? Equiv.FragX.fxfr? at hp'
  simp only [Bool.and_eq_true, List.all_eq_true] at hp'
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, -⟩, -⟩, -⟩ := hp'
  intro g hg
  rw [Whole.BaFX.lower_globals'] at hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  have hok := htle _ (Whole.BaFX.mem_globals hg0)
  simp only [Equiv.FragX.tleX, Equiv.Fragment.tleOk, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, Nat.le_refl, true_and] at hok
  simp only [Equiv.FragX.globalOk, Bool.and_eq_true] at hok
  obtain ⟨-, hann⟩ := hok
  exact find_align_none _ hann _


theorem gcost_le_sum {g : global dtyp} : ∀ {l : List (global dtyp)}, g ∈ l →
    gcost g ≤ (l.map gcost).sum
  | _ :: _, .head _ => by simp
  | _ :: _, .tail _ h => by have := gcost_le_sum h; simp; omega

/-- The premises of `initModule_ret`/`mainSetupL_ret` from `ModF4`, no `align` annotation and
`globalsSmallD`. -/
theorem premises {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hna : ∀ g ∈ q.m_globals, Vellvm.Utils.ListUtil.find_option ann_align g.g_annotations = none)
    (hs : Equiv.Corr.globalsSmallD q = true) :
    (∀ g ∈ m.globals.toList, g.kind = .plain) ∧
    (∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (haveI : Who := Who.main; (Const.eval c : M Val)) = pure v ∧ g.ty.storable = true ∧
        g.ty.admits v = true) ∧
    (∀ g ∈ m.globals.toList, g.blockAlign ≤ Equiv.Ops.PlaceOk.B) ∧
    gsum m.globals.toList + 44 ≤ Equiv.Ops.PlaceOk.B := by
  have hlen := forall2_length hM.globals
  -- the bound
  have hlow : q.m_globals ≠ [] → lowBound q < 2 ^ 21 := fun hne => by
    rw [← Equiv.Corr.lowBoundD_eq]; exact Equiv.Corr.globalsSmallD_bound hs hne
  have hgc : ∀ g ∈ q.m_globals, q.m_globals ≠ [] → gcost g + 21 ≤ lowBound q := fun g hg _ => by
    unfold lowBound
    have := gcost_le_sum hg
    omega
  have hG : ∀ g ∈ q.m_globals, ∃ gl, Equiv.Corr.GlobalRel m g gl ∧
      Equiv.Ops.LayoutMemTy.Good g.g_typ gl.ty := fun g hg => by
    obtain ⟨gl, -, hr⟩ := forall2_exists_right hM.globals hg
    exact ⟨gl, hr, good_of_rel hM hg hr⟩
  have hsum := gsum_le hM.globals hG
  -- a global of `m` and its Vellvm twin
  have twin : ∀ gl ∈ m.globals.toList, ∃ j g, q.m_globals[j]? = some g ∧
      m.globals.toList[j]? = some gl ∧ Equiv.Corr.GlobalRel m g gl := fun gl hgl => by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hgl
    have hlt : j < q.m_globals.length := by
      have := (List.getElem?_eq_some_iff.1 hj).1; omega
    exact ⟨j, q.m_globals[j], List.getElem?_eq_getElem hlt, hj,
      forall2_getElem? hM.globals (List.getElem?_eq_getElem hlt) hj⟩
  refine ⟨fun gl hgl => ?_, fun gl hgl c hc => ?_, fun gl hgl => ?_, ?_⟩
  · obtain ⟨j, g, -, -, hr⟩ := twin gl hgl
    exact hr.2.2.2.2.2.2.2.2.2.2.1
  · obtain ⟨j, g, hg, hgl', -⟩ := twin gl hgl
    obtain ⟨c', w, hc', hev, -, hgood, had⟩ := global_init hM ⟨fun _ => none⟩ hg hgl'
    rw [hc] at hc'; cases hc'
    exact ⟨w, hev, hgood.2.2.2.2, had⟩
  · obtain ⟨j, g, hg, -, hr⟩ := twin gl hgl
    have hgm : g ∈ q.m_globals := List.mem_of_getElem? hg
    have hgd := good_of_rel hM hgm hr
    obtain ⟨-, -, -, -, -, ⟨e, c, -, hci, -⟩, -, hal, -, -, -, -, hodr⟩ := hr
    rw [hna g hgm] at hal
    have hab : gl.ty.abiAlign ≤ gcost g := by
      rw [← hgd.2.1.2]; exact Nat.le_add_right _ _
    have hne : q.m_globals ≠ [] := List.ne_nil_of_mem hgm
    have h1 := hlow hne
    have h2 := hgc g hgm hne
    have h3 := prefAlign_le gl.ty
    unfold Global.blockAlign Ty.globalAlign
    simp only [hal, hci, Option.isSome_some, hodr, Bool.not_false, Bool.and_true, ↓reduceIte]
    unfold Equiv.Ops.PlaceOk.B
    split <;> omega
  · by_cases hne : q.m_globals = []
    · have : m.globals.toList = [] := by
        rw [← List.length_eq_zero_iff, ← hlen, hne]; rfl
      rw [this]; unfold Equiv.Ops.PlaceOk.B; simp [gsum]
    · have h1 := hlow hne
      have : 21 + (q.m_globals.map gcost).sum ≤ lowBound q := by unfold lowBound; omega
      unfold Equiv.Ops.PlaceOk.B; omega


/-- `initModule` returns on a module related by `ModF4` to an F4 program's lowering (no `align`
annotation on its globals and `globalsSmallD`). -/
theorem initModule_ret_F4 {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hna : ∀ g ∈ q.m_globals, Vellvm.Utils.ListUtil.find_option ann_align g.g_annotations = none)
    (hs : Equiv.Corr.globalsSmallD q = true) (o : Orc) :
    ∃ s1, (haveI : Who := Who.main; (initModule m : M Unit).run o { mem := Mem.empty }) =
      .ret [] (.ok (), s1) := by
  obtain ⟨hpl, hI, hal, hB⟩ := premises hM hna hs
  exact initModule_ret hM.noKernel hpl hI hal (by omega) o

/-- `mainSetupL` returns the call `f(1, argv)` on such a module, for a file name of at most 27
bytes (`"todo"` has 4). -/
theorem mainSetupL_ret_F4 {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hna : ∀ g ∈ q.m_globals, Vellvm.Utils.ListUtil.find_option ann_align g.g_annotations = none)
    (hs : Equiv.Corr.globalsSmallD q = true) (f : FnId) (file : String)
    (hf : file.toUTF8.toList.length ≤ 27) (o : Orc) :
    ∃ pl s1, (mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) := by
  obtain ⟨hpl, hI, hal, hB⟩ := premises hM hna hs
  exact mainSetupL_ret f file hM.noKernel hpl hI hal (by omega) o

/-- The same from `InF4 p` and `CorrP p m`. -/
theorem initModule_ret_inF4 {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hD : Equiv.Corr.InF4D (Equiv.Corr.lower p)) (o : Orc) :
    ∃ s1, (haveI : Who := Who.main; (initModule m : M Unit).run o { mem := Mem.empty }) =
      .ret [] (.ok (), s1) :=
  initModule_ret_F4 (modF4_of_inF4 hp hc) (noAlign_of_inF4 hp) (Equiv.Corr.globalsSmallD_of_inF4D hD) o

/-- The same from `InF4 p` and `CorrP p m`. -/
theorem mainSetupL_ret_inF4 {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hD : Equiv.Corr.InF4D (Equiv.Corr.lower p)) (f : FnId)
    (file : String) (hf : file.toUTF8.toList.length ≤ 27) (o : Orc) :
    ∃ pl s1, (mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) :=
  mainSetupL_ret_F4 (modF4_of_inF4 hp hc) (noAlign_of_inF4 hp)
    (Equiv.Corr.globalsSmallD_of_inF4D hD) f file hf o

end Equiv.Ops.InitModuleNoOomF4

