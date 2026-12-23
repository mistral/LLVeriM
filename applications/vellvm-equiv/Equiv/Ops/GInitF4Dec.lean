import Equiv.Ops.GInitF4
import Equiv.Corr.FragmentF4

/-!
# `GInit` from the F4 decider

`GInitF4.ginit_iniOf` gives `interpreter_main_entry_F4`'s initialiser premise `hgi` for globals
whose initialiser is an F2 atom (`atomD2`) at a byte-sized memory type (`byteTy`). This file
derives that side condition from F4's decider on `mcfg dtyp` (`FragmentF4.globalOkD`, a clause of
`f4frD?`), so that `equiv_F4` carries no `hgi` premise:

* `byteTy_of_memTyD`: F4's memory types (`memTyD`) are byte-sized (`byteTy`); `memTyD` is the
  stricter of the two (it also asks for non-empty arrays and structs).
* `atomD2_of_atomD4`: an F4 atom related by `ConstRel` at an F2 register type is an F2 atom. F4's
  extra atoms (`null`, the address `@g`) are `ptr`-typed in `ConstRel`, and `ptr` is not an F2
  register type, so they cannot occur at a memory type of F4 (no `ptr` in memory before F6).
* `hgi_of_globalOkD`/`hgi_of_InF4D`: the premise `hgi` at `GInitF4.iniOf`, for the globals of a
  program `q` with `Corr q m` and `InF4D q` (or `InF4frD q`).

This is F4-only: at F6, a `ptr @g` initialiser reads the global environment, so `GInit`'s
"from any state" fails.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Corr (ConstRel ConstsRel atomD atomD2 atomD2L tyD2 tyD2L memTyD memTyDL atomD4 atomD4L
  globalOkD)
open Equiv.Ops.LayoutMemTy (byteTy byteTyL)
open Equiv.Ops.MainEntryF4

set_option autoImplicit false

namespace Equiv.Ops.GInitF4

mutual
/-- F4's memory types are byte-sized. -/
theorem byteTy_of_memTyD : ∀ dt : dtyp, memTyD dt = true → byteTy dt = true
  | .DTYPE_Base (.DTYPE_I _), h => by simpa [memTyD, byteTy] using h
  | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I _)), h => by
      revert h; simp only [memTyD, byteTy]; intro h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h ⊢
      exact ⟨Nat.pos_of_ne_zero h.1, h.2⟩
  | .DTYPE_Array false _ t, h => by
      revert h; simp only [memTyD, byteTy, Bool.and_eq_true]; exact fun h => byteTy_of_memTyD t h.2
  | .DTYPE_Struct false ts, h => by
      revert h; simp only [memTyD, byteTy, Bool.and_eq_true]; exact fun h => byteTyL_of_memTyDL ts h.2
  | .DTYPE_Base .DTYPE_Pointer, h | .DTYPE_Base .DTYPE_Void, h | .DTYPE_Base (.DTYPE_FP _), h
  | .DTYPE_Base .DTYPE_Metadata, h | .DTYPE_Base .DTYPE_X86_mmx, h | .DTYPE_Base .DTYPE_Opaque, h
  | .DTYPE_Base .DTYPE_Label, h | .DTYPE_Base .DTYPE_Token, h => by simp [memTyD] at h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Pointer), h => by simp [memTyD] at h
  | .DTYPE_Array true _ _, h => by
      revert h; unfold memTyD; split <;> simp_all [byteTy] <;> omega
  | .DTYPE_Struct true _, h => by simp [memTyD] at h
theorem byteTyL_of_memTyDL : ∀ ts : List dtyp, memTyDL ts = true → byteTyL ts = true
  | [], _ => rfl
  | t :: ts, h => by
      simp only [memTyDL, Bool.and_eq_true] at h
      simp only [byteTyL, Bool.and_eq_true]
      exact ⟨byteTy_of_memTyD t h.1, byteTyL_of_memTyDL ts h.2⟩
end

/-- The written types of a struct literal's fields, one by one. -/
theorem tyD2_mem_map : ∀ {fs : List (dtyp × exp dtyp)}, tyD2L (fs.map Prod.fst) = true →
    ∀ x ∈ fs, tyD2 x.1 = true
  | [], _, _, hx => by cases hx
  | f :: fs, h, x, hx => by
      simp only [List.map_cons, tyD2L, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h.1
      · exact tyD2_mem_map h.2 x hx

mutual
/-- **An F4 atom at an F2 register type is an F2 atom**, for a constant `Corr` relates. -/
theorem atomD2_of_atomD4 {m : LLVM2Lean.IR.Module} {gl : List global_id} :
    ∀ {dt : dtyp} {e : exp dtyp} {c : LLVM2Lean.IR.Const}, ConstRel m dt e c → tyD2 dt = true →
    atomD4 gl e = true → atomD2 e = true
  | _, _, _, .int, _, _ => rfl
  | _, _, _, .bool, _, _ => rfl
  | _, _, _, .undef _, _, _ => rfl
  | _, _, _, .poison _, _, _ => rfl
  | _, _, _, .zero _ _, _, _ => rfl
  | _, _, _, .null, hd, _ => by simp [tyD2] at hd
  | _, _, _, .fp .., hd, _ => by simp [tyD2] at hd
  | _, _, _, .func .., hd, _ => by simp [tyD2] at hd
  | _, _, _, .global .., hd, _ => by simp [tyD2] at hd
  | _, _, _, .decl .., hd, _ => by simp [tyD2] at hd
  | _, _, _, .packedStruct .., hd, _ => by simp [tyD2] at hd
  | _, _, _, .splat .., _, ha => by simp [atomD4, atomD] at ha
  | _, _, _, .struct (fs := fs) hdts hcs, hd, ha => by
      subst hdts
      simp only [tyD2] at hd
      simp only [atomD4] at ha
      simp only [atomD2]
      exact atomD2L_of_atomD4L hcs (fun x hx => tyD2_mem_map hd x hx) ha
  | _, _, _, .array (es := es) _ he _ _ hcs, hd, ha => by
      simp only [tyD2] at hd
      simp only [atomD4] at ha
      simp only [atomD2]
      exact atomD2L_of_atomD4L hcs (fun x hx => (he x hx) ▸ hd) ha
  | _, _, _, .cstring (es := es) _ he _ hcs, hd, ha => by
      simp only [tyD2] at hd
      simp only [atomD4] at ha
      simp only [atomD2]
      exact atomD2L_of_atomD4L hcs (fun x hx => (he x hx) ▸ hd) ha
  | _, _, _, .vector (de := de) (es := es) _ he _ hcs, hd, ha => by
      have hde : tyD2 de = true := by
        revert hd; unfold tyD2; split <;> simp_all <;> rfl
      simp only [atomD4] at ha
      simp only [atomD2]
      exact atomD2L_of_atomD4L hcs (fun x hx => (he x hx) ▸ hde) ha
theorem atomD2L_of_atomD4L {m : LLVM2Lean.IR.Module} {gl : List global_id} :
    ∀ {es : List (dtyp × exp dtyp)} {cs : List LLVM2Lean.IR.Const}, ConstsRel m es cs →
    (∀ x ∈ es, tyD2 x.1 = true) → atomD4L gl es = true → atomD2L es = true
  | _, _, .nil, _, _ => rfl
  | (t, e) :: es, _, .cons hc hcs, ht, ha => by
      simp only [atomD4L, Bool.and_eq_true] at ha
      have ht0 : tyD2 t = true := ht (t, e) List.mem_cons_self
      simp only [atomD2L, Bool.and_eq_true]
      exact ⟨⟨ht0, atomD2_of_atomD4 hc ht0 ha.1.2⟩,
        atomD2L_of_atomD4L hcs (fun x hx => ht x (List.mem_cons_of_mem _ hx)) ha.2⟩
end

/-- `Forall2` relates every element of the left list to one of the right. -/
theorem forall2_exists_right {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, Equiv.Corr.Forall2 R as bs → ∀ a ∈ as, ∃ b ∈ bs, R a b
  | _, _, .nil, _, ha => by cases ha
  | _, _, .cons hr hrs, a, ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨_, List.mem_cons_self, hr⟩
      · obtain ⟨b, hb, h⟩ := forall2_exists_right hrs a ha
        exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- **F4's global clause gives `ginit_iniOf`'s side condition**: a global of F4 (`globalOkD`)
related by `GlobalRel` has an F2-atom initialiser at a byte-sized type. -/
theorem ginitOk_of_globalOkD {m : LLVM2Lean.IR.Module} {gl : List global_id} {g : global dtyp}
    {g' : LLVM2Lean.IR.Global} (hr : Equiv.Corr.GlobalRel m g g') (hok : globalOkD gl g = true) :
    (∀ e, g.g_exp = some e → atomD2 e = true) ∧ byteTy g.g_typ = true := by
  obtain ⟨-, -, -, -, -, ⟨e, c, he, -, hc⟩, -⟩ := hr
  unfold globalOkD at hok
  rw [he] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨-, hm⟩, ha⟩, -⟩, -⟩ := hok
  have hb := byteTy_of_memTyD _ hm
  refine ⟨fun e' he' => ?_, hb⟩
  rw [he] at he'; cases he'
  exact atomD2_of_atomD4 hc (tyD2_of_byteTy _ hb) ha

/-- **`interpreter_main_entry_F4`'s premise `hgi`** at `iniOf`, from `GlobalRel` and F4's global
clause. -/
theorem hgi_of_globalOkD {m : LLVM2Lean.IR.Module} {gs : List (global dtyp)}
    {gls : List LLVM2Lean.IR.Global} {gl : List global_id}
    (hr : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) gs gls) (hok : ∀ g ∈ gs, globalOkD gl g = true) :
    ∀ g ∈ gs, GInit g (iniOf g).1 (iniOf g).2 :=
  ginit_iniOf (gl := gl) hr fun g hg =>
    let ⟨_, _, hrg⟩ := forall2_exists_right hr g hg
    .inl (ginitOk_of_globalOkD hrg (hok g hg))

/-- **`f4frD?`'s globals clause**, by name: every global passes `globalOkD`. Proved by `simp` on
the conjunction, not by projecting a position in the `&&` chain, so adding a conjunct to `f4frD?`
does not break it. -/
theorem globalOkD_of_f4frD {fr : Bool} {q : Equiv.Corr.VProg} (h : Equiv.Corr.f4frD? fr q = true) :
    q.m_globals.all (Equiv.Corr.globalOkD (Equiv.Corr.globNamesD q)) = true := by
  unfold Equiv.Corr.f4frD? at h; simp only [Bool.and_eq_true] at h; simp [h]

/-- **`hgi` from `Corr` and the F4 decider** (with or without `freeze`): every global of a lowered
program of F4 related to an LLVM2Lean module has its initialiser premise at `iniOf`. -/
theorem hgi_of_f4frD {q : Equiv.Corr.VProg} {m : LLVM2Lean.IR.Module} {fr : Bool}
    (hc : Equiv.Corr.Corr q m) (hd : Equiv.Corr.f4frD? fr q = true) :
    ∀ g ∈ q.m_globals, GInit g (iniOf g).1 (iniOf g).2 := by
  obtain ⟨_, hcw⟩ := hc
  exact hgi_of_globalOkD hcw.globals (List.all_eq_true.1 (globalOkD_of_f4frD hd))

theorem hgi_of_InF4D {q : Equiv.Corr.VProg} {m : LLVM2Lean.IR.Module}
    (hc : Equiv.Corr.Corr q m) (hd : Equiv.Corr.InF4D q) :
    ∀ g ∈ q.m_globals, GInit g (iniOf g).1 (iniOf g).2 := hgi_of_f4frD hc hd

theorem hgi_of_InF4frD {q : Equiv.Corr.VProg} {m : LLVM2Lean.IR.Module}
    (hc : Equiv.Corr.Corr q m) (hd : Equiv.Corr.InF4frD q) :
    ∀ g ∈ q.m_globals, GInit g (iniOf g).1 (iniOf g).2 := hgi_of_f4frD hc hd

end Equiv.Ops.GInitF4
