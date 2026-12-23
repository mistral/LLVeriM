import Equiv.Ops.MainEntryF4Init
import Equiv.Ops.LayoutMemTy
import Equiv.Sim.InstrF2
import Equiv.Ops.GInitF5

/-!
# The initialiser premise `GInit` from `Corr`

`interpreter_main_entry_F4` (`MainEntryF4Main.lean`) takes, for every global `g`, `GInit g v bs`:
`g`'s initialiser denotes `v` at the top level from any state without changing it, and `v`
serialises at `g`'s type to `bs`, of `g`'s store size. This file derives it from `Corr`'s
`ConstRel` on an F2 atom (`atomD2`) at a byte-sized memory type (`byteTy`, `LayoutMemTy.lean`):

* `topRet_const`: the top-level denotation of a `ConstRel` atom returns `atomVal2`'s value and
  leaves the state unchanged (no locals: `ConstRel` has no local case).
* `ginit_of_const`: with `const_sim2` and `ser_ok`, the serialised bytes exist, are related to
  LLVM2Lean's `encode`, and have the store size (`LayEq`).
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Utils.ListUtil (map_monad)
open Equiv.Sim.VInstr Equiv.Sim.InstrF2 Equiv.Ops.MainEntryF4
open Equiv.Corr (ConstRel ConstsRel atomD atomD2 atomD2L tyD2 tyD2L)

set_option autoImplicit false

namespace Equiv.Ops.GInitF4

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

theorem topRet_EOU (r : EOU dvalue) (v : dvalue) (h : r = .raise_ret v) (s : FusedS) :
    TopRet (EOU_to_itree r : MCFGtop dvalue) s s v := by
  subst h; simp only [EOU_to_itree, ITree.pure_eq]; exact TopRet.ret v s

theorem topRet_pure {R : Type} (v : R) (s : FusedS) : TopRet (pure v : MCFGtop R) s s v := by
  simp only [ITree.pure_eq]; exact TopRet.ret v s

mutual
/-- **The top-level denotation of a `Corr` constant atom** returns `atomVal2`'s value, from any
state, without changing it. -/
theorem topRet_const {m : LLVM2Lean.IR.Module} {l : Vellvm.Semantics.Handlers.Local.local_env} :
    ∀ {dt : dtyp} {e : exp dtyp} {c : LLVM2Lean.IR.Const}, ConstRel m dt e c → atomD2 e = true →
    ∀ v, atomVal2 l (some dt) e = some v → ∀ s, TopRet (denote_exp (some dt) e) s s v
  | _, _, _, .int (sz := sz) (x := x), _, v, hv, s => by
    simp only [atomVal2, atomVal] at hv
    simp only [denote_exp]
    split at hv
    · rename_i w hw; cases hv; exact topRet_EOU _ _ hw s
    all_goals cases hv
  | _, _, _, .bool (b := b), _, v, hv, s => by
    cases b <;> simp only [atomVal2, atomVal, Option.some.injEq] at hv <;> subst hv <;>
      simp only [denote_exp] <;> exact topRet_pure _ s
  | _, _, _, .undef _, _, v, hv, s => by
    simp only [atomVal2, atomVal, Option.some.injEq] at hv; subst hv
    simp only [denote_exp]; exact topRet_pure _ s
  | _, _, _, .poison _, _, v, hv, s => by
    simp only [atomVal2, atomVal, Option.some.injEq] at hv; subst hv
    simp only [denote_exp]; exact topRet_pure _ s
  | _, _, _, .zero _ _, _, v, hv, s => by
    rw [atomVal2.eq_5] at hv
    simp only [denote_exp]
    split at hv
    · rename_i w hw; cases hv; exact topRet_EOU _ _ hw s
    all_goals cases hv
  | _, _, _, .null, _, v, hv, _ => by simp [atomVal2, atomVal] at hv
  | _, _, _, .struct (fs := fs) _ hcs, ha, v, hv, s => by
    rw [atomVal2.eq_1, Option.map_eq_some_iff] at hv
    obtain ⟨vs, hvs, rfl⟩ := hv
    simp only [denote_exp]
    exact TopRet.seq (topRet_consts hcs (by simpa [atomD2] using ha) vs hvs s) (topRet_pure _ s)
  | _, _, _, .array (es := es) _ _ _ _ hcs, ha, v, hv, s => by
    rw [atomVal2.eq_2, Option.map_eq_some_iff] at hv
    obtain ⟨vs, hvs, rfl⟩ := hv
    simp only [denote_exp]
    exact TopRet.seq (topRet_consts hcs (by simpa [atomD2] using ha) vs hvs s) (topRet_pure _ s)
  | _, _, _, .vector (es := es) _ _ _ hcs, ha, v, hv, s => by
    rw [atomVal2.eq_3, Option.map_eq_some_iff] at hv
    obtain ⟨vs, hvs, rfl⟩ := hv
    simp only [denote_exp]
    exact TopRet.seq (topRet_consts hcs (by simpa [atomD2] using ha) vs hvs s) (topRet_pure _ s)
  | _, _, _, .cstring (es := es) _ _ _ hcs, ha, v, hv, s => by
    rw [atomVal2.eq_4, Option.map_eq_some_iff] at hv
    obtain ⟨vs, hvs, rfl⟩ := hv
    simp only [denote_exp]
    exact TopRet.seq (topRet_consts hcs (by simpa [atomD2] using ha) vs hvs s) (topRet_pure _ s)
  | _, _, _, .fp .., ha, _, _, _ => by simp [atomD2, atomD] at ha
  | _, _, _, .func .., ha, _, _, _ => by simp [atomD2, atomD] at ha
  | _, _, _, .global .., ha, _, _, _ => by simp [atomD2, atomD] at ha
  | _, _, _, .decl .., ha, _, _, _ => by simp [atomD2, atomD] at ha
  | _, _, _, .packedStruct .., ha, _, _, _ => by simp [atomD2, atomD] at ha
  | _, _, _, .splat .., ha, _, _, _ => by simp [atomD2, atomD] at ha
theorem topRet_consts {m : LLVM2Lean.IR.Module} {l : Vellvm.Semantics.Handlers.Local.local_env} :
    ∀ {es : List (dtyp × exp dtyp)} {cs : List LLVM2Lean.IR.Const}, ConstsRel m es cs →
    atomD2L es = true → ∀ vs, atomVal2L l es = some vs → ∀ s,
    TopRet (map_monad (fun te => denote_exp (some te.1) te.2) es) s s vs
  | _, _, .nil, _, vs, hvs, s => by
    simp only [atomVal2L, Option.some.injEq] at hvs; subst hvs
    simp only [map_monad]; exact TopRet.ret _ s
  | (t, e) :: es, _, .cons hc hcs, ha, vs, hvs, s => by
    simp only [atomD2L, Bool.and_eq_true] at ha
    rw [atomVal2L] at hvs
    split at hvs
    · rename_i v vs' hv hvs'
      cases hvs
      simp only [map_monad]
      exact TopRet.seq (topRet_const hc ha.1.2 v hv s)
        (TopRet.seq (topRet_consts hcs ha.2 vs' hvs' s) (topRet_pure _ s))
    · cases hvs
end

mutual
/-- A byte-sized memory type is an F2 register type. -/
theorem tyD2_of_byteTy : ∀ dt : dtyp, Equiv.Ops.LayoutMemTy.byteTy dt = true → tyD2 dt = true
  | .DTYPE_Base (.DTYPE_I _), _ => rfl
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_I _)), _ => rfl
  | .DTYPE_Array false _ t, h => by
      simp only [Equiv.Ops.LayoutMemTy.byteTy] at h; simp only [tyD2]; exact tyD2_of_byteTy t h
  | .DTYPE_Struct false ts, h => by
      simp only [Equiv.Ops.LayoutMemTy.byteTy] at h; simp only [tyD2]; exact tyD2L_of_byteTyL ts h
  | .DTYPE_Base .DTYPE_Pointer, h | .DTYPE_Base .DTYPE_Void, h | .DTYPE_Base (.DTYPE_FP _), h
  | .DTYPE_Base .DTYPE_Metadata, h | .DTYPE_Base .DTYPE_X86_mmx, h | .DTYPE_Base .DTYPE_Opaque, h
  | .DTYPE_Base .DTYPE_Label, h | .DTYPE_Base .DTYPE_Token, h => by
      simp [Equiv.Ops.LayoutMemTy.byteTy] at h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Pointer), h => by simp [Equiv.Ops.LayoutMemTy.byteTy] at h
  | .DTYPE_Array true _ _, h => by
      revert h; unfold Equiv.Ops.LayoutMemTy.byteTy; split <;> simp_all [tyD2]
  | .DTYPE_Struct true _, h => by simp [Equiv.Ops.LayoutMemTy.byteTy] at h
theorem tyD2L_of_byteTyL : ∀ ts : List dtyp, Equiv.Ops.LayoutMemTy.byteTyL ts = true → tyD2L ts = true
  | [], _ => rfl
  | t :: ts, h => by
      simp only [Equiv.Ops.LayoutMemTy.byteTyL, Bool.and_eq_true] at h
      simp only [tyD2L, Bool.and_eq_true]
      exact ⟨tyD2_of_byteTy t h.1, tyD2L_of_byteTyL ts h.2⟩
end

section Ginit
variable {H : Type} [LLVM2Lean.IR.LHeap H] [LLVM2Lean.IR.Who]

/-- **`GInit` from `Corr`'s constant relation.** A global whose initialiser is a `Corr` constant
atom (`ConstRel` with `atomD2`) at a byte-sized memory type (`byteTy`) has the initialiser premise
`GInit` at Vellvm's value `v` and its serialisation `bs`. On LLVM2Lean's side the constant evaluates
to a related `w` whose encoding at the corresponding `Ty` is related to `bs` byte by byte. -/
theorem ginit_of_const (ι : Equiv.Bridge.PtrMap) {m : LLVM2Lean.IR.Module} (g : global dtyp) (e : exp dtyp)
    (c : LLVM2Lean.IR.Const) (hge : g.g_exp = some e) (hc : ConstRel m g.g_typ e c) (ha : atomD2 e = true)
    (hb : Equiv.Ops.LayoutMemTy.byteTy g.g_typ = true) :
    ∃ (v : dvalue) (bs : List Vellvm.Semantics.MemoryBytes.memory_byte) (w : LLVM2Lean.IR.Val) (t : LLVM2Lean.IR.Ty),
      GInit g v bs ∧ (LLVM2Lean.IR.Const.eval c : LLVM2Lean.IR.MG H LLVM2Lean.IR.Val) = pure w ∧
      Equiv.Bridge.ValRel ι g.g_typ v w ∧ Equiv.Ops.LayoutMemTy.Good g.g_typ t ∧
      Equiv.Ops.BytesRel ι bs (LLVM2Lean.IR.encode t w) := by
  obtain ⟨v, w, hv, hw, hr⟩ := const_sim2 (H := H) (ι := ι) (l := Maps.empty) hc ha (tyD2_of_byteTy _ hb)
  obtain ⟨t, hgood⟩ := Equiv.Ops.LayoutMemTy.good _ hb
  obtain ⟨ht, hlay, hlo, hbv, hst⟩ := hgood
  obtain ⟨vbs, k, hacc, -, hbr⟩ := Equiv.Ops.ser_ok ι hr t ht hlo hbv hst []
  refine ⟨v, vbs, w, t, ⟨e, hge, topRet_const hc ha v hv, ?_, ?_⟩, hw, hr, ⟨ht, hlay, hlo, hbv, hst⟩, hbr⟩
  · simp only [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes, hacc, List.append_nil]
    show raise_ret ((vbs.reverse).reverseAux []) = _
    simp [List.reverseAux_eq]
  · rw [SS, hbr.length, LLVM2Lean.IR.length_encode, hlay.1]

end Ginit

/-- Every global of a list related by `GlobalRel` whose initialiser is an F2 atom at a byte-sized
memory type (`GInitF5.OkF4`) or an F5 atom at an F5 memory type (`GInitF5.OkF5`)
has an initialiser premise. -/
theorem exists_ginit {m : LLVM2Lean.IR.Module} {gl : List global_id} :
    ∀ {gs : List (global dtyp)} {gls : List LLVM2Lean.IR.Global},
    Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) gs gls →
    (∀ g ∈ gs, Equiv.Ops.GInitF5.OkF4 g ∨ Equiv.Ops.GInitF5.OkF5 gl g) →
    ∀ g ∈ gs, ∃ p : dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte, GInit g p.1 p.2
  | _, _, .nil, _, _, hg => by simp at hg
  | g :: gs, _ :: _, .cons hr hrs, hok, g', hg' => by
    rcases List.mem_cons.1 hg' with rfl | hg'
    · obtain ⟨-, -, -, -, -, ⟨e, c, he, -, hc⟩, -⟩ := hr
      letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
      rcases hok g' (List.mem_cons_self ..) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · obtain ⟨v, bs, -, -, hgi, -⟩ :=
          ginit_of_const (H := LLVM2Lean.IR.Mem) Equiv.Bridge.PtrMap.empty g' e c he hc (ha e he) hb
        exact ⟨(v, bs), hgi⟩
      · obtain ⟨v, bs, -, -, hgi, -⟩ :=
          Equiv.Ops.GInitF5.ginit_of_const5 (H := LLVM2Lean.IR.Mem) Equiv.Bridge.PtrMap.empty g' e c he
            hc (ha e he) hb
        exact ⟨(v, bs), hgi⟩
    · exact exists_ginit hrs (fun x hx => hok x (List.mem_cons_of_mem _ hx)) g' hg'

open Classical in
/-- The initialiser table: a chosen `GInit` witness where one exists. -/
noncomputable def iniOf (g : global dtyp) : dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte :=
  if h : ∃ p : dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte, GInit g p.1 p.2 then Classical.choose h
  else (DVALUE_Base DVALUE_Poison, [])

/-- **`interpreter_main_entry_F4`'s premise `hgi`** at `iniOf`, from `Corr`'s `GlobalRel` on the
globals, for initialisers that are F2 atoms at byte-sized memory types (`GInitF5.OkF4`) or F5 atoms
at F5 memory types (`GInitF5.OkF5`), `ModF4.ok`'s two clauses. -/
theorem ginit_iniOf {m : LLVM2Lean.IR.Module} {gl : List global_id} {gs : List (global dtyp)}
    {gls : List LLVM2Lean.IR.Global}
    (hr : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) gs gls)
    (hok : ∀ g ∈ gs, Equiv.Ops.GInitF5.OkF4 g ∨ Equiv.Ops.GInitF5.OkF5 gl g) :
    ∀ g ∈ gs, GInit g (iniOf g).1 (iniOf g).2 := by
  intro g hg
  have h := exists_ginit hr hok g hg
  unfold iniOf
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

/-! ### Uniqueness of `GInit`'s value and bytes

`iniOf` chooses *some* `GInit` witness. `GInit` determines it: the denotation's `TopRet` value is
unique (`TauTo` reaches at most one `Ret`), and `dvalue_to_memory_bytes` is a function. So
`ginit_of_const`'s `ValRel`/`BytesRel` hold at `iniOf g` too (`ginit_iniOf_rel`). -/

section Uniq
variable {E : Type → Type} {A : Type}

private theorem tau_inj'' {t u : itree E A} (h : Tau t = Tau u) : t = u := by
  have := congrArg observe h; simpa using this

private theorem tauTo_tau_inv {x t v : itree E A} (h : TauTo x v) (hx : x = Tau t) :
    v = Tau t ∨ TauTo t v := by
  cases h with
  | refl => exact .inl hx
  | tau h' => exact .inr (tau_inj'' hx ▸ h')

private theorem tauTo_det' {t u v : itree E A} (h1 : TauTo t u) (h2 : TauTo t v)
    (hu : ∀ w, u ≠ Tau w) (hv : ∀ w, v ≠ Tau w) : u = v := by
  induction h1 with
  | refl t => cases h2 with
    | refl => rfl
    | tau _ => exact absurd rfl (hu _)
  | tau _ ih =>
    rcases tauTo_tau_inv h2 rfl with e | h
    · exact absurd e (hv _)
    · exact ih h hu

private theorem tauTo_ret_det {t : itree E A} {a b : A} (h1 : TauTo t (Ret a)) (h2 : TauTo t (Ret b)) :
    a = b := by
  have hne : ∀ (c : A) (w : itree E A), (Ret c : itree E A) ≠ Tau w := fun c w h => by
    have := congrArg observe h; simp at this
  have h := tauTo_det' h1 h2 (hne a) (hne b)
  have := congrArg observe h; simpa using this
end Uniq

theorem TopRet.det {R : Type} {t : MCFGtop R} {s s1 s2 : FusedS} {x y : R}
    (h1 : TopRet t s s1 x) (h2 : TopRet t s s2 y) : x = y := by
  have := tauTo_ret_det h1 h2
  exact (Prod.mk.inj this).2

/-- **`GInit` is functional** in its value and bytes, given one state to run the initialiser from. -/
theorem GInit.unique {g : global dtyp} {v v' : dvalue}
    {bs bs' : List Vellvm.Semantics.MemoryBytes.memory_byte} (s : FusedS)
    (h : GInit g v bs) (h' : GInit g v' bs') : v = v' ∧ bs = bs' := by
  obtain ⟨e, he, ht, hb, -⟩ := h
  obtain ⟨e', he', ht', hb', -⟩ := h'
  rw [he] at he'; cases he'
  have hv : v = v' := TopRet.det (ht s) (ht' s)
  subst hv
  rw [hb] at hb'; cases hb'
  exact ⟨rfl, rfl⟩

/-- **`hgi` with the LLVM2Lean side kept**: at `iniOf g`, besides `GInit`, LLVM2Lean's constant
evaluates to a `w` related to `(iniOf g).1`, and the encoding at the corresponding `Ty` is related
to `(iniOf g).2` byte by byte. This is what the F4 entry glue needs to relate the `Holds` bytes to
LLVM2Lean's initialised memory. -/
theorem ginit_iniOf_rel {H : Type} [LLVM2Lean.IR.LHeap H] [LLVM2Lean.IR.Who] (ι : Equiv.Bridge.PtrMap)
    {m : LLVM2Lean.IR.Module} (s : FusedS) (g : global dtyp) (e : exp dtyp) (c : LLVM2Lean.IR.Const)
    (hge : g.g_exp = some e) (hc : ConstRel m g.g_typ e c) (ha : atomD2 e = true)
    (hb : Equiv.Ops.LayoutMemTy.byteTy g.g_typ = true) :
    ∃ (w : LLVM2Lean.IR.Val) (t : LLVM2Lean.IR.Ty),
      GInit g (iniOf g).1 (iniOf g).2 ∧ (LLVM2Lean.IR.Const.eval c : LLVM2Lean.IR.MG H LLVM2Lean.IR.Val) = pure w ∧
      Equiv.Bridge.ValRel ι g.g_typ (iniOf g).1 w ∧ Equiv.Ops.LayoutMemTy.Good g.g_typ t ∧
      Equiv.Ops.BytesRel ι (iniOf g).2 (LLVM2Lean.IR.encode t w) := by
  obtain ⟨v, bs, w, t, hgi, hw, hr, hg, hbr⟩ := ginit_of_const (H := H) ι g e c hge hc ha hb
  have hex : ∃ p : dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte, GInit g p.1 p.2 := ⟨(v, bs), hgi⟩
  have hini : GInit g (iniOf g).1 (iniOf g).2 := by
    unfold iniOf; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact Classical.choose_spec hex
  obtain ⟨h1, h2⟩ := GInit.unique s hgi hini
  exact ⟨w, t, hini, hw, h1 ▸ hr, hg, h2 ▸ hbr⟩

end Equiv.Ops.GInitF4
