import Equiv.Corr.FragmentF4
import Equiv.Corr.AggParams

/-!
# LLVM2Lean-side signatures with aggregate and vector parameters

`sigL3?` (`FragmentF3.lean`) and `sigL4? := sigL3?` (`FragmentF4.lean`) ask every non-`main`
parameter to be `scalarTyL`, an integer or `ptr 0`. They feed `InF3L`/`InF3frL`/`InF4L`/`InF4frL`,
which appear in statements (`equiv_F4_stmt`, `UBFreeF4.equiv_F4_of_ubfree_stmt`), so they are
**not changed** here.

Instead this file adds parallel definitions that admit F2's register types as parameters:

* `aggTyL t`: `ptr 0`, or `tyL2 t` (integers, integer vectors, arrays and non-packed structs of
  those; no pointer leaf);
* `sigL3a?`, `sigL4a? := sigL3a?`: `sigL3?` with `scalarTyL` widened to `aggTyL`;
* `InF3aL`, `InF3afrL`, `InF4aL`, `InF4afrL`: the old fragments with `sigL3a?`/`sigL4a?`.

Every old fragment is contained in its new one (`sigL3a?_of_sigL3?`, `inF4aL_of_inF4L`, …), so a
theorem over `InF4aL` gives the existing ones as corollaries. The image of a `CorrP` pair whose
program satisfies `Corr.aggParamsD` is in the new fragments (`inF3aL_of_corrP`, …,
`inF4afrL_of_corrP`): this is `inF3L_of_corrP`/`inF4L_of_corrP` with `scalarParamsD` weakened
to `aggParamsD`. Rule 6 (`call_agg.ll`, accepted by `sigL4a?`, rejected by `sigL4?`; mutations
with a pointer or a float leaf rejected by `sigL4a?`) is in `Whole/F3AggParamsExamples.lean`.
-/

namespace Equiv.Corr

set_option autoImplicit false

section LA
open LLVM2Lean.IR

/-- A parameter type of the aggregate-parameter fragments: `ptr 0` or an F2 register type
(`tyL2`: integers, integer vectors, arrays and non-packed structs of those). -/
def aggTyL (t : Ty) : Bool := decide (t = .ptr 0) || tyL2 t

/-- **The signatures with aggregate and vector parameters on LLVM2Lean's side**: `sigL3?` with
the non-main parameters widened from `scalarTyL` to `aggTyL`. -/
def sigL3a? (m : Module) : Bool :=
  m.funcs.any (·.name == "main")
  && m.funcs.all (fun fn =>
      if fn.name == "main" then mainSigL fn.ty
      else !fn.ty.varargs && fn.ty.params.all aggTyL
        && (tyL2 fn.ty.ret || decide (fn.ty.ret = .void)))

/-- F4's: F3's (as `sigL4? = sigL3?`). -/
def sigL4a? (m : Module) : Bool := sigL3a? m

/-- **`InF3aL m`**: F3's bodies, signatures with aggregate and vector parameters. -/
def InF3aL (m : Module) : Prop := bodyF3L m ∧ sigL3a? m = true
def InF3afrL (m : Module) : Prop := bodyF3frL m ∧ sigL3a? m = true
/-- **`InF4aL m`**: F4's bodies, signatures with aggregate and vector parameters. -/
def InF4aL (m : Module) : Prop := bodyL4? false m = true ∧ sigL4a? m = true
def InF4afrL (m : Module) : Prop := bodyL4? true m = true ∧ sigL4a? m = true

instance (m : Module) : Decidable (InF3aL m) :=
  inferInstanceAs (Decidable (bodyL3? false m = true ∧ sigL3a? m = true))
instance (m : Module) : Decidable (InF3afrL m) :=
  inferInstanceAs (Decidable (bodyL3? true m = true ∧ sigL3a? m = true))
instance (m : Module) : Decidable (InF4aL m) :=
  inferInstanceAs (Decidable (bodyL4? false m = true ∧ sigL4a? m = true))
instance (m : Module) : Decidable (InF4afrL m) :=
  inferInstanceAs (Decidable (bodyL4? true m = true ∧ sigL4a? m = true))

theorem aggTyL_of_scalarTyL {t : Ty} (h : scalarTyL t = true) : aggTyL t = true := by
  unfold scalarTyL at h
  split at h <;> simp_all [aggTyL, tyL2]

/-- The old signatures are among the new ones. -/
theorem sigL3a?_of_sigL3? {m : Module} (h : sigL3? m = true) : sigL3a? m = true := by
  unfold sigL3? at h
  unfold sigL3a?
  simp only [Bool.and_eq_true, Array.all_eq_true'] at h ⊢
  refine ⟨h.1, fun fn hfn => ?_⟩
  have h2 := h.2 fn hfn
  split at h2
  · simp_all
  · simp only [*, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h2 ⊢
    exact ⟨⟨h2.1.1, fun t ht => aggTyL_of_scalarTyL (h2.1.2 t ht)⟩, h2.2⟩

theorem sigL4a?_of_sigL4? {m : Module} (h : sigL4? m = true) : sigL4a? m = true :=
  sigL3a?_of_sigL3? h

theorem inF3aL_of_inF3L {m : Module} (h : InF3L m) : InF3aL m := ⟨h.1, sigL3a?_of_sigL3? h.2⟩
theorem inF3afrL_of_inF3frL {m : Module} (h : InF3frL m) : InF3afrL m :=
  ⟨h.1, sigL3a?_of_sigL3? h.2⟩
theorem inF4aL_of_inF4L {m : Module} (h : InF4L m) : InF4aL m := ⟨h.1, sigL4a?_of_sigL4? h.2⟩
theorem inF4afrL_of_inF4frL {m : Module} (h : InF4frL m) : InF4afrL m :=
  ⟨h.1, sigL4a?_of_sigL4? h.2⟩

end LA

section SigA
open Vellvm.Syntax.LLVMAst Equiv.Bridge
open Vellvm.Syntax.TypToDtyp (typ_to_dtyp)
open Equiv.Fragment (defs defNames isMain mainProtoOk)

/-- Parameters of F3's prototypes that are pointers or have no pointer leaf give LLVM2Lean
parameters of `aggTyL`. -/
theorem aggParams_of : {env : List (ident × typ)} → {ps : List typ} →
    {us : List LLVM2Lean.IR.Ty} → Equiv.FragX.tyOkL 3 ps = true →
    ps.all (fun t => Equiv.FragX.ptrTy t || !Equiv.FragX.hasPtr t) = true →
    TyRelList (ps.map (typ_to_dtyp env)) us → us.all aggTyL = true
  | _, [], _, _, _, h => by cases h; rfl
  | env, t :: ps, _, hok, hi, h => by
    simp only [List.all_cons, Bool.and_eq_true, Equiv.FragX.tyOkL] at hok hi
    cases h with
    | cons h1 h2 =>
      have rest := aggParams_of hok.2 hi.2 h2
      simp only [List.all_cons, rest, Bool.and_true]
      by_cases hp : Equiv.FragX.ptrTy t = true
      · cases t <;> simp [Equiv.FragX.ptrTy] at hp
        rw [typ_to_dtyp_Pointer] at h1
        rw [h1.unique .ptr]; rfl
      · have hnp : Equiv.FragX.hasPtr t = false := by simpa [hp] using hi.1
        simp [aggTyL, tyL2_of_tyOk env t (tyOk2_of_tyOk3 t hok.1 hnp) h1]

theorem otherSig3a_of {env : List (ident × typ)} {t : typ} {ty : LLVM2Lean.IR.FnTy}
    (hm : Equiv.FragX.protoX 3 t ≠ none)
    (hi : ∀ r ps va, t = TYPE_Function r ps va →
      ps.all (fun t => Equiv.FragX.ptrTy t || !Equiv.FragX.hasPtr t) = true)
    (hr : ∃ r ps va, t = TYPE_Function r ps va ∧ va = ty.varargs ∧
      TyRel (typ_to_dtyp env r) ty.ret ∧
      TyRelList (ps.map (typ_to_dtyp env)) ty.params) :
    (!ty.varargs && ty.params.all aggTyL && (tyL2 ty.ret || decide (ty.ret = .void))) = true := by
  obtain ⟨r, ps, va, rfl, hva, hr, hps⟩ := hr
  have hok : Equiv.FragX.tyOkL 3 ps = true := by
    unfold Equiv.FragX.protoX at hm
    split at hm
    · rename_i heq
      injection heq with h1 h2 h3; subst h1 h2 h3
      split at hm
      · assumption
      · exact absurd rfl hm
    · exact absurd rfl hm
  have hsc := aggParams_of hok (hi r ps va rfl) hps
  clear hok
  rcases ty with ⟨params, ret, varargs⟩
  dsimp only at hva hr hps hsc ⊢
  subst hva
  rw [hsc]
  unfold Equiv.FragX.protoX at hm
  split at hm
  · rename_i heq
    injection heq with h1 h2 h3; subst h1 h2 h3
    split at hm
    · split at hm
      · rw [typ_to_dtyp_Void] at hr; rw [hr.unique .void]; simp [tyL2]
      · split at hm
        · rename_i hok'
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok'
          have hnp : Equiv.FragX.hasPtr r = false := by
            rcases hok'.2 with h6 | h6
            · exact absurd h6 (by decide)
            · exact h6
          simp [tyL2_of_tyOk env r (tyOk2_of_tyOk3 r hok'.1 hnp) hr]
        · exact absurd rfl hm
    · exact absurd rfl hm
  · exact absurd rfl hm

/-- **(b')** with aggregate parameters, at F3 or F4 (`k = 3, 4`): the prototypes of a program
satisfying `aggParamsD` make the module's signatures `sigL3a?`'s. -/
theorem sig3a_of {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {k : Nat} {fr : Bool}
    (hk : ∀ {fr env} {d : definition typ (block typ × List (block typ))},
      Equiv.FragX.defX k p fr env d = true →
      (isMain d.df_prototype.dc_name = true → mainProtoOk d.df_prototype.dc_type = true) ∧
      (isMain d.df_prototype.dc_name = false → Equiv.FragX.protoX 3 d.df_prototype.dc_type ≠ none))
    (hp : Equiv.FragX.fxfr? k fr p = true) (hs : aggParamsD p = true) (h : ProtoRel p m) :
    sigL3a? m = true := by
  unfold Equiv.FragX.fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨-, hmain⟩, -⟩, hdefs⟩, -⟩, -⟩ := hp
  rw [defNames_eq, List.contains_iff_mem, List.mem_map] at hmain
  obtain ⟨dm, hdm, hdmn⟩ := hmain
  obtain ⟨hlen, hz⟩ := h
  have hlen' : (defs p).length = m.funcs.toList.length := by simpa using hlen
  unfold sigL3a?
  have hname : ∀ {d fn}, (d, fn) ∈ (defs p).zip m.funcs.toList →
      (isMain d.df_prototype.dc_name = true ↔ fn.name = "main") := by
    intro d fn hm
    rw [(hz _ hm).1]; exact name_main_iff
  rw [Bool.and_eq_true]
  constructor
  · obtain ⟨fn, hfn⟩ := mem_zip_left hlen' hdm
    have hm : isMain dm.df_prototype.dc_name = true := by
      rw [hdmn]; unfold isMain; simp
    rw [Array.any_eq_true']
    exact ⟨fn, Array.mem_toList_iff.1 (List.of_mem_zip hfn).2, by simpa using (hname hfn).1 hm⟩
  · rw [Array.all_eq_true']
    intro fn hfn
    obtain ⟨d, hdz⟩ := mem_zip_right hlen' (Array.mem_toList_iff.2 hfn)
    have hd := (List.of_mem_zip hdz).1
    have hp := hz _ hdz
    obtain ⟨hmain, hother⟩ := hk (hdefs d hd)
    by_cases hn : fn.name = "main"
    · simp only [hn, beq_self_eq_true, ↓reduceIte]
      exact mainSig_of (hmain ((hname hdz).2 hn)) hp.2
    · have hn' : (fn.name == "main") = false := by simpa using hn
      have hm' : isMain d.df_prototype.dc_name = false := by
        cases h : isMain d.df_prototype.dc_name
        · rfl
        · exact absurd ((hname hdz).1 h) hn
      simp only [hn', Bool.false_eq_true, ↓reduceIte]
      refine otherSig3a_of (hother hm') ?_ hp.2
      intro r ps va hty
      have := List.all_eq_true.1 hs d hd
      rw [hm', hty] at this
      simpa using this

end SigA

/-- With (c) (`lower_F3`), the module of a `CorrP` pair in F3 satisfying `aggParamsD` is in
`InF3aL`: `inF3L_of_corrP` with `scalarParamsD` weakened to `aggParamsD`. -/
theorem inF3aL_of_corrP {p m} (hd : InF3D (lower p)) (hp : Equiv.Fragment.InF3 p)
    (hs : aggParamsD p = true) (h : CorrP p m) : InF3aL m :=
  ⟨bodyF3L_of_corr h.1 hd, sig3a_of defX3_proto hp hs h.2⟩

theorem inF3afrL_of_corrP {p m} (hd : InF3frD (lower p)) (hp : Equiv.Fragment.InF3fr p)
    (hs : aggParamsD p = true) (h : CorrP p m) : InF3afrL m :=
  ⟨bodyF3frL_of_corr h.1 hd, sig3a_of defX3_proto hp hs h.2⟩

/-- F4: `inF4L_of_corrP` with `scalarParamsD` weakened to `aggParamsD`. -/
theorem inF4aL_of_corrP {p m} (hd : InF4D (lower p)) (hp : Equiv.Fragment.InF4 p)
    (hi : aggParamsD p = true) (h : CorrP p m) : InF4aL m :=
  ⟨bodyF4L_of_corr h.1 hd, sig3a_of defX4_proto hp hi h.2⟩

theorem inF4afrL_of_corrP {p m} (hd : InF4frD (lower p)) (hp : Equiv.Fragment.InF4fr p)
    (hi : aggParamsD p = true) (h : CorrP p m) : InF4afrL m :=
  ⟨bodyF4frL_of_corr h.1 hd, sig3a_of defX4_proto hp hi h.2⟩

end Equiv.Corr
