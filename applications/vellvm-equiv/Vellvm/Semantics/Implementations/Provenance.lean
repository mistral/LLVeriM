/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Semantics.Interfaces.IPtr
import Vellvm.Semantics.Interfaces.Provenance
import Vellvm.Semantics.Interfaces.Sizeof
import Vellvm.Utils.StringUtil
import Vellvm.Syntax.ShowAST
import Stdlib.NArith.BinNat

/-!
# Provenances of the interpreter (Rocq: `Vellvm.Semantics.Implementations.Provenance`)

`eq_dec_option`, the `Provenance` of the interpreter, `ProvenanceV` (provenances are `N`,
allocation identifiers `option N` with `None` the wildcard, pointer provenances
`option (list N)`), and its laws `ProvenanceVTheory`, proved in Lean. Ported literally.

Notes on the port:
* `provenance_lt := N.lt`: Rocq's `N.lt x y` is `(x ?= y) = Lt` (`BinNat`), not ported
  (`Stdlib/NArith/BinNat.lean`); it is written unfolded, `N.compare x y = .Lt`.
* `fmap` on `option` (ExtLib's `Functor_Monad`) is Lean's `Functor.map` (`<$>`), and
  `existsb f l` is `List.any l f`.
* The `show`s: Rocq resolves `show pr` at `option (list N)` to
  `showOpt (DShowShow (DShowList DShow_N))` (`ShowAST`'s instances, which are tried before
  `StringUtil`'s `showList`; the extraction shows it): the numbers printed without separators.
  At `N` it resolves to `showN`, at `option N` to `showOpt showN`. These are written
  explicitly.
-/

namespace Vellvm.Semantics.Implementations.Provenance

open Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Sizeof
open Vellvm.Utils.StringUtil Vellvm.Syntax.ShowAST

/-- Rocq: `eq_dec_option`, a `Defined` proof (`refine` of a match, then tactics), whose
computational content this is. Rocq's last case `_, _` stands for `Some _, None` and
`None, Some _`, written out. -/
def eq_dec_option {A : Type} (dec : ∀ (a b : A), Decidable (a = b)) :
    ∀ (a b : Option A), Decidable (a = b) :=
  fun a b => match a, b with
    | some a, some b =>
      match dec a b with
      | isTrue e => isTrue (congrArg some e)
      | isFalse ne => isFalse (fun abs => ne (Option.some.inj abs))
    | none, none => isTrue rfl
    | some _, none => isFalse (fun abs => nomatch abs)
    | none, some _ => isFalse (fun abs => nomatch abs)

instance ProvenanceV : Provenance where
  provenance := N
  allocationId := Option N -- None is wildcard
  -- TODO: Should probably make this an NSet, but it gives universe inconsistency with Module addr
  prov := Option (List N) -- provenance

  wildcard_prov := none
  nil_prov := some []

  -- Does the provenance set pr allow for access to aid?
  access_allowed pr aid :=
    match pr with
     | none => true -- Wildcard can access anything;
     | some prset =>
         match aid with
         | none => true -- Wildcard, can be accessed by anything;
         | some aid =>
             List.any prset (N.eqb aid)

  aid_access_allowed pr aid :=
    match pr with
     | none => true
     | some pr =>
         match aid with
         | none => true
         | some aid =>
             N.eqb pr aid

  allocation_id_to_prov aid := (fun x => [x]) <$> aid

  provenance_to_allocation_id pr := some pr

  provenance_to_prov pr := some [pr]

  initial_provenance := 0
  next_provenance pr := N.succ pr

  eq_dec_provenance := N.eq_dec
  eq_dec_aid := eq_dec_option N.eq_dec

  provenance_lt x y := N.compare x y = .Lt

  -- Debug
  show_prov pr := Show.show (self := @showOpt _ (@DShowShow _ (@DShowList _ DShow_N))) pr
  show_provenance pr := Show.show (self := showN) pr
  show_allocation_id aid := Show.show (self := @showOpt _ showN) aid

theorem N_eqb_refl (n : N) : N.eqb n n = true := (N_eqb_iff n n).mpr rfl

/-- Rocq: `ProvenanceVTheory`. -/
instance ProvenanceVTheory : @ProvenanceTheory ProvenanceV where
  aid_access_allowed_refl aid := by
    show (match aid with | none => true | some pr => match aid with
      | none => true | some aid => N.eqb pr aid) = true
    cases aid with
    | none => rfl
    | some a => exact N_eqb_refl a
  access_allowed_refl aid := by
    cases aid with
    | none => rfl
    | some a =>
      show List.any [a] (N.eqb a) = true
      simp [N_eqb_refl]
  allocation_id_to_prov_inv aid aid' H := by
    cases aid <;> cases aid' <;> first | rfl | (cases H; done) | skip
    case some.some a b =>
      have : [a] = [b] := Option.some.inj H
      cases this; rfl
  provenance_to_allocation_id_inv pr pr' H := Option.some.inj H
  allocation_id_to_prov_provenance_to_allocation_id _ := rfl
  provenance_eq_dec_refl pr := (@decide_eq_true _ (N.eq_dec pr pr) rfl).symm
  aid_eq_dec_refl aid := (@decide_eq_true _ (eq_dec_option N.eq_dec aid aid) rfl).symm
  access_allowed_Proper x y Hxy x0 y0 H0 := by
    subst Hxy
    have : x0 = y0 := @of_decide_eq_true _ (eq_dec_option N.eq_dec x0 y0) H0.symm
    subst this
    rfl
  provenance_lt_trans x y z H1 H2 := by
    have h1 := (N_compare_spec x y).1.mp H1
    have h2 := (N_compare_spec y z).1.mp H2
    exact (N_compare_spec x z).1.mpr (by omega)
  provenance_lt_next_provenance pr := by
    show N.compare pr (N.succ pr) = .Lt
    exact (N_compare_spec _ _).1.mpr (by rw [N_toNat_succ]; omega)
  provenance_lt_nrefl pr H := by
    have := (N_compare_spec pr pr).1.mp H
    omega
  provenance_lt_antisym x y H1 H2 := by
    have h1 := (N_compare_spec x y).1.mp H1
    have h2 := (N_compare_spec y x).1.mp H2
    omega
  next_provenance_neq pr H := by
    have := congrArg N.toNat H
    change pr.toNat = (N.succ pr).toNat at this
    rw [N_toNat_succ] at this
    omega

end Vellvm.Semantics.Implementations.Provenance
