/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Numeric.Rocqlib
import Vellvm.Semantics.EOU
import Vellvm.Semantics.Interfaces.IPtr
import Vellvm.Semantics.Interfaces.Pointer
import Vellvm.Semantics.Interfaces.Provenance
import Vellvm.Semantics.Implementations.Provenance
import Vellvm.Syntax.ShowAST
import Stdlib.Lists.List

/-!
# Pointers of the interpreter (Rocq: `Vellvm.Semantics.Implementations.Pointer`)

For any `IPtr`: the `Show` of its integers (`showIptr`), the `Pointer` of the interpreter,
`PointerV` (a pointer is an integer and a provenance of `ProvenanceV`), its conversions to and
from integers `PIV`, and their laws `PITheoryV`, proved in Lean. Ported literally.

Notes on the port:
* Rocq's `Section withIPtr` (`Context {IP : IPtr} {IPT : @IPtrTheory IP}`): each definition takes
  the section variables it uses (as the extraction shows: `PIV` takes `IP`, not `IPT`).
  `showIptr` and `PointerV` bind their own `{IP : IPtr}` in Rocq; the same here.
* `PointerV` is a `#[refine] Instance` whose field `eq_dec_ptr` is given by a `Defined` proof
  (`destruct (eq_dec_iptr a1 b1); destruct (option_eq (list_eq_dec N.eq_dec) a2 b2)`, four
  cases); its computational content is written as a `match` on the two decisions.
* `show_ptr a := show a` resolves in Rocq to `showPair (showIptr IP) (showOpt (DShowShow
  (DShowList DShow_N)))` (the extraction shows it); written explicitly.
* Rocq's `Existing Instance overlaps_ptoi` (in the section) has no counterpart: `overlaps_ptoi`
  is an instance already (`Interfaces/Pointer.lean`).
-/

namespace Vellvm.Semantics.Implementations.Pointer

open Vellvm.Numeric.Rocqlib Vellvm.Semantics.EOU Vellvm.Semantics.Interfaces.IPtr
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Semantics.Interfaces.Provenance
open Vellvm.Semantics.Implementations.Provenance Vellvm.Utils.StringUtil Vellvm.Syntax.ShowAST

/-! ## Rocq: `Section withIPtr` -/

/-- TODO: move this -/
instance showIptr [IP : IPtr] : Show iptr where
  «show» := show_iptr

instance PointerV [IP : IPtr] : @Pointer ProvenanceV where
  ptr := (iptr × prov)
  null := (zero_iptr, nil_prov)
  ptr_provenance := Prod.snd
  show_ptr a :=
    Show.show (self := @showPair _ _ showIptr (@showOpt _ (@DShowShow _ (@DShowList _ DShow_N)))) a
  eq_dec_ptr := fun a b =>
    match a, b with
    | (a1, a2), (b1, b2) =>
      match eq_dec_iptr a1 b1, option_eq (List.list_eq_dec N.eq_dec) a2 b2 with
      | isTrue e1, isTrue e2 => isTrue (by subst e1; subst e2; rfl)
      | isTrue _, isFalse n => isFalse (fun H => n (Prod.mk.inj H).2)
      | isFalse n, isTrue _ => isFalse (fun H => n (Prod.mk.inj H).1)
      | isFalse n, isFalse _ => isFalse (fun H => n (Prod.mk.inj H).1)

instance PIV [IP : IPtr] : @PI ProvenanceV PointerV where
  ptr_to_int p := to_Z (Prod.fst p)
  int_to_ptr i pr := do let a ← from_Z i; pure (a, pr)

/-- Rocq: `PITheoryV`. -/
instance PITheoryV [IP : IPtr] [IPT : @IPtrTheory IP] : @PITheory ProvenanceV PointerV PIV where
  int_to_ptr_provenance x p a EQ := by
    change bind (from_Z x) (fun a => pure (a, p)) = pure a at EQ
    revert EQ
    cases from_Z x with
    | raise_ret i => intro EQ; cases EQ; rfl
    | raise_error _ => intro EQ; cases EQ
    | raise_oom _ => intro EQ; cases EQ
    | raise_ub _ => intro EQ; cases EQ
  int_to_ptr_ptr_to_int a p H := by
    obtain ⟨i, p'⟩ := a
    change p' = p at H
    subst H
    change bind (from_Z (to_Z i)) (fun a => pure (a, p')) = pure (i, p')
    rw [to_Z_from_Z]
    rfl
  int_to_ptr_ptr_to_int_exists a p := by
    obtain ⟨i, p'⟩ := a
    refine ⟨(i, p), ?_, rfl, rfl⟩
    change bind (from_Z (to_Z i)) (fun a => pure (a, p)) = pure (i, p)
    rw [to_Z_from_Z]
    rfl
  ptr_to_int_int_to_ptr x p a EQ := by
    change bind (from_Z x) (fun a => pure (a, p)) = pure a at EQ
    change to_Z a.1 = x
    have FROM := @from_Z_to_Z IP IPT x
    revert EQ FROM
    cases from_Z x with
    | raise_ret i => intro EQ FROM; cases EQ; exact FROM i rfl
    | raise_error _ => intro EQ; cases EQ
    | raise_oom _ => intro EQ; cases EQ
    | raise_ub _ => intro EQ; cases EQ

end Vellvm.Semantics.Implementations.Pointer
