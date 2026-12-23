/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Stdlib.Strings.String

/-!
# Provenances (Rocq: `Vellvm.Semantics.Interfaces.Provenance`)

The class `Provenance` of provenances, allocation identifiers and pointer provenances, with its
laws `ProvenanceTheory`. Ported literally, in the source order.

Notes on the port:
* Rocq's `Set` fields are `Type` fields, so `Provenance` lives in `Type 1`. The class fields are
  names of the module in Rocq; they are exported to this namespace.
* `{pr = pr'} + {pr <> pr'}` is `Decidable (pr = pr')`, and Rocq's coercion
  `Rocqlib.proj_sumbool` of such a decision to `bool` (in `true = (eq_dec_aid aid aid')`) is
  `decide` (`Vellvm/Numeric/Rocqlib.lean`).
* `ProvenanceTheory` is a `Prop`-valued class, as in Rocq. Three of its fields are stated with
  Rocq's `Morphisms`/`RelationClasses` classes, which are not ported: they are written out as the
  propositions these unfold to. `Proper (eq ==> R ==> eq) f` (with `respectful`) is
  `∀ x y, x = y → ∀ x' y', R x' y' → f x x' = f y y'`; `Transitive R` is
  `∀ x y z, R x y → R y z → R x z`; `Antisymmetric A eq R` is `∀ x y, R x y → R y x → x = y`.
-/

namespace Vellvm.Semantics.Interfaces.Provenance

/-- Provenances (Rocq: `Provenance`). Morally: `provenance` is the base identifier for
provenances; `allocationId` is the provenance of the bytes / locations in memory; `prov` is the
provenance of a pointer (a wildcard, or a set of provenances). -/
class Provenance : Type 1 where
  -- Types
  provenance : Type
  allocationId : Type
  prov : Type

  wildcard_prov : prov
  nil_prov : prov

  /-- Does the provenance set `pr` allow for access to `aid`? -/
  access_allowed : prov → allocationId → Bool

  /-- Does the first `allocationId` have access to the second? -/
  aid_access_allowed : allocationId → allocationId → Bool

  -- Conversions
  allocation_id_to_prov : allocationId → prov
  provenance_to_allocation_id : provenance → allocationId
  provenance_to_prov : provenance → prov

  -- provenance allocation
  initial_provenance : provenance
  next_provenance : provenance → provenance

  eq_dec_provenance :
    ∀ (pr pr' : provenance),
      Decidable (pr = pr')

  eq_dec_aid :
    ∀ (aid aid' : allocationId),
      Decidable (aid = aid')

  /-- Way easier to keep track of provenances in use if they're ordered. -/
  provenance_lt : provenance → provenance → Prop

  show_prov : prov → string
  show_provenance : provenance → string
  show_allocation_id : allocationId → string

export Provenance (provenance allocationId prov wildcard_prov nil_prov access_allowed
  aid_access_allowed allocation_id_to_prov provenance_to_allocation_id provenance_to_prov
  initial_provenance next_provenance eq_dec_provenance eq_dec_aid provenance_lt show_prov
  show_provenance show_allocation_id)

/-- The laws of a `Provenance` (Rocq: `ProvenanceTheory`). -/
class ProvenanceTheory [P : Provenance] : Prop where
  -- Lemmas
  aid_access_allowed_refl :
    ∀ aid, aid_access_allowed aid aid = true

  access_allowed_refl :
    ∀ aid,
      access_allowed (allocation_id_to_prov aid) aid = true

  allocation_id_to_prov_inv :
    ∀ aid aid',
      allocation_id_to_prov aid = allocation_id_to_prov aid' →
      aid = aid'

  provenance_to_allocation_id_inv :
    ∀ pr pr',
      provenance_to_allocation_id pr = provenance_to_allocation_id pr' →
      pr = pr'

  allocation_id_to_prov_provenance_to_allocation_id :
    ∀ pr,
      allocation_id_to_prov (provenance_to_allocation_id pr) = provenance_to_prov pr

  provenance_eq_dec_refl :
    ∀ (pr : provenance),
      true = @decide _ (eq_dec_provenance pr pr)

  aid_eq_dec_refl :
    ∀ (aid : allocationId),
      true = @decide _ (eq_dec_aid aid aid)

  /-- Rocq: `Proper (eq ==> (fun aid aid' => true = (eq_dec_aid aid aid')) ==> eq)
  access_allowed`, unfolded. -/
  access_allowed_Proper :
    ∀ (x y : prov), x = y →
      ∀ (x0 y0 : allocationId), true = @decide _ (eq_dec_aid x0 y0) →
        access_allowed x x0 = access_allowed y y0

  /-- Rocq: `Transitive provenance_lt`, unfolded. -/
  provenance_lt_trans :
    ∀ (x y z : provenance), provenance_lt x y → provenance_lt y z → provenance_lt x z

  provenance_lt_next_provenance :
    ∀ pr,
      provenance_lt pr (next_provenance pr)

  provenance_lt_nrefl :
    ∀ pr,
      ¬ provenance_lt pr pr

  /-- Rocq: `Antisymmetric provenance eq provenance_lt`, unfolded. -/
  provenance_lt_antisym :
    ∀ (x y : provenance), provenance_lt x y → provenance_lt y x → x = y

  next_provenance_neq :
    ∀ pr,
      pr ≠ next_provenance pr

export ProvenanceTheory (aid_access_allowed_refl access_allowed_refl allocation_id_to_prov_inv
  provenance_to_allocation_id_inv allocation_id_to_prov_provenance_to_allocation_id
  provenance_eq_dec_refl aid_eq_dec_refl access_allowed_Proper provenance_lt_trans
  provenance_lt_next_provenance provenance_lt_nrefl provenance_lt_antisym next_provenance_neq)

end Vellvm.Semantics.Interfaces.Provenance
