/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import ITree.Core

/-!
# Interaction trees (Rocq: `Vellvm.Utils.ITreeUtil`)

The two definitions of `ITreeUtil.v`, ported literally, and its notation `trigger_cast`. ITree's
`void` is Rocq's `Empty_set`, Lean's `Empty`; Rocq's `ITree.trigger e` is `ITree.trigger e` at
the identity embedding.
-/

universe u

namespace Vellvm.Utils.ITreeUtil

open ITree

/-- Rocq: `void_elim`. -/
def void_elim {A : Sort u} : Empty → A :=
  fun v => nomatch v

/-- Trigger an event that does not return (Rocq: `trigger_cast'`). -/
def trigger_cast' {E : Type → Type} {A : Type} (e : E Empty) : itree E A :=
  ITree.bind (trigger e) void_elim

/-- Rocq: `Notation trigger_cast e := (trigger_cast' (subevent _ e))`. -/
scoped macro "trigger_cast " e:term:max : term => `(trigger_cast' (subevent $e))

end Vellvm.Utils.ITreeUtil
