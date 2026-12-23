/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of InteractionTrees 5.2.1, copyright DeepSpec, distributed
under the MIT licence (LICENSES/InteractionTrees-MIT.txt). The translation, by Mistral AI (2026), is
distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import ITree.Core

/-!
# Interaction trees: the closure's definitions that `ITree.Core` leaves out

`ITree.Core` covers the ITree library's definitions in the closure by name or meaning (the
extracted modules `ITreeDefinition`, `CategoryOps`,
`Function`, `Handler`, `Subevent`, `Recursion`, `Interp`, `State`, `Basics0`, `Sum`). The one left
is `translateF`, the step function of Rocq's `translate` (`translate h t := translateF h
(translate h) (observe t)`), which `ITree.Core` defines by corecursion directly; it is ported here,
in the namespace `ITree`.
-/

universe u

namespace ITree

/-- One layer of a translation, the rest left to `rec` (Rocq: `translateF`). -/
def translateF {E F : Type → Type} {R : Type u} (h : {X : Type} → E X → F X)
    (rec : itree E R → itree F R) (t : itreeF E R (itree E R)) : itree F R :=
  match t with
  | .RetF x => Ret x
  | .TauF t => Tau (rec t)
  | .VisF e k => Vis (h e) (fun x => rec (k x))

end ITree
