/- SPDX-License-Identifier: BSD-2-Clause
This file is a Lean 4 translation of part of coq-ext-lib 0.13, copyright Gregory M. Malecha,
distributed under the BSD 2-Clause licence (LICENSES/coq-ext-lib-BSD-2-Clause.txt). The translation,
by Mistral AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and
the changes. -/
/-!
# Instances for lists (Rocq: `ExtLib.Data.List`)

The list monad, the one definition of this file that the closure needs (Vellvm's memory model
uses its `ret`), ported literally as a Lean `Monad` instance. Lean's core library has no `Monad`
instance for `List`; its `Functor List` (`List.map`) computes what this instance's `map` does.
-/

universe u

/-- Rocq: `Monad_list` (`ret x := [x]`, `bind x f := flat_map f x`). -/
instance Monad_list : Monad List.{u} where
  pure x := [x]
  bind x f := List.flatMap f x
