/- SPDX-License-Identifier: BSD-2-Clause
This file is a Lean 4 translation of part of coq-ext-lib 0.13, copyright Gregory M. Malecha,
distributed under the BSD 2-Clause licence (LICENSES/coq-ext-lib-BSD-2-Clause.txt). The translation,
by Mistral AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and
the changes. -/
/-!
# Monads (Rocq: `ExtLib.Structures.Monad`)

ExtLib's `Monad` is Lean's `Monad`: `ret` is `pure`, `bind` is `bind`,
`x <- m;; k` is `do let x ← m; k`. ExtLib's `Functor` (`ExtLib.Structures.Functor`) is Lean's
`Functor`, `fmap` is `Functor.map` (`<$>`), and the instance `Functor_Monad` (`fmap := liftM`) is
the `Functor` that every Lean `Monad` contains: given by `pure` and `bind` alone, its `map f x`
is `x >>= pure ∘ f`, which is `liftM f x`.

The one definition of this file that the closure needs and Lean lacks is `liftM`. Its name is
taken in Lean (`liftM` lifts between monads, `MonadLiftT`), so it is `rocq_liftM` here.
-/

universe u v

/-- Apply a function to the result of a computation (Rocq: `liftM`). -/
def rocq_liftM {m : Type u → Type v} [Monad m] {T U : Type u} (f : T → U) : m T → m U :=
  fun x => bind x (fun x => pure (f x))
