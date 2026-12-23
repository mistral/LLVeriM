/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Stdlib.Strings.String

/-!
# Errors, out of memory, undefined behaviour (Rocq: `Vellvm.Semantics.EOU`)

The monad of the pure computations of the semantics (the integer and float operations, the
conversions of `DynamicValues`), which can fail in three ways or return. Ported literally, in the
source order; the lemmas are not ported. ExtLib's `Monad` is Lean's: `ret` is
`pure`, and `x <- c ;; k` is `do let x ← c; k`.

Rocq's notations `MaybePoison`, `Pois`, `NoPois` (for `option`, `None`, `Some`) are an `abbrev`
and two `@[match_pattern]` abbreviations, so that they can be matched on, as in Rocq.
-/

universe u

namespace Vellvm.Semantics.EOU

/-- An error, running out of memory, undefined behaviour, or a value (Rocq: `EOU`, whose type
argument is explicit, `Arguments EOU: clear implicits`). -/
inductive EOU (X : Type u) : Type u where
  | raise_error (s : string) : EOU X
  | raise_oom (s : string) : EOU X
  | raise_ub (s : string) : EOU X
  | raise_ret (x : X) : EOU X
  deriving DecidableEq

export EOU (raise_error raise_oom raise_ub raise_ret)

instance EOU_monad : Monad EOU where
  pure := raise_ret
  bind c k :=
    match c with
    | raise_oom s => raise_oom s
    | raise_ub s => raise_ub s
    | raise_error s => raise_error s
    | raise_ret x => k x

def option_ub {X : Type u} (s : string) (x : Option X) : EOU X :=
  match x with
  | none => raise_ub s
  | some v => pure v

/-! This function may essentially compute poison, but without a dvalue to embed it into yet;
it returns an `option` for that. -/

/-- Rocq: `Notation MaybePoison := option`. -/
abbrev MaybePoison : Type u → Type u := Option

/-- Rocq: `Notation Pois := None`. -/
@[match_pattern] abbrev Pois {α : Type u} : Option α := none

/-- Rocq: `Notation NoPois := Some`. -/
@[match_pattern] abbrev NoPois {α : Type u} (a : α) : Option α := some a

def EOUP (Z : Type u) : Type u := EOU (Option Z)

instance EOUP_Monad : Monad EOUP where
  pure a := (pure (NoPois a) : EOU _)
  bind c k :=
    bind (m := EOU) c (fun pov =>
      match pov with
      | Pois => pure Pois
      | NoPois a => k a)

def catch_pois {A : Type u} {Z : Type u} (z_default : Z) (c : EOUP A) (k : A → EOU Z) : EOU Z :=
  do
  let x ← (c : EOU _)
  match x with
  | Pois => pure z_default
  | NoPois v => k v

end Vellvm.Semantics.EOU
