/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Stdlib.NArith.BinNatDef

/-!
# Binary natural numbers (Rocq: `Stdlib.NArith.BinNat`)

Rocq's `Module N` here `Include`s `BinNatDef.N` and adds, among its lemmas, the definitions below
that the closure needs, ported in the source order, in the namespace `N`. `log2_up` comes from
the functor `NZLog2UpProp` (`Stdlib.Numbers.NatInt.NZLog`), which `BinNat` includes; it is
instantiated here by hand.
-/

universe u

namespace N

/-- Decidable equality (Rocq: `N.eq_dec`, by `decide equality`): the derived `DecidableEq N`. -/
def eq_dec (n m : N) : Decidable (n = m) := decEq n m

/-- Peano induction on binary natural numbers (Rocq: `N.peano_rect`). -/
def peano_rect (P : N → Sort u) (f0 : P N0) (f : ∀ n : N, P n → P (succ n)) (n : N) : P n :=
  let P' (p : positive) := P (Npos p)
  let f' (p : positive) := f (Npos p)
  match n with
  | N0 => f0
  | Npos p => Pos.peano_rect P' (f N0 f0) f' p

/-- Generic recursion (Rocq: `N.recursion`). -/
def recursion {A : Type u} : A → (N → A → A) → N → A :=
  peano_rect (fun _ => A)

/-- Base-2 logarithm, rounded up (Rocq: `N.log2_up`, from `NZLog2UpProp`:
`match compare 1 a with Lt => S (log2 (P a)) | _ => 0 end`). -/
def log2_up (a : N) : N :=
  match compare (Npos xH) a with
  | .Lt => succ (log2 (pred a))
  | _ => N0

end N
