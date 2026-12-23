/- SPDX-License-Identifier: LGPL-2.1-or-later
This file is a Lean 4 translation of part of CompCert, as distributed with Vellvm (commit 7f0610c),
copyright INRIA, distributed under the GNU Lesser General Public License version 2.1 or later
(LICENSES/LGPL-2.1.txt) and also under the INRIA Non-Commercial License. The translation, by Mistral
AI (2026), is distributed under the GNU Lesser General Public License version 2.1 or later.
THIRD-PARTY.md lists the sources and the changes. -/
import Corelib.Numbers.BinNums
import Stdlib.ZArith.BinInt

/-!
# Architecture-dependent parameters (Rocq: `Vellvm.Numeric.Archi`)

CompCert's parameters for the PowerPC, which Vellvm uses for the NaN payloads and the operand
order of `fma`. Ported literally, in the source order, except:
* `ppc64` is a `Parameter` (an axiom; Vellvm's extraction realizes it as `false`) and
  `splitlong := negb ppc64` depends on it; neither is in the closure, so neither is ported.
* Rocq's `Global Opaque` of the constants has no counterpart (it only affects proofs).

Rocq's `iter_nat n A f x` (a notation of `Stdlib.Arith.Wf_nat`) is `nat_rect (fun _ => A) x
(fun _ => f) n`, Lean's `Nat.rec`. Rocq's triple `(x, z, y)` is `((x, z), y)`.
-/

universe u

namespace Vellvm.Numeric.Archi

def ptr64 : Bool := false

def big_endian : Bool := true

def align_int64 : Z := 8
def align_float64 : Z := 8

/-- The default NaN payload of a `binary64`, `2^51` (Rocq: `(false, iter_nat 51 _ xO xH)`). -/
def default_nan_64 : Bool × positive :=
  (false, Nat.rec (motive := fun _ => positive) xH (fun _ => xO) 51)

/-- The default NaN payload of a `binary32`, `2^22` (Rocq: `(false, iter_nat 22 _ xO xH)`). -/
def default_nan_32 : Bool × positive :=
  (false, Nat.rec (motive := fun _ => positive) xH (fun _ => xO) 22)

/-- Always choose the first NaN argument, if any. -/
def choose_nan_64 (l : List (Bool × positive)) : Bool × positive :=
  match l with
  | [] => default_nan_64
  | n :: _ => n

def choose_nan_32 (l : List (Bool × positive)) : Bool × positive :=
  match l with
  | [] => default_nan_32
  | n :: _ => n

/-- The order in which the NaN operands of `fma x y z` are considered (Rocq: `(x, z, y)`, that
is `((x, z), y)`). -/
def fma_order {A : Type u} (x y z : A) : (A × A) × A := ((x, z), y)

def fma_invalid_mul_is_nan : Bool := false

def float_of_single_preserves_sNaN : Bool := true

end Vellvm.Numeric.Archi
