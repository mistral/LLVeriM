/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Numeric.Integers
import Vellvm.Syntax.DynamicTypes
import Vellvm.Semantics.EOU

/-!
# Integer interfaces of the semantics (Rocq: `Vellvm.Semantics.VellvmIntegers`)

`VMemInt`, the integers that can run out of memory (the operations return `EOU`), with its
instance on unbounded `Z` (`VMemInt_Z`), and `VInt`, the integers of a fixed width, with its
instance on `Integers.bit_int sz` (`VInt_Bounded`), and the `VMemInt` of a `VInt`
(`VIntVMemInt`). Ported literally, in the source order, with Rocq's instance names.

Notes on the port:
* Rocq's class fields are names of the module (`mequ`, `madd`, …, `cmp`, `zero`, `add`, …): they
  are exported to this namespace. Within it, and where it is opened, `zero`, `add`, `and`, … are
  `VInt`'s; `Integers`' are written qualified, as Rocq does (`@Integers.add sz`).
* A field whose type does not mention the integer type (`mbitwidth`, `mmin_signed`, `bitwidth`,
  `min_signed`, `mdtyp_of_int`, …) takes it explicitly in Lean (`VInt.bitwidth I`), where Rocq
  infers it from the instance in context.
* `int1` … `int64` are `abbrev`s, so that instance search sees `VInt_Bounded` through them, as
  Rocq's does through its (transparent) definitions.
* ExtLib's `ret` is `pure`: in `EOU` it is `raise_ret`, in `option` it is `some`.
-/

namespace Vellvm.Semantics.VellvmIntegers

open Vellvm.Numeric
open Vellvm.Numeric.Integers (bit_int)
open Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.EOU

/-- Integers that can run out of memory... Necessary for handling finite memory compilation. -/
class VMemInt (I : Type) : Type where
  -- Comparisons
  mequ : I → I → Bool
  mcmp : Integers.comparison → I → I → Bool
  mcmpu : Integers.comparison → I → I → Bool
  msamesign : I → I → Bool
  -- Constants
  mbitwidth : Option positive
  mzero : I
  mone : I
  -- Arithmetic
  madd : I → I → EOU I
  madd_carry : I → I → I → I
  madd_overflow : I → I → I → I
  msub : I → I → EOU I
  msub_borrow : I → I → I → I
  msub_overflow : I → I → I → I
  mmul : I → I → EOU I
  mdivu : I → I → I
  mdivs : I → I → EOU I
  mmodu : I → I → I
  mmods : I → I → EOU I
  mshl : I → I → EOU I
  mshr : I → I → I
  mshru : I → I → I
  mnegative : I → EOU I
  -- Logic
  mand : I → I → I
  mor : I → I → I
  mxor : I → I → I
  -- Bounds, possibly unbounded
  mmin_signed : Option Z
  mmax_signed : Option Z
  mmax_unsigned : Option Z
  -- Conversion
  munsigned : I → Z
  msigned : I → Z
  mrepr : Z → EOU I
  -- dtyp
  mdtyp_of_int : dtyp_base

export VMemInt (mequ mcmp mcmpu msamesign mbitwidth mzero mone madd madd_carry madd_overflow msub
  msub_borrow msub_overflow mmul mdivu mdivs mmodu mmods mshl mshr mshru mnegative mand mor mxor
  mmin_signed mmax_signed mmax_unsigned munsigned msigned mrepr mdtyp_of_int)

def mequ_Z (x y : Z) : Bool :=
  Z.eqb x y

def mcmp_Z (c : Integers.comparison) (x y : Z) : Bool :=
  match c with
  | .Ceq => Z.eqb x y
  | .Cne => !(Z.eqb x y)
  | .Clt => Z.ltb x y
  | .Cle => Z.leb x y
  | .Cgt => Z.gtb x y
  | .Cge => Z.geb x y

def mcmpu_Z (c : Integers.comparison) (x y : Z) : Bool :=
  match c with
  | .Ceq => Z.eqb x y
  | .Cne => !(Z.eqb x y)
  | .Clt => Z.ltb x y
  | .Cle => Z.leb x y
  | .Cgt => Z.gtb x y
  | .Cge => Z.geb x y

def msamesign_Z (x y : Z) : Bool :=
  ((Z.geb x 0) && (Z.geb y 0)) || ((Z.ltb x 0) && Z.ltb y 0)

instance VMemInt_Z : VMemInt Z where
  mequ := Z.eqb
  mcmp := mcmp_Z
  mcmpu := mcmpu_Z
  msamesign := msamesign_Z

  mbitwidth := none
  mzero := 0
  mone := 1

  madd := fun x y => pure (Z.add x y)
  -- No overflows
  madd_carry := fun _ _ _ => 0
  madd_overflow := fun _ _ _ => 0

  msub := fun x y => pure (Z.sub x y)
  -- No overflows
  msub_borrow := fun _ _ _ => 0
  msub_overflow := fun _ _ _ => 0

  mmul := fun x y => pure (Z.mul x y)

  mdivu := fun x y => Z.div x y
  mdivs := fun x y => pure (Z.div x y)

  mmodu := fun x y => Z.modulo x y
  mmods := fun x y => pure (Z.modulo x y)

  mshl := fun x y => pure (Z.shiftl x y)
  mshr := fun x y => Z.shiftr x y
  mshru := fun x y => Z.shiftr x y

  mnegative := fun x => pure (0 - x)

  mand := Z.land
  mor := Z.lor
  mxor := Z.lxor

  mmin_signed := none
  mmax_signed := none
  mmax_unsigned := none

  munsigned := fun x => x
  msigned := fun x => x

  mrepr := fun x => pure x

  mdtyp_of_int := DTYPE_Iptr

abbrev int1 := bit_int 1
abbrev int8 := bit_int 8
abbrev int16 := bit_int 16
abbrev int32 := bit_int 32
abbrev int64 := bit_int 64

class VInt (I : Type) : Type where
  -- Comparisons
  equ : I → I → Bool
  cmp : Integers.comparison → I → I → Bool
  cmpu : Integers.comparison → I → I → Bool
  samesign : I → I → Bool
  -- Constants
  bitwidth : positive
  zero : I
  one : I
  -- Arithmetic
  add : I → I → I
  add_carry : I → I → I → I
  add_overflow : I → I → I → I
  sub : I → I → I
  sub_borrow : I → I → I → I
  sub_overflow : I → I → I → I
  mul : I → I → I
  divu : I → I → I
  divs : I → I → I
  modu : I → I → I
  mods : I → I → I
  shl : I → I → I
  shr : I → I → I
  shru : I → I → I
  negative : I → I
  -- Logic
  and : I → I → I
  or : I → I → I
  xor : I → I → I
  -- Bounds
  min_signed : Z
  max_signed : Z
  max_unsigned : Z
  -- Conversion
  unsigned : I → Z
  signed : I → Z
  repr : Z → I

export VInt (equ cmp cmpu samesign bitwidth zero one add add_carry add_overflow sub sub_borrow
  sub_overflow mul divu divs modu mods shl shr shru negative and or xor min_signed max_signed
  max_unsigned unsigned signed repr)

instance VInt_Bounded (sz : positive) : VInt (bit_int sz) where
  -- Comparisons
  equ := Integers.eq sz
  cmp := Integers.cmp sz
  cmpu := Integers.cmpu sz
  samesign :=
    (fun x y =>
      ((Integers.cmp sz Integers.Cge x (Integers.zero sz)) &&
         (Integers.cmp sz Integers.Cge y (Integers.zero sz)))
      || ((Integers.cmp sz Integers.Clt x (Integers.zero sz)) &&
         (Integers.cmp sz Integers.Clt y (Integers.zero sz))))

  bitwidth := sz

  -- Constants
  zero := Integers.zero sz
  one := Integers.one sz

  -- Arithmetic
  add := Integers.add sz
  add_carry := Integers.add_carry sz
  add_overflow := Integers.add_overflow sz

  sub := Integers.sub sz
  sub_borrow := Integers.sub_borrow sz
  sub_overflow := Integers.sub_overflow sz

  mul := Integers.mul sz

  divu := Integers.divu sz
  divs := Integers.divs sz
  modu := Integers.modu sz
  mods := Integers.mods sz

  shl := Integers.shl sz
  shr := Integers.shr sz
  shru := Integers.shru sz

  negative := Integers.negative sz

  -- Logic
  and := Integers.and sz
  or := Integers.or sz
  xor := Integers.xor sz

  -- Bounds
  min_signed := Integers.min_signed sz
  max_signed := Integers.max_signed sz
  max_unsigned := Integers.max_unsigned sz

  -- Conversion
  unsigned := Integers.unsigned sz
  signed := Integers.signed sz

  repr := Integers.repr sz

instance VIntVMemInt {I : Type} [VInt I] : VMemInt I where
  -- Comparisons
  mequ := VInt.equ
  mcmp := VInt.cmp
  mcmpu := VInt.cmpu
  msamesign := VInt.samesign

  -- Constants
  mbitwidth := pure (VInt.bitwidth I)
  mzero := VInt.zero
  mone := VInt.one

  -- Arithmetic
  madd := fun x y => pure (VInt.add x y)
  madd_carry := VInt.add_carry
  madd_overflow := VInt.add_overflow

  msub := fun x y => pure (VInt.sub x y)
  msub_borrow := VInt.sub_borrow
  msub_overflow := VInt.sub_overflow

  mmul := fun x y => pure (VInt.mul x y)

  mdivu := VInt.divu
  mdivs := fun x y => pure (VInt.divs x y)

  mmodu := VInt.modu
  mmods := fun x y => pure (VInt.mods x y)

  mshl := fun x y => pure (VInt.shl x y)
  mshr := VInt.shr
  mshru := VInt.shru

  mnegative := fun x => pure (VInt.negative x)

  -- Logic
  mand := VInt.and
  mor := VInt.or
  mxor := VInt.xor

  -- Bounds, possibly unbounded
  mmin_signed := pure (VInt.min_signed I)
  mmax_signed := pure (VInt.max_signed I)
  mmax_unsigned := pure (VInt.max_unsigned I)

  -- Conversion
  munsigned := VInt.unsigned
  msigned := VInt.signed

  mrepr := fun x => pure (VInt.repr x)

  -- dtyp
  mdtyp_of_int := DTYPE_I (VInt.bitwidth I)

end Vellvm.Semantics.VellvmIntegers
