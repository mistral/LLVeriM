import FVM.Libraries.IEEEFloat

/-!
# Tests of the minimum and maximum operations

* IEEE 754-2019 §9.6 on hand cases: the order with `−0` below `+0`, NaN operands, the invalid
  flag of a signalling NaN.
* RISC-V: sail-riscv's `fmin.s` and `fmax.s` (the F extension, minimumNumber and maximumNumber)
  and `fminm.s` and `fmaxm.s` (the Zfa extension, minimum and maximum), transcribed bit by bit
  from the model (`fle_S` and the `execute` clauses of `model/extensions/FD/fext_insts.sail` and
  `zfa_insts.sail`, at sail-riscv `a2ad4b56`), give the library's encoding under the canonical
  NaN and its flags on every pair of a grid of 26 values. `namespace Sail` transcribes sail-riscv's
  code, Copyright (c) 2017-2025 the contributors its `LICENCE` names, under the BSD-2-Clause
  licence (`fvm/LICENSES/sail-riscv-BSD-2-Clause.txt`; `fvm/THIRD-PARTY.md`).
* Choices: IEEE 754-2008's minNum and maxNum as a rule, its candidates on the cases where the
  standard leaves a choice; rules with more latitude (a signalling NaN giving the number or a NaN,
  either zero), with NaNs ignored or propagated; with no latitude, a rule gives the operation of
  IEEE 754-2019, a rule with more latitude keeps every result of one with less, and every
  candidate's value is an operand's or a NaN.
* An operand returned keeps its encoding: `pack ∘ unpack` is the identity on every non-NaN
  encoding of `binary16` and `bfloat16`.
-/

open FVM.IEEEFloat

namespace FVM.Tests.IEEEFloat.MinMax

open Float.Model

/-- The encoding of an outcome under the canonical NaN, and whether it raises invalid. -/
def bits32 (o : Out binary32) : BitVec 32 × Bool :=
  let (r, f) := o.toBits (canonicalNaN binary32)
  (r, f.invalid)

def cands32 (os : List (Out binary32)) : List (BitVec 32 × Bool) := os.map bits32

/-! ## IEEE 754-2019 §9.6 -/

-- maximumNumber: the greater number, `+0` above `−0`; a quiet NaN ignored; a signalling NaN
-- ignored but raising invalid; a NaN (here the canonical one) when both are NaNs
#guard bits32 (maximumNumber binary32 0x3F800000#32 0x40000000#32) == (0x40000000#32, false)
#guard bits32 (maximumNumber binary32 0x80000000#32 0x00000000#32) == (0x00000000#32, false)
#guard bits32 (maximumNumber binary32 0x00000000#32 0x80000000#32) == (0x00000000#32, false)
#guard bits32 (maximumNumber binary32 0x7FC00001#32 0xBF800000#32) == (0xBF800000#32, false)
#guard bits32 (maximumNumber binary32 0xFF800000#32 0x7F800001#32) == (0xFF800000#32, true)
#guard bits32 (maximumNumber binary32 0x7FC00001#32 0xFF800001#32) == (0x7FC00000#32, true)

-- minimumNumber: the mirror image
#guard bits32 (minimumNumber binary32 0x00000000#32 0x80000000#32) == (0x80000000#32, false)
#guard bits32 (minimumNumber binary32 0xFFC00000#32 0x80000001#32) == (0x80000001#32, false)
#guard bits32 (minimumNumber binary32 0x80000001#32 0x80000002#32) == (0x80000002#32, false)

-- minimum and maximum: a NaN for any NaN operand, invalid only for a signalling one
#guard bits32 (minimum binary32 0x80000000#32 0x00000000#32) == (0x80000000#32, false)
#guard bits32 (minimum binary32 0x00000000#32 0x80000000#32) == (0x80000000#32, false)
#guard bits32 (maximum binary32 0x80000000#32 0x00000000#32) == (0x00000000#32, false)
#guard bits32 (minimum binary32 0x7FC00000#32 0xFF800000#32) == (0x7FC00000#32, false)
#guard bits32 (maximum binary32 0x7F7FFFFF#32 0x7F800001#32) == (0x7FC00000#32, true)
#guard bits32 (maximum binary32 0x7F7FFFFF#32 0x7F800000#32) == (0x7F800000#32, false)
#guard bits32 (minimum binary32 0x00000001#32 0x00000002#32) == (0x00000001#32, false)

-- no flag but invalid, in any case
#guard ((minimum binary32 0x7F800001#32 0x3F800000#32).flags == { invalid := true })
#guard ((maximumNumber binary32 0x3F800000#32 0x00000001#32).flags == {})

-- other formats
#guard (minimum binary64 0x0000000000000000#64 0x8000000000000000#64).toBits
    (canonicalNaN binary64) == (0x8000000000000000#64, {})
#guard (maximumNumber binary16 0x7E00#16 0xFC00#16).toBits (canonicalNaN binary16) ==
    (0xFC00#16, {})
#guard (minimumNumber bfloat16 0x8001#16 0x0000#16).toBits (canonicalNaN bfloat16) ==
    (0x8001#16, {})
#guard (maximum binary128 0x7FFF0000000000000000000000000000#128
    0xFFFF0000000000000000000000000000#128).toBits (canonicalNaN binary128) ==
    (0x7FFF0000000000000000000000000000#128, {})

/-! ## The order on a grid -/

/-- Values of `binary32` of every class, both signs: zeros, the smallest and largest subnormals,
the smallest normal, `1`, `1.5`, `2`, the largest finite value, the infinities, quiet NaNs (one
with a payload) and signalling NaNs. -/
def grid : List (BitVec 32) :=
  let pos := [0x00000000#32, 0x00000001#32, 0x007FFFFF#32, 0x00800000#32, 0x3F800000#32,
    0x3FC00000#32, 0x40000000#32, 0x7F7FFFFF#32, 0x7F800000#32, 0x7FC00000#32, 0x7FC00001#32,
    0x7F800001#32, 0x7FA00000#32]
  pos ++ pos.map (· ^^^ 0x80000000#32)

#guard grid.length == 26

-- `below` is irreflexive, and total between distinct numbers
#guard grid.all fun x => !below binary32 x x
#guard grid.all fun x => grid.all fun y =>
  isNaN binary32 x || isNaN binary32 y || x == y || below binary32 x y != below binary32 y x

/-! ## RISC-V: sail-riscv's `fmin.s`, `fmax.s`, `fminm.s`, `fmaxm.s` -/

namespace Sail

def fsplit (x : BitVec 32) : BitVec 1 × BitVec 8 × BitVec 23 :=
  (x.extractLsb' 31 1, x.extractLsb' 23 8, x.extractLsb' 0 23)

def isNegZero (x : BitVec 32) : Bool :=
  let (s, e, m) := fsplit x
  s == -1 && e == 0 && m == 0

def isPosZero (x : BitVec 32) : Bool :=
  let (s, e, m) := fsplit x
  s == 0 && e == 0 && m == 0

def isNaN (x : BitVec 32) : Bool :=
  let (_, e, m) := fsplit x
  e == -1 && m != 0

def isSNaN (x : BitVec 32) : Bool :=
  let (_, e, m) := fsplit x
  e == -1 && !m.getLsbD 22 && m != 0

def canonicalNaN : BitVec 32 := 0x7FC00000#32

/-- `fle_S` with `is_quiet`: the comparison and the invalid flag. -/
def fle (v1 v2 : BitVec 32) : Bool × Bool :=
  let (s1, e1, m1) := fsplit v1
  let (s2, e2, m2) := fsplit v2
  let v1Is0 := isNegZero v1 || isPosZero v1
  let v2Is0 := isNegZero v2 || isPosZero v2
  let result :=
    if s1 == 0 && s2 == 0 then
      (if e1 == e2 then m1.toNat ≤ m2.toNat else e1.toNat < e2.toNat)
    else if s1 == 0 && s2 == 1 then v1Is0 && v2Is0
    else if s1 == 1 && s2 == 0 then true
    else (if e1 == e2 then m1.toNat ≥ m2.toNat else e1.toNat > e2.toNat)
  (result, isSNaN v1 || isSNaN v2)

/-- `fmin.s rd, rs1, rs2`. -/
def fmin (v1 v2 : BitVec 32) : BitVec 32 × Bool :=
  let (lt, nv) := fle v1 v2
  (if isNaN v1 && isNaN v2 then canonicalNaN
   else if isNaN v1 then v2
   else if isNaN v2 then v1
   else if isNegZero v1 && isPosZero v2 then v1
   else if isNegZero v2 && isPosZero v1 then v2
   else if lt then v1 else v2, nv)

/-- `fmax.s rd, rs1, rs2`. -/
def fmax (v1 v2 : BitVec 32) : BitVec 32 × Bool :=
  let (lt, nv) := fle v2 v1
  (if isNaN v1 && isNaN v2 then canonicalNaN
   else if isNaN v1 then v2
   else if isNaN v2 then v1
   else if isNegZero v1 && isPosZero v2 then v2
   else if isNegZero v2 && isPosZero v1 then v1
   else if lt then v1 else v2, nv)

/-- `fminm.s rd, rs1, rs2`. -/
def fminm (v1 v2 : BitVec 32) : BitVec 32 × Bool :=
  let (lt, nv) := fle v1 v2
  (if isNaN v1 || isNaN v2 then canonicalNaN
   else if isNegZero v1 && isPosZero v2 then v1
   else if isNegZero v2 && isPosZero v1 then v2
   else if lt then v1 else v2, nv)

/-- `fmaxm.s rd, rs1, rs2`. -/
def fmaxm (v1 v2 : BitVec 32) : BitVec 32 × Bool :=
  let (lt, nv) := fle v2 v1
  (if isNaN v1 || isNaN v2 then canonicalNaN
   else if isNegZero v1 && isPosZero v2 then v2
   else if isNegZero v2 && isPosZero v1 then v1
   else if lt then v1 else v2, nv)

end Sail

/-- The library's outcome is RISC-V's: the same encoding under the canonical NaN, and the flags
are invalid alone, as the model accrues. -/
def agrees (o : Out binary32) (s : BitVec 32 × Bool) : Bool :=
  o.toBits (canonicalNaN binary32) == (s.1, { invalid := s.2 })

#guard grid.all fun x => grid.all fun y => agrees (minimumNumber binary32 x y) (Sail.fmin x y)
#guard grid.all fun x => grid.all fun y => agrees (maximumNumber binary32 x y) (Sail.fmax x y)
#guard grid.all fun x => grid.all fun y => agrees (minimum binary32 x y) (Sail.fminm x y)
#guard grid.all fun x => grid.all fun y => agrees (maximum binary32 x y) (Sail.fmaxm x y)

/-! ## Choices -/

-- IEEE 754-2008's minNum and maxNum: either zero; a signalling NaN gives a NaN
#guard cands32 (minCands .ieee2008 binary32 0x00000000#32 0x80000000#32) ==
  [(0x80000000#32, false), (0x00000000#32, false)]
#guard cands32 (maxCands .ieee2008 binary32 0x00000000#32 0x80000000#32) ==
  [(0x00000000#32, false), (0x80000000#32, false)]
#guard cands32 (minCands .ieee2008 binary32 0x7F800001#32 0x3F800000#32) ==
  [(0x7FC00000#32, true)]
#guard cands32 (minCands .ieee2008 binary32 0x7FC00000#32 0x3F800000#32) ==
  [(0x3F800000#32, false)]

/-! ### Rules with more latitude -/

-- a signalling NaN gives the number or a NaN (`SNaNRule.either`), the number first; with a quiet
-- NaN, a NaN
#guard cands32 (minCands { propagate := false, sNaN := .either } binary32
  0x7F800001#32 0x3F800000#32) == [(0x3F800000#32, true), (0x7FC00000#32, true)]
#guard cands32 (maxCands { propagate := false, sNaN := .either } binary32
  0xBF800000#32 0xFFA00000#32) == [(0xBF800000#32, true), (0x7FC00000#32, true)]
#guard cands32 (minCands { propagate := false, sNaN := .either } binary32
  0x7F800001#32 0x7FC00000#32) == [(0x7FC00000#32, true)]
-- a signalling NaN ignored as a quiet one is (`SNaNRule.asQuiet`): the number only
#guard cands32 (minCands { propagate := false, sNaN := .asQuiet } binary32
  0x7F800001#32 0x3F800000#32) == [(0x3F800000#32, true)]
-- `+0` and `−0` with `zeroEither`: either operand, the operation's own first; two zeros of one
-- sign: that zero
#guard cands32 (minCands { propagate := false, zeroEither := true } binary32
  0x00000000#32 0x80000000#32) == [(0x80000000#32, false), (0x00000000#32, false)]
#guard cands32 (maxCands { propagate := false, zeroEither := true } binary32
  0x80000000#32 0x00000000#32) == [(0x00000000#32, false), (0x80000000#32, false)]
#guard cands32 (minCands { propagate := false, zeroEither := true } binary32
  0x80000000#32 0x80000000#32) == [(0x80000000#32, false)]
-- NaNs propagated (`propagate := true`): either zero with `zeroEither`; a NaN for a NaN operand,
-- invalid only for a signalling one
#guard cands32 (maxCands { propagate := true, zeroEither := true } binary32
  0x80000000#32 0x00000000#32) == [(0x00000000#32, false), (0x80000000#32, false)]
#guard cands32 (minCands { propagate := true, zeroEither := true } binary32
  0x7F800001#32 0x00000000#32) == [(0x7FC00000#32, true)]
#guard cands32 (minCands { propagate := true } binary32 0x7FC00000#32 0x3F800000#32) ==
  [(0x7FC00000#32, false)]

-- with no latitude, a rule gives the operation of IEEE 754-2019
example {fmt : Format} (x y : Bits fmt) :
    minCands { propagate := false, sNaN := .asQuiet } fmt x y = [minimumNumber fmt x y] :=
  minCands_number x y
example {fmt : Format} (x y : Bits fmt) :
    maxCands { propagate := true, zeroEither := false } fmt x y = [maximum fmt x y] :=
  maxCands_propagate x y
example {fmt : Format} (x y : Bits fmt) :
    maxCands { propagate := false, sNaN := .asQuiet } fmt x y = [maximumNumber fmt x y] :=
  maxCands_number x y

-- every candidate's value is an operand's or a NaN, whatever the rule
example {r : MinMaxRule} {fmt : Format} {x y : Bits fmt} {o : Out fmt}
    (h : o ∈ minCands r fmt x y) :
    o.val = unpack fmt x ∨ o.val = unpack fmt y ∨ o.val = .notANumber :=
  val_of_mem_minCands h
example {r : MinMaxRule} {fmt : Format} {x y : Bits fmt} {o : Out fmt}
    (h : o ∈ maxCands r fmt x y) :
    o.val = unpack fmt x ∨ o.val = unpack fmt y ∨ o.val = .notANumber :=
  val_of_mem_maxCands h

-- more latitude keeps every result: allowing a NaN for a signalling NaN, and either zero, keeps
-- the results of the rule without them
example {fmt : Format} (z : Bool) (x y : Bits fmt) :
    minCands { propagate := false, zeroEither := z } fmt x y ⊆
      minCands { propagate := false, sNaN := .either, zeroEither := true } fmt x y :=
  minCands_subset (r := { propagate := false, sNaN := .either, zeroEither := true })
    (s := { propagate := false, zeroEither := z }) ⟨rfl, .inl rfl, fun _ => rfl⟩ x y
example {fmt : Format} (z : Bool) (x y : Bits fmt) :
    maxCands { propagate := false, zeroEither := z } fmt x y ⊆
      maxCands { propagate := false, sNaN := .either, zeroEither := true } fmt x y :=
  maxCands_subset (r := { propagate := false, sNaN := .either, zeroEither := true })
    (s := { propagate := false, zeroEither := z }) ⟨rfl, .inl rfl, fun _ => rfl⟩ x y

-- the field defaults are FVM's named defaults (`MinMaxRule.defaultSNaN`,
-- `MinMaxRule.defaultZeroEither`), IEEE 754-2019's reading: a signalling NaN ignored as a quiet one,
-- `−0` below `+0`
example : ({ propagate := false } : MinMaxRule) =
    { propagate := false, sNaN := MinMaxRule.defaultSNaN,
      zeroEither := MinMaxRule.defaultZeroEither } := rfl
example : MinMaxRule.defaultSNaN = .asQuiet ∧ MinMaxRule.defaultZeroEither = false := ⟨rfl, rfl⟩

/-! ## An operand keeps its encoding -/

#guard (List.range 65536).all fun n =>
  let x : Bits binary16 := BitVec.ofNat _ n
  isNaN binary16 x || pack binary16 (unpack binary16 x) == x
#guard (List.range 65536).all fun n =>
  let x : Bits bfloat16 := BitVec.ofNat _ n
  isNaN bfloat16 x || pack bfloat16 (unpack bfloat16 x) == x
#guard grid.all fun x => isNaN binary32 x || pack binary32 (unpack binary32 x) == x

end FVM.Tests.IEEEFloat.MinMax
