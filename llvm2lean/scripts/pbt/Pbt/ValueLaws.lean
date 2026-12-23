import Plausible.Shrinkable
import Plausible.Arbitrary
import LLVM2Lean.IR.Value
import Pbt.Util
import Pbt.Model

/-!
# Laws of the value layer (`LLVM2Lean/IR/Value/`)

Each law is a function `Case → Option String`: `none` when it holds, otherwise what went wrong.
The laws chosen are the ones no theorem of `LLVM2Lean` states (checked by grepping
`LLVM2Lean/` and `LLVM2Lean/Tests/` for theorems on `poisonCond`, `evalBits`, flags and intrinsics):

* `flags`: adding a poison-generating flag only adds poison: `eval (fl ∪ extra) ⊑ eval fl`, for
  binary operations, `icmp samesign`, and the flags of `trunc`/`zext`.
* `ops`: the operation table (`IBinOp.run`, `ICmpPred.eval`, `CastOp.eval`) against the integer
  model of `Pbt.Model`: UB exactly on LangRef's conditions (zero or poison divisor, `INT_MIN / -1`
  with a poison dividend counted), poison exactly on the flags' conditions, values equal.
* `freeze`: `Val.freeze` returns no poison leaf, keeps defined leaves, and takes each poison leaf
  from its own choice position (`LangRef c46feed:14110-14121`).
* `flag-bits`: the "i.e." of `IBinOp.poisonCond`'s and `CastOp.poisonCond`'s docstrings: the
  shift-back test the code uses is LangRef's bit-level wording ("shifts out any bits that disagree
  with the resultant sign bit", "any of the truncated bits are non-zero", …).
* `intrinsics`: the docstrings of `IR/Value/Intrinsic.lean`: `bswap` moves byte `i` to byte
  `w/8 - 1 - i`; saturating operations are "the exact result clamped to the type's range"; funnel
  shifts concatenate, shift by `z mod w` and keep a half.
-/

namespace Pbt.Value

open LLVM2Lean.IR Plausible

/-! ## Generators -/

def allBinOps : List IBinOp :=
  [.add, .sub, .mul, .udiv, .sdiv, .urem, .srem, .shl, .lshr, .ashr, .and, .or, .xor]

def allPreds : List ICmpPred := [.eq, .ne, .ugt, .uge, .ult, .ule, .sgt, .sge, .slt, .sle]

/-- A value of width `w`, poison with probability `p` percent. -/
def pval (w : Nat) (p : Nat := 10) : Gen (PVal w) := do
  if ← chance p then return .poison else return .val (← bitVec w)

def iflags : Gen IFlags := do
  return { nsw := ← chance 50, nuw := ← chance 50, exact := ← chance 50, disjoint := ← chance 50 }

def IFlags.union (a b : IFlags) : IFlags :=
  { nsw := a.nsw || b.nsw, nuw := a.nuw || b.nuw, exact := a.exact || b.exact,
    disjoint := a.disjoint || b.disjoint }

def CastFlags.union (a b : CastFlags) : CastFlags :=
  { nuw := a.nuw || b.nuw, nsw := a.nsw || b.nsw, nneg := a.nneg || b.nneg }

def castFlags : Gen CastFlags := do
  return { nuw := ← chance 50, nsw := ← chance 50, nneg := ← chance 50 }

def residue {w : Nat} : PVal w → Option Nat
  | .val x => some x.toNat
  | .poison => none

def shrinkPVal {w : Nat} (a : PVal w) : List (PVal w) :=
  match a with
  | .poison => [.val 0]
  | .val x => if x == 0 then [] else .val 0 :: (Shrinkable.shrink x).map .val

/-- A second operand: shift amounts are mostly in range. -/
def shiftOrVal (w : Nat) (op : IBinOp) : Gen (PVal w) := do
  if op matches .shl | .lshr | .ashr then
    if ← chance 80 then return .val (BitVec.ofNat w (← shiftAmt w))
  pval w

/-! ## `flags`: a flag only adds poison -/

/-- An operation with a flag set `fl` and extra flags `extra`. -/
inductive FlagCase where
  | bin (w : Nat) (op : IBinOp) (fl extra : IFlags) (a b : PVal w)
  | icmp (w : Nat) (p : ICmpPred) (a b : PVal w)
  | cast (w v : Nat) (op : CastOp) (fl extra : CastFlags) (a : PVal w)
  deriving Repr

instance : Inhabited FlagCase := ⟨.icmp 1 .eq .poison .poison⟩

def genFlagCase : Gen FlagCase := do
  let w ← lawWidth
  weighted (pure default) [
    (6, do
      let op ← pick .add allBinOps
      let b ← shiftOrVal w op
      return .bin w op (← iflags) (← iflags) (← pval w) b),
    (2, return .icmp w (← pick .eq allPreds) (← pval w) (← pval w)),
    (3, do
      let w ← natIn 2 (max 2 w)
      if ← chance 50 then
        return .cast w (← natIn 1 (w - 1)) .trunc (← castFlags) (← castFlags) (← pval w)
      else
        return .cast w (← natIn (w + 1) (w + 40)) (← pick .zext [.sext]) (← castFlags)
          (← castFlags) (← pval w))]

instance : Arbitrary FlagCase := ⟨genFlagCase⟩

instance : Shrinkable FlagCase where
  shrink
    | .bin w op fl ex a b =>
      (shrinkPVal a).map (.bin w op fl ex · b) ++ (shrinkPVal b).map (.bin w op fl ex a ·) ++
        (if fl == {} then [] else [.bin w op {} ex a b])
    | .icmp w p a b => (shrinkPVal a).map (.icmp w p · b) ++ (shrinkPVal b).map (.icmp w p a ·)
    | .cast w v op fl ex a => (shrinkPVal a).map (.cast w v op fl ex ·)

def flagsLaw : FlagCase → Option String
  | .bin w op fl ex a b =>
    let more := op.eval (IFlags.union fl ex) a b
    let less := op.eval fl a b
    if more ⊑ less then none
    else some s!"{repr op} i{w}: with flags {repr more}, without {repr less}"
  | .icmp _ p a b =>
    let more := p.eval true a b
    let less := p.eval false a b
    if more ⊑ less then none else some s!"icmp samesign: {repr more}, plain: {repr less}"
  | .cast _ v op fl ex a =>
    let more := op.eval (CastFlags.union fl ex) v a
    let less := op.eval fl v a
    if more ⊑ less then none else some s!"{repr op}: with flags {repr more}, without {repr less}"

/-! ## `ops`: the operation table against the integer model -/

/-- The same operations, compared with `Pbt.Model`. Division and remainder are drawn half of the
time, with divisors biased towards `0` and `-1` and dividends towards `INT_MIN`. -/
def genOpCase : Gen FlagCase := do
  let w ← lawWidth
  weighted (pure default) [
    (5, do
      let op ← pick .udiv [.sdiv, .urem, .srem]
      let a ← weighted (pval w 20) [(3, pval w 20), (1, pure (.val (BitVec.intMin w)))]
      let b ← weighted (pval w 20) [(3, pval w 20), (1, pure (.val 0)), (1, pure (.val (-1)))]
      return .bin w op (← iflags) {} a b),
    (4, do
      let op ← pick .add allBinOps
      let b ← shiftOrVal w op
      return .bin w op (← iflags) {} (← pval w) b),
    (1, return .icmp w (← pick .eq allPreds) (← pval w) (← pval w)),
    (2, do
      let w ← natIn 2 (max 2 w)
      if ← chance 50 then
        return .cast w (← natIn 1 (w - 1)) .trunc (← castFlags) {} (← pval w)
      else
        return .cast w (← natIn (w + 1) (w + 40)) (← pick .zext [.sext]) (← castFlags) {}
          (← pval w))]

/-- The `ops` cases: `FlagCase`s from the division-heavy generator. -/
structure OpCase where
  c : FlagCase
  deriving Repr

instance : Inhabited OpCase := ⟨⟨default⟩⟩
instance : Arbitrary OpCase := ⟨OpCase.mk <$> genOpCase⟩
instance : Shrinkable OpCase where shrink o := (Shrinkable.shrink o.c).map OpCase.mk

/-- The table's outcome, read back into the model's vocabulary. -/
def runBin {w : Nat} (op : IBinOp) (fl : IFlags) (a b : PVal w) : Except String Model.R :=
  match (IBinOp.run op fl a b : Except Outcome (PVal w)) with
  | .error (.ub _) => .ok .ub
  | .error e => .error s!"unexpected outcome {repr e}"
  | .ok .poison => .ok .poison
  | .ok (.val x) => .ok (.val x.toNat)

def opsLaw (c : FlagCase) (poisonDividend : Bool := true) : Option String :=
  match c with
  | .bin w op fl _ a b =>
    let want := Model.bin w op fl (residue a) (residue b) poisonDividend
    match runBin op fl a b with
    | .error e => some e
    | .ok got => if got == want then none else
      some s!"{repr op} {repr fl} i{w}: semantics {repr got}, model {repr want}"
  | .icmp w p a b =>
    let want := (Model.icmp w false p (residue a) (residue b)).map (if · then 1 else 0)
    let got := residue (p.eval false a b)
    let want' := (Model.icmp w true p (residue a) (residue b)).map (if · then 1 else 0)
    let got' := residue (p.eval true a b)
    if got == want && got' == want' then none
    else some s!"icmp {repr p} i{w}: semantics {got}/{got'} (plain/samesign), model {want}/{want'}"
  | .cast w v op fl _ a =>
    let want := Model.cast op fl w v (residue a)
    let got := residue (op.eval fl v a)
    if got == want then none else some s!"{repr op} {repr fl} i{w} to i{v}: semantics {got}, model {want}"

/-! ## `freeze` -/

/-- A pointer leaf: poison, a pointer with provenance, or a bare address. -/
def genPPtr : Gen PPtr :=
  weighted (pure .poison) [
    (3, pure .poison),
    (2, return .val ⟨← natIn 0 5, BitVec.ofNat 64 (← bitsNat 64), []⟩),
    (1, return .noprov (BitVec.ofNat 64 (← bitsNat 64)))]

/-- A dynamic value of depth at most `d`: integer leaves (40% poison), pointer leaves, integer
vectors and aggregates. -/
def genVal : Nat → Gen Val
  | 0 => weighted (pure .unit) [
      (5, do let w ← lawWidth; return .int w (← pval w 40)),
      (2, return .ptr (← genPPtr)),
      (1, pure .unit)]
  | d + 1 => weighted (pure .unit) [
      (4, genVal 0),
      (2, do
        let w ← lawWidth
        let n ← natIn 0 4
        let mut lanes := #[]
        for _ in [0:n] do lanes := lanes.push (Val.int w (← pval w 40))
        return .vec lanes.toList),
      (2, do
        let n ← natIn 0 3
        let mut elts := #[]
        for _ in [0:n] do elts := elts.push (← genVal d)
        return .agg elts.toList)]

structure FreezeCase where
  v : Val
  choices : List Nat
  deriving Repr

instance : Inhabited FreezeCase := ⟨⟨.unit, []⟩⟩

instance : Arbitrary FreezeCase where
  arbitrary := do
    let v ← genVal 2
    let n ← natIn 0 12
    let mut cs := #[]
    for _ in [0:n] do cs := cs.push (← bitsNat 64)
    return ⟨v, cs.toList⟩

instance : Shrinkable FreezeCase where
  shrink c :=
    (match c.v with
      | .vec (x :: xs) | .agg (x :: xs) => [{ c with v := x }, { c with v := .agg xs }]
      | _ => []) ++
    (if c.choices.isEmpty then [] else [{ c with choices := [] }])

/-- The expected result of `freeze`, written from LangRef independently of `Val.freezeWith`: walk
the leaves left to right, leaf `k` takes choice `k` (truncated to its width) if it is poison;
a poison pointer becomes the chosen address without provenance. -/
def expectFreeze (cs : List Nat) : Val → StateM Nat Val
  | .int w a => do
    let k ← modifyGet fun k => (k, k + 1)
    return .int w (.val (match a with | .val x => x | .poison => BitVec.ofNat w (cs.getD k 0)))
  | .ptr p => do
    let k ← modifyGet fun k => (k, k + 1)
    return .ptr (match p with | .poison => .noprov (BitVec.ofNat 64 (cs.getD k 0)) | p => p)
  | .vec vs => .vec <$> vs.attach.mapM fun ⟨v, _⟩ => expectFreeze cs v
  | .agg vs => .agg <$> vs.attach.mapM fun ⟨v, _⟩ => expectFreeze cs v
  | .unit => pure .unit
  -- No case holds a byte value (the generator above makes none). The arm counts one position per
  -- byte and keeps the bytes, so a generated byte with a poison bit would fail the law, not pass.
  | .byte bs => do
    modify (· + bs.length)
    return .byte bs

/-- No poison leaf. -/
def noPoison : Val → Bool
  | .int _ (.val _) => true
  | .int _ .poison => false
  | .ptr .poison => false
  | .ptr _ => true
  | .vec vs | .agg vs => vs.attach.all fun ⟨v, _⟩ => noPoison v
  | .unit => true
  | .byte bs => bs.all (·.defined)

def freezeLaw (c : FreezeCase) : Option String :=
  let o : FreezeChoice := fun k w => BitVec.ofNat w (c.choices.getD k 0)
  let r := Val.freeze o c.v
  let want := (expectFreeze c.choices c.v).run' 0
  if !noPoison r then some s!"freeze returned a poison leaf: {repr r}"
  else if r != want then some s!"freeze returned {repr r}, expected {repr want}"
  else none

/-! ## `flag-bits`: the shift-back tests are LangRef's bit-level wording -/

inductive BitLaw where
  | shlNuw | shlNsw | lshrExact | ashrExact | truncNuw | truncNsw
  deriving Repr, DecidableEq, Inhabited

/-- `x` of width `w`, and the shift amount `y` or the truncation width `v`. -/
structure BitCase where
  law : BitLaw
  w : Nat
  x : BitVec w
  y : Nat
  deriving Repr

instance : Inhabited BitCase := ⟨⟨.shlNuw, 1, 0, 0⟩⟩

instance : Arbitrary BitCase where
  arbitrary := do
    let law ← pick .shlNuw [.shlNsw, .lshrExact, .ashrExact, .truncNuw, .truncNsw]
    let w ← natIn 2 (max 2 (← lawWidth))
    let y ← if law matches .truncNuw | .truncNsw then natIn 1 (w - 1) else shiftAmt w
    return ⟨law, w, ← bitVec w, y⟩

instance : Shrinkable BitCase where
  shrink c := if c.x == 0 then [] else [{ c with x := 0 }]

/-- Some `i < n` satisfies `p`. -/
def anyBelow (n : Nat) (p : Nat → Bool) : Bool := (List.range n).any p

def bitLaw (c : BitCase) : Option String :=
  let w := c.w
  let x := c.x
  let b (i : Nat) := x.getLsbD i
  let y := BitVec.ofNat w c.y
  let (code, langref) : Bool × Bool := match c.law with
    -- shl: "returns a poison value" if the amount is `≥ w`; `nuw`: "if it shifts out any non-zero
    -- bits"; `nsw`: "if it shifts out any bits that disagree with the resultant sign bit"
    -- (`LangRef c46feed:11697-11707`). The shifted-out bits are the top `y` bits of `x`.
    | .shlNuw => (IBinOp.poisonCond .shl { nuw := true } x y,
        w ≤ y.toNat || anyBelow y.toNat fun i => b (w - 1 - i))
    | .shlNsw => (IBinOp.poisonCond .shl { nsw := true } x y,
        w ≤ y.toNat || anyBelow y.toNat fun i => b (w - 1 - i) != (x <<< y.toNat).msb)
    -- lshr/ashr `exact`: "if any of the bits shifted out are non-zero", the low `y` bits.
    | .lshrExact => (IBinOp.poisonCond .lshr { exact := true } x y,
        w ≤ y.toNat || anyBelow y.toNat b)
    | .ashrExact => (IBinOp.poisonCond .ashr { exact := true } x y,
        w ≤ y.toNat || anyBelow y.toNat b)
    -- trunc to `v = c.y`: `nuw` "any of the truncated bits are non-zero", `nsw` "any of the
    -- truncated bits are not the same as the top bit of the truncation result"
    -- (`LangRef c46feed:13136-13139`). The truncated bits are bits `v ..< w`.
    | .truncNuw => (CastOp.poisonCond .trunc { nuw := true } c.y x,
        anyBelow (w - c.y) fun i => b (c.y + i))
    | .truncNsw => (CastOp.poisonCond .trunc { nsw := true } c.y x,
        anyBelow (w - c.y) fun i => b (c.y + i) != b (c.y - 1))
  if code == langref then none
  else some s!"{repr c.law}: poisonCond says {code}, LangRef's wording says {langref}"

/-! ## `intrinsics`: docstring claims of `IR/Value/Intrinsic.lean` -/

inductive IntrLaw where
  | bswap | fshl | fshr | uaddSat | usubSat | saddSat | ssubSat | ushlSat | sshlSat
  deriving Repr, DecidableEq, Inhabited

structure IntrCase where
  law : IntrLaw
  w : Nat
  x : BitVec w
  y : BitVec w
  z : BitVec w
  deriving Repr

instance : Inhabited IntrCase := ⟨⟨.bswap, 8, 0, 0, 0⟩⟩

instance : Arbitrary IntrCase where
  arbitrary := do
    let law ← pick .bswap [.fshl, .fshr, .uaddSat, .usubSat, .saddSat, .ssubSat, .ushlSat, .sshlSat]
    let w ← if law == .bswap then pick 16 [8, 24, 32, 48, 64, 128] else natIn 1 (← lawWidth)
    let y ← if law matches .ushlSat | .sshlSat then BitVec.ofNat w <$> shiftAmt w else bitVec w
    return ⟨law, w, ← bitVec w, y, BitVec.ofNat w (← weighted (bitsNat w) [(1, bitsNat w),
      (1, natIn 0 (3 * w))])⟩

instance : Shrinkable IntrCase where
  shrink c := (if c.x == 0 then [] else [{ c with x := 0 }]) ++
    (if c.y == 0 then [] else [{ c with y := 0 }])

/-- Clamp to the unsigned / signed range of width `w`. -/
def clampU (w : Nat) (i : Int) : Nat := if i < 0 then 0 else if 2 ^ w ≤ i then 2 ^ w - 1 else i.toNat
def clampS (w : Nat) (i : Int) : Nat :=
  Model.norm w (max (-(2 ^ (w - 1) : Int)) (min (2 ^ (w - 1) - 1) i))

def intrLaw (c : IntrCase) : Option String :=
  let w := c.w
  let (x, y, z) := (c.x.toNat, c.y.toNat, c.z.toNat)
  let (sx, sy) := (Model.sgn w x, Model.sgn w y)
  let res {v : Nat} (a : PVal v) : Option Nat := match a with | .val r => some r.toNat | .poison => none
  let bin (f : IBinIntr) := res (f.eval (.val c.x) (.val c.y))
  let check (got want : Option Nat) : Option String :=
    if got == want then none else some s!"{repr c.law} i{w}: semantics {got}, model {want}"
  match c.law with
  | .bswap =>
    let r := (BitVec.bswap c.x).toNat
    let n := w / 8
    let bad := (List.range n).filter fun i => (r / 2 ^ (8 * i)) % 256 != (x / 2 ^ (8 * (n - 1 - i))) % 256
    let back := BitVec.bswap (BitVec.bswap c.x)
    if !bad.isEmpty then some s!"bswap i{w}: bytes {bad} misplaced (result {r})"
    else if back != c.x then some s!"bswap i{w} is not an involution"
    else none
  -- `fshl`: "the first two values are concatenated as { %a : %b } (%a is the most significant
  -- bits of the wide value), the combined value is shifted left, and the most significant bits
  -- are extracted"; the shift amount is taken modulo the width (`LangRef c46feed:18900-18907`).
  | .fshl => check (some (FunnelDir.bits .left c.x c.y c.z).toNat)
      (some ((x * 2 ^ w + y) * 2 ^ (z % w) / 2 ^ w % 2 ^ w))
  | .fshr => check (some (FunnelDir.bits .right c.x c.y c.z).toNat)
      (some ((x * 2 ^ w + y) / 2 ^ (z % w) % 2 ^ w))
  | .uaddSat => check (bin .uaddSat) (some (clampU w (x + y)))
  | .usubSat => check (bin .usubSat) (some (clampU w ((x : Int) - y)))
  | .saddSat => check (bin .saddSat) (some (clampS w (sx + sy)))
  | .ssubSat => check (bin .ssubSat) (some (clampS w (sx - sy)))
  -- "If `b` is (statically or dynamically) equal to or larger than the integer bit width of the
  -- arguments, the result is a poison value" (`LangRef c46feed:19592-19594`).
  | .ushlSat => check (bin .ushlSat) (if w ≤ y then none else some (clampU w (x * 2 ^ y)))
  | .sshlSat => check (bin .sshlSat) (if w ≤ y then none else some (clampS w (sx * 2 ^ y)))

end Pbt.Value
