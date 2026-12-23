import LLVM2Lean.IR.Sem.Operand
import LLVM2Lean.IR.Value.Float
import FVM.Core.Choice.Decoders
import FVM.Core.Choice.Partial

/-!
# Floating-point instructions

(docs: floating point, "Floating-point results as choices"; floating point, "Floating-point
instructions")

The steps of `fadd` … `frem`, `fneg`, `fcmp`, the FP conversions, `llvm.fma` and `llvm.fmuladd`
on values that are bits (`Val.int f.width`), computed by the value layer (`IR.Value.Float`).

* **Candidates.** A floating-point math operation has a list of allowed results, its candidates:
  the IEEE result alone, or LangRef's NaNs when IEEE gives a NaN (`FP.Res.cands`,
  `LangRef c46feed:4373-4388`). The empty list encodes a poison result. `pick` resolves them with
  an internal choice (`decCand`, onto the list, index 0 the default) read as `FpCfg.reads` says.
* **Value flags** (`LangRef c46feed:4469-4482`): `nnan`/`ninf` make the result poison when an
  operand or a candidate is a NaN, resp. an infinity; `nsz` lets each zero operand take either
  sign ("the sign bit of 0.0 or -0.0 input operands can be non-deterministically flipped"), so the
  candidates are those of every choice of signs, the operands as written first (`nszOpd`). The
  flip changes more than the sign of a zero result: `fdiv nsz 1.0, -0.0` is `-∞` or `+∞`.
* **Poison** operands give poison, before any flag, except that a contraction reads its product's
  operands, not the product, and may give its fused result (`Contraction.cands`).
* `fneg` is a bit operation, not a math operation (`LangRef c46feed:4367-4370`): no NaN choice,
  and on every format; with a flag it reads the classes, which `x86_fp80` lacks.
* `fcmp`: only `nnan` and `ninf` act; the other flags "have no effect on its semantics"
  (`LangRef c46feed:13971-13974`).
* Conversions: `fptrunc`/`fpext` are math operations (`FP.fpcast`); `fptoui`/`fptosi` are poison
  on NaN, infinities and values that do not fit (`LangRef c46feed:13344-13346`, `:13381-13383`);
  `uitofp`/`sitofp` round to nearest, ties to even, never NaN; `uitofp nneg` of a negative value
  is poison (`LangRef c46feed:13429-13430`); under `nsz` the zero of an input `0` takes either sign
  (`LangRef c46feed:13432-13433`, `:13476-13477`), a rule of its own: the integer operand has no
  sign to flip. Only with `nsz` is there a choice (`itofpCands`, through `pick`); without it the
  result is exact (`itofpVal`) and reads nothing, as `fcmp`.
* `llvm.fma` is IEEE's `fusedMultiplyAdd` (`LangRef c46feed:17882-17885`); `llvm.fmuladd` is
  `either` fused or unfused, unfused at index 0 (`LangRef c46feed:20261-20265`), the unfused
  result taken over every candidate of the product.
* **Contractions** (`contract`, `LangRef c46feed:4539-4543`): an `fadd`, `fsub` or `fmul` the front
  end found a fusable pattern for carries it (`Contraction`, the set in `Frontend/Elab/Func.lean`,
  "Contraction"). Its result is `either` its own (index 0) or one contraction's: `fma` of the
  contraction's operands, rounded once, under the join of the pattern's value flags
  (`contrCands`). The flag is a permission, so the separately rounded result stays a choice and a
  proof covers both what LLVM fuses and what it leaves (`fbinCVal`).
* `x86_fp80` (`FTy.arith` false) has no arithmetic here: the front end refuses it
  (`Elab.fpFormat`, `Elab.elabFCast`), and a step that meets it answers `unsupported`.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H]

/-! ## Choosing among candidates -/

section
variable [Who]

/-- Candidate `n` of `cs`, cyclically (`decList`, index 0 the default); poison for the empty list,
the encoding of a poison result. The decoder of a floating-point result (docs: floating point,
"Floating-point results as choices"): onto `cs` (`decCand_surj`), and landing in it
(`decCand_mem`). -/
def decCand {w : Nat} : List (BitVec w) → Nat → PVal w
  | [], _ => .poison
  | d :: ds, n => .val (decList d ds n)

end

theorem decCand_mem {w : Nat} {cs : List (BitVec w)} {n : Nat} {x : BitVec w}
    (h : decCand cs n = .val x) : x ∈ cs := by
  cases cs with
  | nil => cases h
  | cons d ds => cases h; exact decList_mem d ds n

theorem decCand_surj {w : Nat} {cs : List (BitVec w)} {x : BitVec w} (h : x ∈ cs) :
    ∃ n, decCand cs n = .val x := by
  cases cs with
  | nil => cases h
  | cons d ds => obtain ⟨n, hn⟩ := decList_surj h; exact ⟨n, by rw [← hn]; rfl⟩

/-- The empty list decodes to poison at every answer. -/
@[simp] theorem decCand_nil {w : Nat} (n : Nat) : decCand ([] : List (BitVec w)) n = .poison := by
  simp [decCand]

section
variable [Who]

/-- Resolve the candidates `cs` of a result: one internal choice (`decCand`) when the set has two
elements or more, or always under `FpReads.always`; otherwise the only candidate, or poison. -/
def pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) : MG H (PVal w) :=
  if fp.reads == .always || 2 ≤ cs.length then FVM.decode .int (decCand cs)
  else pure (decCand cs 0)

/-! ## Candidates under the value flags -/

/-- The values `nsz` allows for an operand `x`: `x`, and its negation when `x` is a zero. -/
def nszOpd (fl : FFlags) (f : FTy) (x : BitVec f.width) : List (BitVec f.width) :=
  if fl.nsz && FP.isZero f x then [x, FP.fneg x] else [x]

/-- The candidates of the results `rs` (one per choice of `nsz` signs) under the value flags: none
(poison) if `nnan` and an operand (`opNaN`) or a result is a NaN, or `ninf` and an operand
(`opInf`) or a candidate is an infinity; else every candidate, once, in order. -/
def flagCands (fl : FFlags) (f : FTy) (opNaN opInf : Bool) (rs : List (FP.Res f.width)) :
    List (BitVec f.width) :=
  if fl.nnan && (opNaN || rs.any (·.isNaN)) ||
      fl.ninf && (opInf || rs.any fun r => r.cands.any (FP.isInf f)) then []
  else (rs.flatMap (·.cands)).eraseDups

/-- The candidates of `op x y`. -/
def fbinCands (nd : NanDefault) (op : FBinOp) (fl : FFlags) (f : FTy) (x y : BitVec f.width) :
    List (BitVec f.width) :=
  flagCands fl f (FP.isNaN f x || FP.isNaN f y) (FP.isInf f x || FP.isInf f y)
    ((nszOpd fl f x).flatMap fun x' => (nszOpd fl f y).map fun y' => op.bits nd f x' y')

/-- The candidates of `fneg x`: its negations, under the flags (no NaN choice). -/
def fnegCands (fl : FFlags) (f : FTy) (x : BitVec f.width) : List (BitVec f.width) :=
  if fl.nnan && FP.isNaN f x || fl.ninf && FP.isInf f x then []
  else (nszOpd fl f x).map FP.fneg

/-- The candidates of `fptrunc`/`fpext` from `s` to `d`. -/
def fpcastCands (nd : NanDefault) (fl : FFlags) (s d : FTy) (x : BitVec s.width) :
    List (BitVec d.width) :=
  flagCands fl d (FP.isNaN s x) (FP.isInf s x) ((nszOpd fl s x).map (FP.fpcast nd s d))

/-- `uitofp`/`sitofp` (`signed`) of `x` to `d` without `nsz`: the value rounded, poison under `nneg`
(`nn`) on a negative `x` or `ninf` on an infinite value. -/
def itofpVal (signed nn : Bool) (fl : FFlags) (d : FTy) {w : Nat} (x : BitVec w) : PVal d.width :=
  let r := FP.itofp signed d x
  if nn && x.msb || fl.ninf && FP.isInf d r then .poison else .val r

/-- The candidates of `uitofp nsz`/`sitofp nsz`: those of `itofpVal` (none for poison), and for an
input `0` both zeros, `+0` first (`LangRef c46feed:13432-13433`, `:13476-13477`: "the sign bit of
the result is non-deterministic"). -/
def itofpCands (signed nn : Bool) (fl : FFlags) (d : FTy) {w : Nat} (x : BitVec w) :
    List (BitVec d.width) :=
  match itofpVal signed nn fl d x with
  | .poison => []
  | .val r => if x == 0 then [r, FP.fneg r] else [r]

/-- The candidates of `fma x y z`. -/
def fmaCands (nd : NanDefault) (f : FTy) (x y z : BitVec f.width) : List (BitVec f.width) :=
  (FP.fma nd f x y z).cands

/-- The candidates of `fmul` then `fadd`: the sum over every candidate of the product. -/
def mulAddCands (nd : NanDefault) (f : FTy) (x y z : BitVec f.width) : List (BitVec f.width) :=
  ((FBinOp.fmul.bits nd f x y).cands.flatMap fun p => (FBinOp.fadd.bits nd f p z).cands).eraseDups

/-! ## `nofpclass` -/

/-- One leaf under `nofpclass(mask)` on format `f`: poison if its bits are in an excluded class. -/
def noFPClassLeaf (f : FTy) (mask : BitVec 10) : Val → Val
  | .int w (.val x) =>
    if h : w = f.width then
      if FP.isClass mask f (h ▸ x) then .int w .poison else .int w (.val x)
    else .int w (.val x)
  | v => v

/-- `nofpclass(mask)` on a value of format `f` or a vector of it (the attribute,
`LangRef c46feed:1748-1750`, and `!nofpclass` on a load, `:7886-7910`): a value in an excluded class
is poison, lane by lane; `none` keeps the value. Other shapes are kept: the checker allows the mask
only on a format whose classes the value layer decides (`FTy.arith`, not `x86_fp80`) or a vector of
one (`ParamAttrs.okFor`, `ValMd.okFor`). -/
def Val.noFPClass : Option (FTy × BitVec 10) → Val → Val
  | none, v => v
  | some (f, mask), .vec vs => .vec (vs.map (noFPClassLeaf f mask))
  | some (f, mask), v => noFPClassLeaf f mask v

end

@[simp] theorem Val.noFPClass_none (v : Val) : Val.noFPClass none v = v := rfl

@[simp] theorem Val.noFPClass_ptr (c : Option (FTy × BitVec 10)) (p : PPtr) :
    Val.noFPClass c (.ptr p) = .ptr p := by
  rcases c with _ | ⟨f, mask⟩ <;> rfl

@[simp] theorem Val.noFPClass_unit (c : Option (FTy × BitVec 10)) :
    Val.noFPClass c .unit = .unit := by
  rcases c with _ | ⟨f, mask⟩ <;> rfl

section
variable [Who]

/-- A value of format `f` in class `i` of LangRef's test mask (`FP.classIdx`,
`LangRef c46feed:1772-1791`): the signalling NaN with payload 1, the preferred NaN, `−∞`, the
negative smallest normal, the negative smallest subnormal, `−0`, `+0`, the smallest subnormal, the
smallest normal, `+∞`. -/
def fpClassRep (f : FTy) (i : Fin 10) : BitVec f.width :=
  let inf := BitVec.ofNat f.width ((2 ^ f.expBits - 1) * 2 ^ f.fracBits)
  let norm := BitVec.ofNat f.width (2 ^ f.fracBits)
  let sub := BitVec.ofNat f.width 1
  match i.val with
  | 0 => inf ||| sub
  | 1 => FP.preferredNaN f
  | 2 => FP.fneg inf
  | 3 => FP.fneg norm
  | 4 => FP.fneg sub
  | 5 => FP.signMask f.width
  | 6 => 0
  | 7 => sub
  | 8 => norm
  | _ => inf

/-- A value of format `f` that `nofpclass(mask)` allows: the first class outside `mask` in the
mask's order, starting at `+0` and wrapping (`+0`, positive subnormal, positive normal, `+∞`, the
NaNs, `−∞`, negative normal, negative subnormal, `−0`), as `fpClassRep`; `none` when `mask`
excludes every class (`nofpclass(all)`). The value found is outside `mask` whatever `fpClassRep`
gives (`noFPClassAllowed_ok`). -/
def noFPClassAllowed (f : FTy) (mask : BitVec 10) : Option (BitVec f.width) :=
  (([6, 7, 8, 9, 0, 1, 2, 3, 4, 5] : List (Fin 10)).map (fpClassRep f)).find?
    (!FP.isClass mask f ·)

end

theorem noFPClassAllowed_ok {f : FTy} {mask : BitVec 10} {x : BitVec f.width}
    (h : noFPClassAllowed f mask = some x) : FP.isClass mask f x = false := by
  have := List.find?_some h
  simpa using this

/-! ## The steps -/

section
variable [Who]

/-- `fadd` … `frem` on format `f`. -/
def fbinVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (a b : Val) : MG H Val := do
  if !f.arith then unsupported "floating-point arithmetic on x86_fp80"
  let x ← a.asInt f.width
  let y ← b.asInt f.width
  let cs := match x, y with
    | .val x, .val y => fbinCands fp.nan op fl f x y
    | _, _ => []
  return .int f.width (← pick fp cs)

/-- `fneg` on format `f`. -/
def fnegVal (fp : FpCfg) (fl : FFlags) (f : FTy) (a : Val) : MG H Val := do
  if !f.arith && (fl.nnan || fl.ninf || fl.nsz) then
    unsupported "fast-math flags on fneg of x86_fp80"
  let x ← a.asInt f.width
  let cs := match x with
    | .val x => fnegCands fl f x
    | .poison => []
  return .int f.width (← pick fp cs)

/-- `fcmp` on format `f`: an `i1`, poison under `nnan`/`ninf` on a NaN/infinite operand. -/
def fcmpVal (p : FCmpPred) (fl : FFlags) (f : FTy) (a b : Val) : MG H Val := do
  if !f.arith then unsupported "fcmp on x86_fp80"
  let x ← a.asInt f.width
  let y ← b.asInt f.width
  return .int 1 <| match x, y with
    | .val x, .val y =>
      if fl.nnan && (FP.isNaN f x || FP.isNaN f y) || fl.ninf && (FP.isInf f x || FP.isInf f y)
      then .poison
      else .val (BitVec.ofBool (p.bits f x y))
    | _, _ => .poison

/-- An FP conversion from `src` to `dst` (`Inst.fcast`). -/
def fcastVal (fp : FpCfg) (op : FCastOp) (fl : FFlags) (nneg : Bool) (src dst : Ty) (v : Val) :
    MG H Val :=
  match op, src, dst with
  | .fptrunc, .fp s, .fp d | .fpext, .fp s, .fp d => do
    if !s.arith || !d.arith then unsupported "floating-point conversion of x86_fp80"
    let x ← v.asInt s.width
    let cs := match x with
      | .val x => fpcastCands fp.nan fl s d x
      | .poison => []
    return .int d.width (← pick fp cs)
  | .fptoui, .fp s, .int w | .fptosi, .fp s, .int w => do
    if !s.arith then unsupported "floating-point conversion of x86_fp80"
    let x ← v.asInt s.width
    return .int w <| match x with
      | .val x => match FP.fptoi (op == .fptosi) w s x with
        | some r => .val r
        | none => .poison
      | .poison => .poison
  | .uitofp, .int w, .fp d | .sitofp, .int w, .fp d => do
    if !d.arith then unsupported "floating-point conversion to x86_fp80"
    let x ← v.asInt w
    if fl.nsz then
      let cs := match x with
        | .val x => itofpCands (op == .sitofp) (nneg && op == .uitofp) fl d x
        | .poison => []
      return .int d.width (← pick fp cs)
    return .int d.width <| match x with
      | .val x => itofpVal (op == .sitofp) (nneg && op == .uitofp) fl d x
      | .poison => .poison
  | _, _, _ => throwIllFormed "floating-point conversion: types"

/-- `llvm.fma` at the result type `t`. -/
def fmaVal (fp : FpCfg) (t : Ty) (a b c : Val) : MG H Val :=
  match t with
  | .fp f => do
    if !f.arith then unsupported "llvm.fma on x86_fp80"
    let x ← a.asInt f.width
    let y ← b.asInt f.width
    let z ← c.asInt f.width
    let cs := match x, y, z with
      | .val x, .val y, .val z => fmaCands fp.nan f x y z
      | _, _, _ => []
    return .int f.width (← pick fp cs)
  | _ => throwIllFormed "llvm.fma: signature"

/-- `llvm.fmuladd` at the result type `t`: `either` the fused or the unfused result, unfused at
index 0; under `FpReads.several` no choice when both have the same candidates. -/
def fmuladdVal (fp : FpCfg) (t : Ty) (a b c : Val) : MG H Val :=
  match t with
  | .fp f => do
    if !f.arith then unsupported "llvm.fmuladd on x86_fp80"
    let x ← a.asInt f.width
    let y ← b.asInt f.width
    let z ← c.asInt f.width
    let (fused, unfused) := match x, y, z with
      | .val x, .val y, .val z => (fmaCands fp.nan f x y z, mulAddCands fp.nan f x y z)
      | _, _, _ => ([], [])
    if fp.reads == .several && fused == unfused then return .int f.width (← pick fp unfused)
    FVM.either .int (do return .int f.width (← pick fp fused))
      (do return .int f.width (← pick fp unfused))
  | _ => throwIllFormed "llvm.fmuladd: signature"

/-! ## Contractions (`contract`) -/

/-- The candidates of an operand of a contraction of an instruction of format `f`, read in `ρ`:
`none` for poison; otherwise the value read at its format, widened to `f` (`FP.fpcast`: the value
itself, or LangRef's NaNs for a NaN), and negated when `neg`. -/
def FmaOpd.read (nd : NanDefault) (f : FTy) (ρ : Env) (o : FmaOpd) :
    MG H (Option (List (BitVec f.width))) := do
  let v ← o.o.eval ρ
  let xs : Option (List (BitVec f.width)) ← match o.src with
    | none => do
      match ← v.asInt f.width with
      | .val x => pure (some [x])
      | .poison => pure none
    | some s => do
      if !s.arith then unsupported "contraction through fpext from x86_fp80"
      match ← v.asInt s.width with
      | .val x => pure (some (FP.fpcast nd s f x).cands)
      | .poison => pure none
  return xs.map fun l => if o.neg then l.map FP.fneg else l

/-- Whether contraction `c` applies in `ρ`: `some true` without a guard or when the guard's `i1`
has the value required, `some false` when it has the other, `none` when it is poison. -/
def Contraction.holds (ρ : Env) (c : Contraction) : MG H (Option Bool) :=
  match c.guard with
  | none => pure (some true)
  | some (g, b) => do
    match ← (← g.eval ρ).asInt 1 with
    | .val x => pure (some (x.msb == b))
    | .poison => pure none

/-- The candidates of `fma(x, y, z)` over every candidate of each operand (`xs`, `ys`, `zs`), under
the value flags `fl`: `nsz` lets each zero operand take either sign, `nnan`/`ninf` make the result
poison when an operand or a candidate is a NaN, resp. an infinity (`flagCands`). -/
def contrCands (nd : NanDefault) (fl : FFlags) (f : FTy) (xs ys zs : List (BitVec f.width)) :
    List (BitVec f.width) :=
  let ops := xs ++ ys ++ zs
  let nz (l : List (BitVec f.width)) := l.flatMap (nszOpd fl f)
  flagCands fl f (ops.any (FP.isNaN f)) (ops.any (FP.isInf f))
    ((nz xs).flatMap fun x => (nz ys).flatMap fun y => (nz zs).map fun z => FP.fma nd f x y z)

/-- A contraction LLVM may form that the semantics makes no claim on (`Contraction.refused`). -/
def contractionRefused : String :=
  "unsupported floating-point contraction LLVM may form: through an instruction without contract \
    (LangRef requires the flag on every instruction of the expression), through a phi without \
    contract, through a phi whose product the semantics does not read there, through two phis \
    or select arms (the semantics guards a contraction once), or through memory or a call (the \
    semantics does not follow a product there)"

/-- The candidates of contraction `c` of an instruction of format `f` whose own candidates are
`own`, in `ρ`: the fused multiply-add's (`contrCands`) when it applies, `own` when its guard reads
the other way, none (poison) when the guard or an operand is poison. A refused contraction
(`Contraction.refused`) is `unsupported` where its guard holds, before any operand is read, and
gives `own` elsewhere. -/
def Contraction.cands (nd : NanDefault) (f : FTy) (ρ : Env) (own : List (BitVec f.width))
    (c : Contraction) : MG H (List (BitVec f.width)) := do
  if c.refused then
    match ← c.holds ρ with
    | some true => unsupported contractionRefused
    | _ => return own
  let xs ← c.a.read nd f ρ
  let ys ← c.b.read nd f ρ
  let zs ← c.c.read nd f ρ
  match ← c.holds ρ with
  | none => return []
  | some false => return own
  | some true => return match xs, ys, zs with
    | some xs, some ys, some zs => contrCands nd c.fl f xs ys zs
    | _, _, _ => []

/-- Alternative `n` of `alts`, cyclically; the empty list (poison) for no alternative. The decoder
of the choice among contractions (docs: floating point, "Floating-point results as choices"): onto
`alts`. -/
def decAlt {w : Nat} (alts : List (List (BitVec w))) (n : Nat) : List (BitVec w) :=
  (alts[n % alts.length]?).getD []

/-- One of the candidate lists `alts`: an internal choice (`decAlt`) when there are two or more,
else the only one. The count is the instruction's, so programs of the same shape read the same
positions. -/
def pickAlt {w : Nat} (alts : List (List (BitVec w))) : MG H (List (BitVec w)) :=
  if 2 ≤ alts.length then FVM.decode .int (decAlt alts) else pure (decAlt alts 0)

/-- `fadd` … `frem` with the contractions `cs` (`Inst.fbin`'s `contr`), read in `ρ`: `fbinVal`
without one; with some, `either` a contraction's candidates (one chosen by `pickAlt`) or the
instruction's own (`fbinCands`), own at index 0. Under `FpReads.several` there is no choice when
every contraction has the instruction's own candidates. -/
def fbinCVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (cs : List Contraction) (ρ : Env)
    (a b : Val) : MG H Val :=
  match cs with
  | [] => fbinVal fp op fl f a b
  | c :: cs => do
    if !f.arith then unsupported "floating-point arithmetic on x86_fp80"
    let x ← a.asInt f.width
    let y ← b.asInt f.width
    let own := match x, y with
      | .val x, .val y => fbinCands fp.nan op fl f x y
      | _, _ => []
    let fused ← (c :: cs).mapM (·.cands fp.nan f ρ own)
    if fp.reads == .several && fused.all (· == own) then return .int f.width (← pick fp own)
    FVM.either .int (do return .int f.width (← pick fp (← pickAlt fused)))
      (do return .int f.width (← pick fp own))

end

/-- Without a contraction the step is `fbinVal`. -/
@[simp] theorem fbinCVal_nil {w : Who} (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (ρ : Env)
    (a b : Val) : (fbinCVal fp op fl f [] ρ a b : MG H Val) = fbinVal fp op fl f a b := rfl

end LLVM2Lean.IR
