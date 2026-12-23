import LLVM2Lean.IR.Value.Lanes
import LLVM2Lean.IR.Outcome

/-!
# Dynamic values: typing, the typed-op bridge, refinement, `freeze`

(docs: types and values, "Dynamic values and typed operations")

The environment, memory and the call boundary hold dynamic `Val`s; instruction semantics are typed
(`PVal w`). This file joins the two.

* **Typing** `Val.hasTy v t`, decidable, by mutual structural recursion so that `decide` evaluates
  it: `int w` holds `PVal w`; a floating-point value is its bits, `int (FTy.width f)` (docs:
  floating point, "Values are their bits"); vectors and arrays hold their element type element-wise,
  structs field-wise; `void` is `unit`.
* **Bridge** `Val.asInt w : Val → m (PVal w)`, in any monad with `Outcome` exceptions. A width or
  shape mismatch is `illFormed`, which the checker's soundness theorem rules out (docs: types and
  values, "Dynamic values and typed operations"). The `@[simp]` lemma `asInt_int` removes the width
  check on well-typed reads, the measured fix for `¬32 = 32 ⊢ False` VCs (docs: types and values,
  "Dynamic values and typed operations").
* **Typed ops on `Val`**: `Val.binOp`, `icmp`, `cast`, `select`, the same code for scalars and
  vectors (lane-wise, any lane UB ⇒ UB, `LangRef c46feed:11435-11436`).
* **Constants** `Val.poisonOf t` and `Val.zeroOf t` (`zeroinitializer`).
* **Refinement** `Val.Refines` (`⊑`), pointwise: scalars by `PVal.Refines`, pointers poison-below,
  vectors and aggregates element-wise (LangRef: "An aggregate value or vector is well defined if its
  elements are well defined", `LangRef c46feed:5597`). Monotonicity of the vector lift and of `freeze`.
* **`freeze`** on any value, element-wise (`LangRef c46feed:14121`), with an explicit choice source
  that is read at one position per scalar leaf; the relation `Val.FreezeRel` of its legal results,
  for which `freezeWith` is sound and complete.
-/

namespace LLVM2Lean.IR
open FVM

open PVal

/-! ## Typing -/

mutual
/-- `v.hasTy t`: the dynamic value `v` is a value of type `t`. -/
def Val.hasTy : Val → Ty → Bool
  | .int w _, .int w' => w == w'
  | .int w _, .fp f => w == f.width
  | .ptr _, .ptr _ => true
  | .byte bs, .byte w => bs.length == (w + 7) / 8
  | .vec vs, .vec n t => vs.length == n && Val.allHaveTy vs t
  | .agg vs, .arr n t => vs.length == n && Val.allHaveTy vs t
  | .agg vs, .struct _ ts => Val.haveTys vs ts
  | .unit, .void => true
  | _, _ => false
/-- Every element of `vs` has type `t`. -/
def Val.allHaveTy : List Val → Ty → Bool
  | [], _ => true
  | v :: vs, t => v.hasTy t && Val.allHaveTy vs t
/-- The elements of `vs` have the types `ts`, position by position. -/
def Val.haveTys : List Val → List Ty → Bool
  | [], [] => true
  | v :: vs, t :: ts => v.hasTy t && Val.haveTys vs ts
  | _, _ => false
end

@[simp] theorem Val.hasTy_int_int (w w' : Nat) (x : PVal w) : (Val.int w x).hasTy (.int w') = (w == w') := by
  simp [Val.hasTy]

/-! ## Constants -/

/-- What a constant puts in each scalar leaf: an `iN` value for each width, a pointer. -/
structure Leaves where
  int : (w : Nat) → PVal w
  ptr : PPtr

mutual
/-- The constant of type `t` with the leaves `l`: the shape of `t`, `l.int` at every integer and
floating-point leaf (FP values are bits, docs: floating point, "Values are their bits"), `l.ptr` at
every pointer, and the bits of `l.int N` at a byte type `bN` (a `bN` constant is "strictly
equivalent" to the integer one, `LangRef c46feed:5207-5209`). `void` has no value; its slot holds
`unit`. -/
def Val.fill (l : Leaves) : Ty → Val
  | .void => .unit
  | .int w => .int w (l.int w)
  | .byte w => .byte (match l.int w with
    | .val x => Bytes.ofRaw ((w + 7) / 8) x.toNat 0
    | .poison => Byte.poisons ((w + 7) / 8))
  | .fp f => .int f.width (l.int f.width)
  | .ptr _ => .ptr l.ptr
  | .vec n t => .vec (List.replicate n (Val.fill l t))
  | .arr n t => .agg (List.replicate n (Val.fill l t))
  | .struct _ ts => .agg (Val.fillList l ts)
def Val.fillList (l : Leaves) : List Ty → List Val
  | [] => []
  | t :: ts => Val.fill l t :: Val.fillList l ts
end

/-- The poison value of a type: poison in every scalar leaf. -/
def Val.poisonOf : Ty → Val := Val.fill ⟨fun _ => .poison, .poison⟩

/-- The zero value of a type (`zeroinitializer`, which "can be used to zero initialize a value to
zero of *any* type", `LangRef c46feed:5325-5329`): zero bits in every scalar leaf, the null pointer
(`null`, `LangRef c46feed:5223`) in every pointer leaf. -/
def Val.zeroOf : Ty → Val := Val.fill ⟨fun _ => .val 0, .val Ptr.null⟩

mutual
/-- Every constant has its type. -/
theorem Val.fill_hasTy (l : Leaves) : ∀ t : Ty, (Val.fill l t).hasTy t = true
  | .void | .ptr _ => rfl
  | .int w => by simp [Val.fill]
  | .byte w => by simp only [Val.fill, Val.hasTy]; split <;> simp
  | .fp f => by simp [Val.fill, Val.hasTy]
  | .vec n t | .arr n t => by
    simp only [Val.fill, Val.hasTy, List.length_replicate, BEq.rfl, Bool.true_and]
    exact Val.allHaveTy_replicate l n t
  | .struct _ ts => by simp only [Val.fill, Val.hasTy]; exact Val.haveTys_fillList l ts
theorem Val.allHaveTy_replicate (l : Leaves) :
    ∀ (n : Nat) (t : Ty), Val.allHaveTy (List.replicate n (Val.fill l t)) t = true
  | 0, _ => rfl
  | n + 1, t => by
    simp only [List.replicate_succ, Val.allHaveTy, Bool.and_eq_true]
    exact ⟨Val.fill_hasTy l t, Val.allHaveTy_replicate l n t⟩
theorem Val.haveTys_fillList (l : Leaves) : ∀ ts : List Ty, Val.haveTys (Val.fillList l ts) ts = true
  | [] => rfl
  | t :: ts => by
    simp only [Val.fillList, Val.haveTys, Bool.and_eq_true]
    exact ⟨Val.fill_hasTy l t, Val.haveTys_fillList l ts⟩
end

theorem Val.poisonOf_hasTy (t : Ty) : (Val.poisonOf t).hasTy t = true := Val.fill_hasTy _ t
theorem Val.zeroOf_hasTy (t : Ty) : (Val.zeroOf t).hasTy t = true := Val.fill_hasTy _ t

/-- The element type of a vector type (and the type itself otherwise). -/
def Ty.elt : Ty → Ty
  | .vec _ t => t
  | t => t

/-! ## The typed-op bridge -/

section bridge

variable {m : Type → Type} [Monad m] [MonadExceptOf Outcome m]

/-- An `illFormed` outcome: a dynamic check the checker guarantees never fails. -/
def throwIllFormed {α : Type} (what : String) : m α := throwThe Outcome (.illFormed what)

/-- Read an `iN` operand. A width or shape mismatch is ill-formed. -/
def Val.asInt (w : Nat) : Val → m (PVal w)
  | .int w' x => if h : w' = w then pure (h ▸ x) else throwIllFormed "int: width mismatch"
  | _ => throwIllFormed "int: not an integer"

/-- **The bridge lemma** (docs: types and values, "Dynamic values and typed operations"): reading a
well-typed `iN` operand is `pure`, with no width-check VC left. -/
@[simp] theorem Val.asInt_int (w : Nat) (x : PVal w) : Val.asInt (m := m) w (.int w x) = pure x := by
  simp [Val.asInt]

/-- Read the lanes of a vector of `iN`. -/
def Val.asIntLanes (w : Nat) : Val → m (List (PVal w))
  | .vec vs => vs.mapM (Val.asInt w)
  | _ => throwIllFormed "vector: not a vector"

/-- Read a pointer operand. -/
def Val.asPtr : Val → m PPtr
  | .ptr p => pure p
  | _ => throwIllFormed "ptr: not a pointer"

@[simp] theorem Val.asPtr_ptr (p : PPtr) : Val.asPtr (m := m) (.ptr p) = pure p := rfl

/-- Read a value of a byte type: its bytes. -/
def Val.asBytes : Val → m (List Byte)
  | .byte bs => pure bs
  | _ => throwIllFormed "byte: not a value of a byte type"

@[simp] theorem Val.asBytes_byte (bs : List Byte) : Val.asBytes (m := m) (.byte bs) = pure bs := rfl

/-- Lane lists back to a vector value. -/
def Val.ofLanes (w : Nat) (xs : List (PVal w)) : Val := .vec (xs.map (.int w))

/-- An integer binary operation on a scalar or a vector of width `w`: the UB-checked step
(`IBinOp.run`), lane-wise on vectors with UB if any lane is UB (`IBinOp.runLanes`). -/
def Val.binOp (op : IBinOp) (fl : IFlags) (w : Nat) : Val → Val → m Val
  | .vec as, .vec bs => do
    let xs ← (Val.vec as).asIntLanes w
    let ys ← (Val.vec bs).asIntLanes w
    if xs.length = ys.length then return Val.ofLanes w (← op.runLanes fl xs ys)
    else throwIllFormed "binop: lane count mismatch"
  | a, b => do return .int w (← op.run fl (← a.asInt w) (← b.asInt w))

@[simp] theorem Val.binOp_int [LawfulMonad m] (op : IBinOp) (fl : IFlags) (w : Nat) (x y : PVal w) :
    Val.binOp (m := m) op fl w (.int w x) (.int w y) = (Val.int w ·) <$> op.run fl x y := by
  simp [Val.binOp]

/-- `icmp` on a scalar or a vector of `iN`. -/
def Val.icmp (p : ICmpPred) (samesign : Bool) (w : Nat) : Val → Val → m Val
  | .vec as, .vec bs => do
    let xs ← (Val.vec as).asIntLanes w
    let ys ← (Val.vec bs).asIntLanes w
    if xs.length = ys.length then return Val.ofLanes 1 (p.evalLanes samesign xs ys)
    else throwIllFormed "icmp: lane count mismatch"
  | a, b => do return .int 1 (p.eval samesign (← a.asInt w) (← b.asInt w))

@[simp] theorem Val.icmp_int [LawfulMonad m] (p : ICmpPred) (s : Bool) (w : Nat) (x y : PVal w) :
    Val.icmp (m := m) p s w (.int w x) (.int w y) = pure (.int 1 (p.eval s x y)) := by
  simp [Val.icmp]

/-- An integer conversion from width `w` to width `v`, scalar or lane-wise. -/
def Val.cast (op : CastOp) (fl : CastFlags) (w v : Nat) : Val → m Val
  | .vec as => do return Val.ofLanes v (op.evalLanes fl v (← (Val.vec as).asIntLanes w))
  | a => do return .int v (op.eval fl v (← a.asInt w))

@[simp] theorem Val.cast_int [LawfulMonad m] (op : CastOp) (fl : CastFlags) (w v : Nat) (x : PVal w) :
    Val.cast (m := m) op fl w v (.int w x) = pure (.int v (op.eval fl v x)) := by
  simp [Val.cast]

/-- `select` on an `i1` condition: a whole value of any first-class type `t`, vectors included
(`LangRef c46feed:14078-14079`); a poison condition gives the poison of `t`. -/
def Val.select1 (t : Ty) (c a b : Val) : m Val := do
  return PVal.selectWith (Val.poisonOf t) (← c.asInt 1) a b

/-- Read a vector operand's lanes. -/
def Val.asVec : Val → m (List Val)
  | .vec vs => pure vs
  | _ => throwIllFormed "vector: not a vector"

/-- `select` with arms of type `t`. A vector-of-`i1` condition selects lane by lane, and then "the
value arguments must be vectors of the same size" (`LangRef c46feed:14075-14076`); an `i1` condition
is `select1`. -/
def Val.select (t : Ty) (c a b : Val) : m Val :=
  match c with
  | .vec cs => do
    let as ← a.asVec
    let bs ← b.asVec
    if cs.length = as.length ∧ as.length = bs.length then
      Val.vec <$> (cs.zip (as.zip bs)).mapM fun (c, a, b) => Val.select1 t.elt c a b
    else throwIllFormed "select: lane count mismatch"
  | c => Val.select1 t c a b

/-- The condition of `br` (`i1`) or the value of `switch` (`iN`): poison is immediate UB
(`LangRef c46feed:10593-10594`, `:10639-10640`). -/
def Val.asCond (w : Nat) (why : String) (c : Val) : m (BitVec w) := do
  PVal.getDefined why (← c.asInt w)

end bridge

/-! ## Refinement on dynamic values -/

/-- Refinement of a pointer value: poison below, otherwise equal. -/
def PPtr.Refines (p q : PPtr) : Prop := p = .poison ∨ p = q

/-- Refinement of a byte of a `bN` value, bit by bit (docs: types and values, "Refinement of
values"): a poison bit is below any bit, an integer bit below itself only; a pointer fragment and an
unspecified byte (`Byte.unspec`) are each below themselves only, so a data byte is below one only
when all its bits are poison. -/
def Byte.Refines : Byte → Byte → Prop
  | .bits v pm, .bits v' pm' =>
    ∀ i : Fin 8, pm.getLsbD i = true ∨ (pm'.getLsbD i = false ∧ v.getLsbD i = v'.getLsbD i)
  | .bits _ pm, .frag .. | .bits _ pm, .unspec => pm = 0xFF
  | .frag p i as, b => b = .frag p i as
  | .unspec, b => b = .unspec

/-- Every bit of the all-ones mask is set. -/
theorem Byte.getLsbD_ff : ∀ i : Fin 8, (0xFF : BitVec 8).getLsbD i = true := by decide

theorem Byte.Refines.refl : ∀ b : Byte, b.Refines b
  | .bits v pm => fun i => by cases pm.getLsbD i <;> simp
  | .frag .. | .unspec => rfl

theorem Byte.Refines.trans : ∀ {a b c : Byte}, a.Refines b → b.Refines c → a.Refines c
  | .bits v pm, .bits v' pm', .bits v'' pm'', h1, h2 => fun i => by
    rcases h1 i with h | ⟨h, e⟩
    · exact Or.inl h
    · rcases h2 i with h' | ⟨h'', e'⟩
      · rw [h] at h'; cases h'
      · exact Or.inr ⟨h'', e.trans e'⟩
  | .bits v pm, .bits v' pm', .frag .., h1, h2 | .bits v pm, .bits v' pm', .unspec, h1, h2 => by
    simp only [Byte.Refines] at h2 ⊢; subst h2
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [Byte.getLsbD_ff ⟨i, hi⟩]
    rcases h1 ⟨i, hi⟩ with h | ⟨h, _⟩
    · exact h
    · rw [Byte.getLsbD_ff ⟨i, hi⟩] at h; cases h
  | .bits _ _, .frag .., c, h1, h2 | .bits _ _, .unspec, c, h1, h2 => by
    simp only [Byte.Refines] at h1 h2 ⊢; subst h2; exact h1
  | .frag .., b, c, h1, h2 | .unspec, b, c, h1, h2 => by
    simp only [Byte.Refines] at h1 ⊢; subst h1; exact h2

/-- The poison byte is below every byte. -/
theorem Byte.poison_refines : ∀ b : Byte, Byte.poison.Refines b
  | .bits .. => fun i => Or.inl (Byte.getLsbD_ff i)
  | .frag .. | .unspec => rfl

theorem Byte.Refines.reflList : ∀ bs : List Byte, ListRel Byte.Refines bs bs
  | [] => .nil
  | b :: bs => .cons (Byte.Refines.refl b) (Byte.Refines.reflList bs)

theorem Byte.Refines.transList : ∀ {as bs cs : List Byte}, ListRel Byte.Refines as bs →
    ListRel Byte.Refines bs cs → ListRel Byte.Refines as cs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h hs, .cons h' hs' => .cons (Byte.Refines.trans h h') (Byte.Refines.transList hs hs')

/-- Poison bytes are below every byte string of their length. -/
theorem Byte.poisons_refines : ∀ bs : List Byte, ListRel Byte.Refines (Byte.poisons bs.length) bs
  | [] => .nil
  | b :: bs => .cons (Byte.poison_refines b) (Byte.poisons_refines bs)

/-- Refinement of dynamic values, pointwise (notes "Monotonicity"; docs: types and values,
"Refinement of values"): integer leaves of the same width by `PVal.Refines`, pointers poison-below,
byte values bit by bit (`Byte.Refines`), vectors and aggregates element-wise. Values of different
shapes are unrelated. -/
inductive Val.Refines : Val → Val → Prop
  | int {w : Nat} {a b : PVal w} : a ⊑ b → Val.Refines (.int w a) (.int w b)
  | ptr {p q : PPtr} : p.Refines q → Val.Refines (.ptr p) (.ptr q)
  | byte {as bs : List Byte} : ListRel Byte.Refines as bs → Val.Refines (.byte as) (.byte bs)
  | vec {as bs : List Val} : ListRel Val.Refines as bs → Val.Refines (.vec as) (.vec bs)
  | agg {as bs : List Val} : ListRel Val.Refines as bs → Val.Refines (.agg as) (.agg bs)
  | unit : Val.Refines .unit .unit

@[inherit_doc] scoped infix:50 " ⊑ " => Val.Refines

namespace Val

theorem Refines.refl : ∀ v : Val, v ⊑ v
  | .int _ _ => .int (refines_refl _)
  | .ptr _ => .ptr (Or.inr rfl)
  | .byte bs => .byte (Byte.Refines.reflList bs)
  | .vec vs => .vec (go vs)
  | .agg vs => .agg (go vs)
  | .unit => .unit
where go : ∀ vs : List Val, ListRel Val.Refines vs vs
  | [] => .nil
  | v :: vs => .cons (Refines.refl v) (go vs)

theorem Refines.trans : ∀ {a b c : Val}, a ⊑ b → b ⊑ c → a ⊑ c
  | _, _, _, .int h, .int h' => .int (refines_trans h h')
  | _, _, _, .ptr h, .ptr h' => .ptr (by
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact h')
  | _, _, _, .byte h, .byte h' => .byte (Byte.Refines.transList h h')
  | _, _, _, .vec h, .vec h' => .vec (go h h')
  | _, _, _, .agg h, .agg h' => .agg (go h h')
  | _, _, _, .unit, .unit => .unit
where go : ∀ {as bs cs}, ListRel Val.Refines as bs → ListRel Val.Refines bs cs →
    ListRel Val.Refines as cs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h hs, .cons h' hs' => .cons (Refines.trans h h') (go hs hs')

mutual
/-- The poison of a type is below every value of that type: replacing a poison value by any value
of its type is a refinement (`LangRef c46feed:5547-5548`), leaf by leaf. -/
theorem poisonOf_refines : ∀ (v : Val) (t : Ty), v.hasTy t = true → Val.poisonOf t ⊑ v
  | .int w x, .int w', h => by
    simp only [hasTy, beq_iff_eq] at h; subst h; exact .int (poison_refines x)
  | .int w x, .fp f, h => by
    simp only [hasTy, beq_iff_eq] at h; subst h; exact .int (poison_refines x)
  | .ptr _, .ptr _, _ => .ptr (Or.inl rfl)
  | .byte bs, .byte w, h => by
    simp only [hasTy, beq_iff_eq] at h
    simp only [poisonOf, fill, ← h]
    exact .byte (Byte.poisons_refines bs)
  | .vec vs, .vec n t, h => by
    simp only [hasTy, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact .vec (poisonOf_refines_all vs t h)
  | .agg vs, .arr n t, h => by
    simp only [hasTy, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact .agg (poisonOf_refines_all vs t h)
  | .agg vs, .struct _ ts, h => by
    simp only [hasTy] at h
    exact .agg (poisonOf_refines_list vs ts h)
  | .unit, .void, _ => .unit
  | .int _ _, .void, h | .int _ _, .byte _, h | .int _ _, .ptr _, h | .int _ _, .vec .., h
  | .int _ _, .arr .., h | .int _ _, .struct .., h | .ptr _, .void, h | .ptr _, .int _, h
  | .ptr _, .byte _, h | .ptr _, .fp _, h | .ptr _, .vec .., h | .ptr _, .arr .., h
  | .ptr _, .struct .., h | .byte _, .void, h | .byte _, .int _, h | .byte _, .fp _, h
  | .byte _, .ptr _, h | .byte _, .vec .., h | .byte _, .arr .., h | .byte _, .struct .., h
  | .vec _, .void, h | .vec _, .int _, h | .vec _, .byte _, h | .vec _, .fp _, h
  | .vec _, .ptr _, h | .vec _, .arr .., h | .vec _, .struct .., h | .agg _, .void, h
  | .agg _, .int _, h | .agg _, .byte _, h | .agg _, .fp _, h | .agg _, .ptr _, h
  | .agg _, .vec .., h | .unit, .int _, h | .unit, .byte _, h | .unit, .fp _, h
  | .unit, .ptr _, h | .unit, .vec .., h | .unit, .arr .., h | .unit, .struct .., h => by
    simp [hasTy] at h
theorem poisonOf_refines_all : ∀ (vs : List Val) (t : Ty), Val.allHaveTy vs t = true →
    ListRel Val.Refines (List.replicate vs.length (Val.poisonOf t)) vs
  | [], _, _ => .nil
  | v :: vs, t, h => by
    simp only [allHaveTy, Bool.and_eq_true] at h
    exact .cons (poisonOf_refines v t h.1) (poisonOf_refines_all vs t h.2)
theorem poisonOf_refines_list : ∀ (vs : List Val) (ts : List Ty), Val.haveTys vs ts = true →
    ListRel Val.Refines (Val.fillList ⟨fun _ => .poison, .poison⟩ ts) vs
  | [], [], _ => .nil
  | v :: vs, t :: ts, h => by
    simp only [haveTys, Bool.and_eq_true] at h
    exact .cons (poisonOf_refines v t h.1) (poisonOf_refines_list vs ts h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [haveTys] at h
end

@[simp] theorem refines_int_int {w : Nat} {a b : PVal w} : Val.int w a ⊑ .int w b ↔ a ⊑ b :=
  ⟨fun | .int h => h, .int⟩

/-- Lifting lane refinements to the vector value. -/
theorem refines_ofLanes {w : Nat} {as bs : List (PVal w)} (h : PVal.LanesRefine as bs) :
    Val.ofLanes w as ⊑ Val.ofLanes w bs :=
  .vec (ListRel.map (by intros; exact .int ‹_›) h)

end Val

/-! ## `freeze` -/

/-- A source of choices for `freeze`: the bits to use at choice position `k` for a leaf of width
`w`. The semantic monad reads them from the internal oracle (docs: types and values, "Freeze"); a
fixed source (e.g. all zeros, as llubi's deterministic mode) gives the executable interpreter. -/
abbrev FreezeChoice := Nat → (w : Nat) → BitVec w

mutual
/-- The number of scalar leaves of a value: the choice positions a `freeze` of it consumes. -/
def Val.leaves : Val → Nat
  | .int .. | .ptr _ => 1
  | .byte bs => bs.length
  | .vec vs | .agg vs => Val.leavesList vs
  | .unit => 0
def Val.leavesList : List Val → Nat
  | [] => 0
  | v :: vs => v.leaves + Val.leavesList vs
end

/-- `freeze` of a pointer leaf with choice `c`: a poison pointer becomes the address `c` without
provenance (`LangRef c46feed:14117-14118`: "the result is a non-dereferenceable pointer"; llubi's
`Context::freeze` also builds a pointer from the chosen bits). -/
def PPtr.freezeWith (c : BitVec 64) : PPtr → PPtr
  | .poison => .noprov c
  | p => p

/-- `freeze` of one byte of a `bN` value with the choice bits `c`: its poison bits take `c`'s bits;
its integer bits, and a pointer fragment, are kept (`LangRef c46feed:14120`: "frozen on a per-bit
basis"). -/
def Byte.freezeWith (c : BitVec 8) : Byte → Byte
  | .bits v pm => .bits ((v &&& ~~~pm) ||| (c &&& pm)) 0
  | b => b

/-- `freeze` of the bytes of a `bN` value from choice position `k`: byte `i` reads position `k + i`
at width 8 (`Byte.freezeWith`), whether or not it has a poison bit. -/
def Bytes.freezeWith (o : FreezeChoice) (k : Nat) : List Byte → List Byte
  | [] => []
  | b :: bs => b.freezeWith (o k 8) :: Bytes.freezeWith o (k + 1) bs

@[simp] theorem Bytes.length_freezeWith (o : FreezeChoice) :
    ∀ (k : Nat) (bs : List Byte), (Bytes.freezeWith o k bs).length = bs.length
  | _, [] => rfl
  | k, _ :: bs => by simp [Bytes.freezeWith, Bytes.length_freezeWith o (k + 1) bs]

mutual
/-- `freeze` with explicit choices, starting at choice position `k`: every scalar leaf takes the
next position, used only if the leaf is poison; aggregates and vectors are frozen element-wise
(`LangRef c46feed:14121`). Returns the result and the next free position. Every leaf consumes a
position whether or not it is poison, so the positions a `freeze` reads depend only on the shape
of its operand (`freezeWith_next`): a source poison and a target defined value read the same
oracle segment, as positional refinement needs (docs: types and values, "Freeze"). A value of a byte
type is frozen bit by bit, one position per byte (`Bytes.freezeWith`). -/
def Val.freezeWith (o : FreezeChoice) (k : Nat) : Val → Val × Nat
  | .int w a => (.int w (.val (a.freezeWith (o k w))), k + 1)
  | .ptr p => (.ptr (p.freezeWith (o k 64)), k + 1)
  | .byte bs => (.byte (Bytes.freezeWith o k bs), k + bs.length)
  | .vec vs => let r := Val.freezeList o k vs; (.vec r.1, r.2)
  | .agg vs => let r := Val.freezeList o k vs; (.agg r.1, r.2)
  | .unit => (.unit, k)
def Val.freezeList (o : FreezeChoice) (k : Nat) : List Val → List Val × Nat
  | [] => ([], k)
  | v :: vs =>
    let r := Val.freezeWith o k v
    let rs := Val.freezeList o r.2 vs
    (r.1 :: rs.1, rs.2)
end

mutual
/-- A `freeze` consumes exactly one position per scalar leaf, whatever the choices and the
poison-ness of the leaves. -/
theorem Val.freezeWith_next (o : FreezeChoice) (k : Nat) : ∀ v : Val, (v.freezeWith o k).2 = k + v.leaves
  | .int .. | .ptr _ | .byte _ => rfl
  | .vec vs | .agg vs => by simp only [Val.freezeWith, Val.leaves]; exact Val.freezeList_next o k vs
  | .unit => rfl
theorem Val.freezeList_next (o : FreezeChoice) (k : Nat) :
    ∀ vs : List Val, (Val.freezeList o k vs).2 = k + Val.leavesList vs
  | [] => rfl
  | v :: vs => by
    simp only [Val.freezeList, Val.leavesList, Val.freezeList_next o _ vs, Val.freezeWith_next o k v]
    omega
end

/-- `freeze`, with the choice source `o` starting at position `0`. -/
def Val.freeze (o : FreezeChoice) (v : Val) : Val := (v.freezeWith o 0).1

/-- A byte without a poison bit (an unspecified byte has none: its bits are some value). -/
def Byte.defined : Byte → Bool
  | .bits _ pm => pm == 0
  | .frag .. | .unspec => true

/-- A value is defined: no poison leaf, and no poison bit in a byte value. `freeze` always returns
one (`LangRef c46feed:5603-5604`). -/
inductive Val.Defined : Val → Prop
  | int {w : Nat} (x : BitVec w) : Val.Defined (.int w (.val x))
  | ptr (p : Ptr) : Val.Defined (.ptr (.val p))
  | noprov (a : BitVec 64) (r : Option Ptr) (s : Bool) (st : Option I2PStamp) :
      Val.Defined (.ptr (.noprov a r s st))
  | byte {bs : List Byte} : (∀ b ∈ bs, b.defined = true) → Val.Defined (.byte bs)
  | vec {vs : List Val} : (∀ v ∈ vs, Val.Defined v) → Val.Defined (.vec vs)
  | agg {vs : List Val} : (∀ v ∈ vs, Val.Defined v) → Val.Defined (.agg vs)
  | unit : Val.Defined .unit

/-- The bytes `freeze` gives have no poison bit. -/
theorem Bytes.freezeWith_defined (o : FreezeChoice) :
    ∀ (k : Nat) (bs : List Byte), ∀ b ∈ Bytes.freezeWith o k bs, b.defined = true
  | _, [] => by simp [Bytes.freezeWith]
  | k, b :: bs => by
    simp only [Bytes.freezeWith, List.mem_cons]
    rintro c (rfl | hc)
    · cases b <;> simp [Byte.freezeWith, Byte.defined]
    · exact Bytes.freezeWith_defined o (k + 1) bs c hc

/-- `freeze` of a byte value refines it bit by bit. -/
theorem Bytes.refines_freezeWith (o : FreezeChoice) :
    ∀ (k : Nat) (bs : List Byte), ListRel Byte.Refines bs (Bytes.freezeWith o k bs)
  | _, [] => .nil
  | k, b :: bs => .cons (by
      cases b with
      | bits v pm =>
        simp only [Byte.freezeWith, Byte.Refines]
        intro i
        cases h : pm.getLsbD i
        · exact Or.inr ⟨by simp, by
            simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, h]; simp⟩
        · exact Or.inl rfl
      | frag p i as => rfl
      | unspec => rfl) (Bytes.refines_freezeWith o (k + 1) bs)

mutual
/-- The result of `freeze` is defined. -/
theorem Val.freezeWith_defined (o : FreezeChoice) (k : Nat) : ∀ v : Val, (v.freezeWith o k).1.Defined
  | .int w a => by simp only [Val.freezeWith]; exact .int _
  | .ptr .poison => by simp only [Val.freezeWith, PPtr.freezeWith]; exact .noprov _ _ _ _
  | .ptr (.val p) => by simp only [Val.freezeWith, PPtr.freezeWith]; exact .ptr p
  | .ptr (.noprov a ..) => by simp only [Val.freezeWith, PPtr.freezeWith]; exact .noprov a _ _ _
  | .byte bs => by simp only [Val.freezeWith]; exact .byte (Bytes.freezeWith_defined o k bs)
  | .vec vs => by simp only [Val.freezeWith]; exact .vec (Val.freezeList_defined o k vs)
  | .agg vs => by simp only [Val.freezeWith]; exact .agg (Val.freezeList_defined o k vs)
  | .unit => by simp only [Val.freezeWith]; exact .unit
theorem Val.freezeList_defined (o : FreezeChoice) (k : Nat) :
    ∀ vs : List Val, ∀ v ∈ (Val.freezeList o k vs).1, v.Defined
  | [] => by simp [Val.freezeList]
  | v :: vs => by
    simp only [Val.freezeList, List.mem_cons]
    rintro u (rfl | hu)
    · exact Val.freezeWith_defined o k v
    · exact Val.freezeList_defined o _ vs u hu
end

mutual
/-- `freeze` refines its operand: every integer leaf of the result is a legal `freeze` result of the
corresponding leaf (`PVal.freezeWith_rel`), every pointer leaf is unchanged or was poison. -/
theorem Val.refines_freezeWith (o : FreezeChoice) (k : Nat) : ∀ v : Val, v ⊑ (v.freezeWith o k).1
  | .int w a => by
    simp only [Val.freezeWith]
    exact .int (by cases a <;> simp)
  | .ptr .poison => by simp only [Val.freezeWith, PPtr.freezeWith]; exact .ptr (Or.inl rfl)
  | .ptr (.val p) => by simp only [Val.freezeWith, PPtr.freezeWith]; exact .ptr (Or.inr rfl)
  | .ptr (.noprov a ..) => by simp only [Val.freezeWith, PPtr.freezeWith]; exact .ptr (Or.inr rfl)
  | .byte bs => by simp only [Val.freezeWith]; exact .byte (Bytes.refines_freezeWith o k bs)
  | .vec vs => by simp only [Val.freezeWith]; exact .vec (Val.refines_freezeList o k vs)
  | .agg vs => by simp only [Val.freezeWith]; exact .agg (Val.refines_freezeList o k vs)
  | .unit => by simp only [Val.freezeWith]; exact .unit
theorem Val.refines_freezeList (o : FreezeChoice) (k : Nat) :
    ∀ vs : List Val, ListRel Val.Refines vs (Val.freezeList o k vs).1
  | [] => by simp only [Val.freezeList]; exact .nil
  | v :: vs => by
    simp only [Val.freezeList]
    exact .cons (Val.refines_freezeWith o k v) (Val.refines_freezeList o _ vs)
end

/-- The legal results of `freeze` on a pointer leaf: unchanged, or any provenance-free address if
poison. -/
def PPtr.FreezeRel (p q : PPtr) : Prop := ∃ c, p.freezeWith c = q

/-- The legal results of `freeze` on a byte of a `bN` value: its poison bits replaced by any bits. -/
def Byte.FreezeRel (b r : Byte) : Prop := ∃ c, b.freezeWith c = r

/-- The legal results of `freeze`, as a relation (docs: types and values, "Freeze"): leaf by leaf,
the integer leaf's `PVal.FreezeRel` (its concretisations), the pointer leaf's `PPtr.FreezeRel`, a
byte value's `Byte.FreezeRel` byte by byte; element-wise on
vectors and aggregates (`LangRef c46feed:14121`). `Val.freezeWith` is sound (`freezeWith_rel`) and
complete (`freezeRel_complete`) for it. -/
inductive Val.FreezeRel : Val → Val → Prop
  | int {w : Nat} {a : PVal w} {r : BitVec w} : a.FreezeRel r → Val.FreezeRel (.int w a) (.int w (.val r))
  | ptr {p q : PPtr} : p.FreezeRel q → Val.FreezeRel (.ptr p) (.ptr q)
  | byte {as bs : List Byte} : ListRel Byte.FreezeRel as bs → Val.FreezeRel (.byte as) (.byte bs)
  | vec {as bs : List Val} : ListRel Val.FreezeRel as bs → Val.FreezeRel (.vec as) (.vec bs)
  | agg {as bs : List Val} : ListRel Val.FreezeRel as bs → Val.FreezeRel (.agg as) (.agg bs)
  | unit : Val.FreezeRel .unit .unit

/-- Soundness of `Bytes.freezeWith`. -/
theorem Bytes.freezeWith_rel (o : FreezeChoice) :
    ∀ (k : Nat) (bs : List Byte), ListRel Byte.FreezeRel bs (Bytes.freezeWith o k bs)
  | _, [] => .nil
  | k, _ :: bs => .cons ⟨_, rfl⟩ (Bytes.freezeWith_rel o (k + 1) bs)

mutual
/-- Soundness of `freezeWith`: every choice source gives a legal result. -/
theorem Val.freezeWith_rel (o : FreezeChoice) (k : Nat) : ∀ v : Val, v.FreezeRel (v.freezeWith o k).1
  | .int _ a => .int (PVal.freezeWith_rel _ a)
  | .ptr _ => .ptr ⟨_, rfl⟩
  | .byte bs => .byte (Bytes.freezeWith_rel o k bs)
  | .vec vs => .vec (Val.freezeList_rel o k vs)
  | .agg vs => .agg (Val.freezeList_rel o k vs)
  | .unit => .unit
theorem Val.freezeList_rel (o : FreezeChoice) (k : Nat) :
    ∀ vs : List Val, ListRel Val.FreezeRel vs (Val.freezeList o k vs).1
  | [] => .nil
  | v :: vs => .cons (Val.freezeWith_rel o k v) (Val.freezeList_rel o _ vs)
end

/-- Two choice sources agree on the positions `[k, k + n)`. -/
def FreezeChoice.AgreeOn (o o' : FreezeChoice) (k n : Nat) : Prop := ∀ j, k ≤ j → j < k + n → o j = o' j

/-- `Bytes.freezeWith` reads only the positions `[k, k + bs.length)`. -/
theorem Bytes.freezeWith_local {o o' : FreezeChoice} :
    ∀ (k : Nat) (bs : List Byte), FreezeChoice.AgreeOn o o' k bs.length →
      Bytes.freezeWith o k bs = Bytes.freezeWith o' k bs
  | _, [], _ => rfl
  | k, b :: bs, h => by
    simp only [Bytes.freezeWith, h k (Nat.le_refl _) (by simp),
      Bytes.freezeWith_local (k + 1) bs (fun j hj hj' => h j (by omega) (by simp; omega))]

mutual
/-- `freeze` reads only the positions `[k, k + leaves)`. -/
theorem Val.freezeWith_local {o o' : FreezeChoice} (k : Nat) :
    ∀ v : Val, FreezeChoice.AgreeOn o o' k v.leaves → (v.freezeWith o k).1 = (v.freezeWith o' k).1
  | .int w a, h => by simp only [Val.freezeWith, h k (Nat.le_refl _) (by simp [Val.leaves])]
  | .ptr p, h => by simp only [Val.freezeWith, h k (Nat.le_refl _) (by simp [Val.leaves])]
  | .byte bs, h => by simp only [Val.freezeWith, Bytes.freezeWith_local k bs h]
  | .vec vs, h => by simp only [Val.freezeWith, Val.freezeList_local k vs h]
  | .agg vs, h => by simp only [Val.freezeWith, Val.freezeList_local k vs h]
  | .unit, _ => rfl
theorem Val.freezeList_local {o o' : FreezeChoice} (k : Nat) :
    ∀ vs : List Val, FreezeChoice.AgreeOn o o' k (Val.leavesList vs) →
      (Val.freezeList o k vs).1 = (Val.freezeList o' k vs).1
  | [], _ => rfl
  | v :: vs, h => by
    simp only [Val.freezeList, Val.leavesList] at h ⊢
    have h1 := Val.freezeWith_local k v (fun j hj hj' => h j hj (by omega))
    have hn : (v.freezeWith o k).2 = (v.freezeWith o' k).2 := by
      rw [Val.freezeWith_next, Val.freezeWith_next]
    rw [h1, hn, Val.freezeList_local _ vs (fun j hj hj' => h j (by rw [Val.freezeWith_next] at hj; omega)
      (by rw [Val.freezeWith_next] at hj'; omega))]
end

/-- Override a choice source at one position, for one width. -/
def FreezeChoice.set (o : FreezeChoice) (k w : Nat) (c : BitVec w) : FreezeChoice :=
  fun j w' => if h : j = k ∧ w' = w then h.2 ▸ c else o j w'

theorem FreezeChoice.set_ne (o : FreezeChoice) {k w : Nat} (c : BitVec w) {j : Nat} (h : j ≠ k) :
    o.set k w c j = o j := by
  funext w'; simp [FreezeChoice.set, h]

@[simp] theorem FreezeChoice.set_self (o : FreezeChoice) (k w : Nat) (c : BitVec w) :
    o.set k w c k w = c := by simp [FreezeChoice.set]

/-- Completeness of `Bytes.freezeWith`, as `Val.freezeRel_complete`. -/
theorem Bytes.freezeRel_complete : ∀ {bs rs : List Byte}, ListRel Byte.FreezeRel bs rs →
    ∀ (o : FreezeChoice) (k : Nat), ∃ o' : FreezeChoice,
      (∀ j, (j < k ∨ k + bs.length ≤ j) → o' j = o j) ∧ Bytes.freezeWith o' k bs = rs
  | [], [], .nil, o, _ => ⟨o, fun _ _ => rfl, rfl⟩
  | b :: bs, r :: rs, .cons ⟨c, hc⟩ hs, o, k => by
    obtain ⟨o₁, ho₁, he₁⟩ := Bytes.freezeRel_complete hs o (k + 1)
    refine ⟨o₁.set k 8 c, fun j hj => ?_, ?_⟩
    · simp only [List.length_cons] at hj
      rw [o₁.set_ne c (by omega), ho₁ j (by omega)]
    · simp only [Bytes.freezeWith, FreezeChoice.set_self, hc]
      rw [Bytes.freezeWith_local (o' := o₁) (k + 1) bs
        (fun j hj _ => o₁.set_ne c (by omega)), he₁]

mutual
/-- Completeness: every legal result of `freeze` is produced by some choice source, which can be
taken equal to any given `o` outside the positions read. -/
theorem Val.freezeRel_complete : ∀ {v r : Val}, v.FreezeRel r → ∀ (o : FreezeChoice) (k : Nat),
    ∃ o' : FreezeChoice, (∀ j, (j < k ∨ k + v.leaves ≤ j) → o' j = o j) ∧
      (v.freezeWith o' k).1 = r
  | .int w a, _, .int (r := r) hr, o, k => by
    obtain ⟨c, hc⟩ := (PVal.freezeRel_iff a r).mp hr
    refine ⟨o.set k w c, fun j hj => o.set_ne c (by simp only [Val.leaves] at hj; omega), ?_⟩
    simp [Val.freezeWith, hc]
  | .ptr p, _, .ptr ⟨c, hc⟩, o, k => by
    refine ⟨o.set k 64 c, fun j hj => o.set_ne c (by simp only [Val.leaves] at hj; omega), ?_⟩
    simp [Val.freezeWith, hc]
  | .byte _, _, .byte hs, o, k => by
    obtain ⟨o', ho, he⟩ := Bytes.freezeRel_complete hs o k
    exact ⟨o', fun j hj => ho j (by simpa [Val.leaves] using hj), by simp only [Val.freezeWith, he]⟩
  | .vec _, _, .vec hs, o, k => by
    obtain ⟨o', ho, he⟩ := Val.freezeListRel_complete hs o k
    exact ⟨o', ho, by simp only [Val.freezeWith, he]⟩
  | .agg _, _, .agg hs, o, k => by
    obtain ⟨o', ho, he⟩ := Val.freezeListRel_complete hs o k
    exact ⟨o', ho, by simp only [Val.freezeWith, he]⟩
  | .unit, _, .unit, o, _ => ⟨o, fun _ _ => rfl, rfl⟩
theorem Val.freezeListRel_complete : ∀ {vs rs : List Val}, ListRel Val.FreezeRel vs rs →
    ∀ (o : FreezeChoice) (k : Nat), ∃ o' : FreezeChoice,
      (∀ j, (j < k ∨ k + Val.leavesList vs ≤ j) → o' j = o j) ∧ (Val.freezeList o' k vs).1 = rs
  | [], [], .nil, o, _ => ⟨o, fun _ _ => rfl, rfl⟩
  | v :: vs, r :: rs, .cons h hs, o, k => by
    -- first the tail, from position k + v.leaves, then the head on top of it
    obtain ⟨o₁, ho₁, he₁⟩ := Val.freezeListRel_complete hs o (k + v.leaves)
    obtain ⟨o₂, ho₂, he₂⟩ := Val.freezeRel_complete h o₁ k
    refine ⟨o₂, fun j hj => ?_, ?_⟩
    · simp only [Val.leavesList] at hj
      rw [ho₂ j (by omega), ho₁ j (by omega)]
    · simp only [Val.freezeList, he₂, Val.freezeWith_next]
      rw [Val.freezeList_local (o' := o₁) _ vs (fun j hj _ => ho₂ j (by omega)), he₁]
end

end LLVM2Lean.IR
