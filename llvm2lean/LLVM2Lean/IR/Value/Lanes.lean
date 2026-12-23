import LLVM2Lean.IR.Value.Int

/-!
# Vectors, lane-wise

(row "vectors"; notes F7; docs: terminators and value operations, "Integer vectors, lane by lane")

A fixed-length vector of `iN` is a list of lanes `List (PVal w)`, poison per lane. Integer
operations on vectors act lane by lane ("each vector element of `op1` is shifted by the
corresponding shift amount in `op2`", `LangRef c46feed:11701-11702`; "compared element by element",
`:13862-13864`); the only cross-lane rule is immediate UB: "For vectors, if any element of the
divisor is zero, the operation has undefined behavior" (`LangRef c46feed:11435-11436`). Poison stays
in its lane, including for `or disjoint` ("only the element containing the bit is poison",
`LangRef c46feed:11886`).

`ListRel R` is the pointwise lifting of a relation to lists of equal length; with `R := (· ⊑ ·)`
it is the refinement order on vectors (the product order of notes "Monotonicity"). Its two
transfer lemmas, `ListRel.zipWith` and `ListRel.exists_zip_anti`, turn every scalar monotonicity
and antitonicity theorem into the lane-wise one.
-/

namespace LLVM2Lean.IR
open FVM

/-- The pointwise lifting of `R` to lists of equal length. -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : ListRel R [] []
  | cons {a b as bs} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

namespace ListRel

variable {α β γ δ ε ζ : Type}

theorem length_eq {R : α → β → Prop} {as : List α} {bs : List β} (h : ListRel R as bs) :
    as.length = bs.length := by
  induction h <;> simp_all

theorem refl {R : α → α → Prop} (hR : ∀ a, R a a) : ∀ as : List α, ListRel R as as
  | [] => .nil
  | a :: as => .cons (hR a) (refl hR as)

theorem trans {R : α → α → Prop} (hR : ∀ a b c, R a b → R b c → R a c) :
    ∀ {as bs cs : List α}, ListRel R as bs → ListRel R bs cs → ListRel R as cs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h hs, .cons h' hs' => .cons (hR _ _ _ h h') (trans hR hs hs')

/-- Weakening the relation. -/
theorem weaken {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {as bs}, ListRel R as bs → ListRel S as bs
  | _, _, .nil => .nil
  | _, _, .cons hr hs => .cons (h _ _ hr) (weaken h hs)

theorem map {R : α → β → Prop} {S : γ → δ → Prop} {f : α → γ} {g : β → δ}
    (hf : ∀ a b, R a b → S (f a) (g b)) :
    ∀ {as bs}, ListRel R as bs → ListRel S (as.map f) (bs.map g)
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (hf _ _ h) (map hf hs)

/-- Lane-wise application of a monotone binary function is monotone. -/
theorem zipWith {R : α → β → Prop} {S : γ → δ → Prop} {T : ε → ζ → Prop}
    {f : α → γ → ε} {g : β → δ → ζ} (hf : ∀ a b c d, R a b → S c d → T (f a c) (g b d)) :
    ∀ {as bs cs ds}, ListRel R as bs → ListRel S cs ds →
      ListRel T (List.zipWith f as cs) (List.zipWith g bs ds)
  | _, _, _, _, .nil, _ => by simp only [List.zipWith_nil_left]; exact .nil
  | _, _, _, _, .cons _ _, .nil => by simp only [List.zipWith_nil_right]; exact .nil
  | _, _, _, _, .cons h hs, .cons h' hs' => .cons (hf _ _ _ _ h h') (zipWith hf hs hs')

/-- Zipping related lists gives related lists of pairs. -/
theorem zip {R : α → β → Prop} {S : γ → δ → Prop} {as bs cs ds}
    (h : ListRel R as bs) (h' : ListRel S cs ds) :
    ListRel (fun p q => R p.1 q.1 ∧ S p.2 q.2) (List.zip as cs) (List.zip bs ds) :=
  zipWith (fun _ _ _ _ h h' => ⟨h, h'⟩) h h'

/-- A lane-wise existential is antitone when its scalar predicate is: if some lane of the refined
operands satisfies `Q`, the same lane of the original operands satisfies `P`. -/
theorem exists_zip_anti {R : α → β → Prop} {S : γ → δ → Prop} {P : α → γ → Prop}
    {Q : β → δ → Prop} (hP : ∀ a b c d, R a b → S c d → Q b d → P a c) :
    ∀ {as bs cs ds}, ListRel R as bs → ListRel S cs ds →
      (∃ b d, (b, d) ∈ bs.zip ds ∧ Q b d) → ∃ a c, (a, c) ∈ as.zip cs ∧ P a c
  | _, _, _, _, .nil, _, ⟨_, _, h, _⟩ => by simp at h
  | _, _, _, _, .cons _ _, .nil, ⟨_, _, h, _⟩ => by simp at h
  | _, _, _, _, .cons (a := a) (b := b) hab hs, .cons (a := c) (b := d) hcd hs',
      ⟨b', d', hmem, hq⟩ => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · exact ⟨a, c, by simp, hP _ _ _ _ hab hcd hq⟩
    · obtain ⟨a', c', h, hp⟩ := exists_zip_anti hP hs hs' ⟨b', d', hmem, hq⟩
      exact ⟨a', c', by simp [h], hp⟩

end ListRel

/-- Refinement of vectors of `iN`: lane-wise. -/
abbrev PVal.LanesRefine {w : Nat} : List (PVal w) → List (PVal w) → Prop := ListRel PVal.Refines

namespace PVal

variable {w : Nat}

theorem LanesRefine.refl (as : List (PVal w)) : LanesRefine as as :=
  ListRel.refl (R := PVal.Refines) refines_refl as

theorem LanesRefine.trans {as bs cs : List (PVal w)} :
    LanesRefine as bs → LanesRefine bs cs → LanesRefine as cs :=
  ListRel.trans (R := PVal.Refines) (fun _ _ _ h h' => refines_trans h h')

end PVal

/-! ## Binary operations -/

namespace IBinOp

variable {w : Nat}

/-- An integer binary operation on vectors: lane-wise `eval`. -/
def evalLanes (op : IBinOp) (fl : IFlags) (as bs : List (PVal w)) : List (PVal w) :=
  List.zipWith (op.eval fl) as bs

/-- UB of a vector operation: some lane is UB by the criterion (`LangRef c46feed:11435-11436`). -/
def UBLanes (op : IBinOp) (as bs : List (PVal w)) : Prop :=
  ∃ a b, (a, b) ∈ as.zip bs ∧ op.UB a b

/-- The executable check of `UBLanes`. -/
def ubDecLanes (op : IBinOp) (as bs : List (PVal w)) : Bool :=
  (as.zip bs).any fun p => op.ubDec p.1 p.2

theorem ubDecLanes_iff (op : IBinOp) (as bs : List (PVal w)) :
    op.ubDecLanes as bs = true ↔ op.UBLanes as bs := by
  simp only [ubDecLanes, List.any_eq_true, ubDec_iff, UBLanes, Prod.exists]

/-- Lane-wise monotonicity. -/
theorem evalLanes_mono (op : IBinOp) (fl : IFlags) {as as' bs bs' : List (PVal w)}
    (ha : PVal.LanesRefine as as') (hb : PVal.LanesRefine bs bs') :
    PVal.LanesRefine (op.evalLanes fl as bs) (op.evalLanes fl as' bs') :=
  ListRel.zipWith (by intros; exact eval_mono op fl ‹_› ‹_›) ha hb

/-- Lane-wise antitonicity of UB: a UB lane of the refined vectors is a UB lane of the originals. -/
theorem UBLanes_anti {op : IBinOp} {as as' bs bs' : List (PVal w)} (ha : PVal.LanesRefine as as')
    (hb : PVal.LanesRefine bs bs') : op.UBLanes as' bs' → op.UBLanes as bs :=
  ListRel.exists_zip_anti (by intros; exact UB_anti ‹_› ‹_› ‹_›) ha hb

/-- The UB-checked vector step: UB if any lane is UB, otherwise the lane-wise values. -/
def runLanes {m : Type → Type} [Monad m] [MonadExceptOf Outcome m] (op : IBinOp) (fl : IFlags)
    (as bs : List (PVal w)) : m (List (PVal w)) :=
  if op.ubDecLanes as bs then throwThe Outcome (.ub op.ubWhy) else pure (op.evalLanes fl as bs)

/-- The vector step refines: either the source is UB, or the target is not and its lanes refine
the source's. -/
theorem ubDecLanes_or_refines (op : IBinOp) (fl : IFlags) {as as' bs bs' : List (PVal w)}
    (ha : PVal.LanesRefine as as') (hb : PVal.LanesRefine bs bs') :
    op.ubDecLanes as bs = true ∨
      (op.ubDecLanes as' bs' = false ∧
        PVal.LanesRefine (op.evalLanes fl as bs) (op.evalLanes fl as' bs')) := by
  cases h : op.ubDecLanes as' bs'
  · exact .inr ⟨rfl, evalLanes_mono op fl ha hb⟩
  · exact .inl ((ubDecLanes_iff ..).mpr (UBLanes_anti ha hb ((ubDecLanes_iff ..).mp h)))

end IBinOp

/-! ## Comparisons, conversions, `select` -/

namespace ICmpPred

variable {w : Nat}

/-- `icmp` on vectors: an `i1` lane per pair of lanes (`LangRef c46feed:13862-13864`). -/
def evalLanes (p : ICmpPred) (samesign : Bool) (as bs : List (PVal w)) : List (PVal 1) :=
  List.zipWith (p.eval samesign) as bs

theorem evalLanes_mono (p : ICmpPred) (s : Bool) {as as' bs bs' : List (PVal w)}
    (ha : PVal.LanesRefine as as') (hb : PVal.LanesRefine bs bs') :
    PVal.LanesRefine (p.evalLanes s as bs) (p.evalLanes s as' bs') :=
  ListRel.zipWith (by intros; exact eval_mono p s ‹_› ‹_›) ha hb

end ICmpPred

namespace CastOp

variable {w : Nat}

/-- An integer conversion on vectors: lane-wise ("vectors of the same number of integers",
`LangRef c46feed:13123-13125`). -/
def evalLanes (op : CastOp) (fl : CastFlags) (v : Nat) (as : List (PVal w)) : List (PVal v) :=
  as.map (op.eval fl v)

theorem evalLanes_mono (op : CastOp) (fl : CastFlags) (v : Nat) {as as' : List (PVal w)}
    (h : PVal.LanesRefine as as') : PVal.LanesRefine (op.evalLanes fl v as) (op.evalLanes fl v as') :=
  ListRel.map (by intros; exact eval_mono op fl v ‹_›) h

end CastOp

namespace PVal

variable {w : Nat}

/-- `select` with a vector condition: lane by lane (`LangRef c46feed:14075-14076`). -/
def selectLanes (cs : List (PVal 1)) (as bs : List (PVal w)) : List (PVal w) :=
  List.zipWith (fun c (ab : PVal w × PVal w) => select c ab.1 ab.2) cs (List.zip as bs)

theorem selectLanes_mono {cs cs' : List (PVal 1)} {as as' bs bs' : List (PVal w)}
    (hc : LanesRefine cs cs') (ha : LanesRefine as as') (hb : LanesRefine bs bs') :
    LanesRefine (selectLanes cs as bs) (selectLanes cs' as' bs') :=
  ListRel.zipWith (by intro _ _ _ _ h h'; exact select_mono h h'.1 h'.2) hc (ListRel.zip ha hb)

end PVal

end LLVM2Lean.IR
