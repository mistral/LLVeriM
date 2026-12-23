import FVM.Libraries.Concurrency.Model.Cat
import FVM.Libraries.Concurrency.Model.Lift

/-!
# Deciding a model of the relational language on a finite graph

Whether a model of the relational language accepts a finite graph, decided by evaluation: by the
kernel (`decide`) in a proof, by the interpreter (`#guard`, `#eval`) in a test (docs: graphs and
models, "FVM.Libraries.Concurrency.Model.Check"). A graph written as lists, its threads with the
pairs of its reads-from and of its coherence, is then proved well-formed and consistent, or not, by
running these functions on it.

* **Rows of bits.** A relation on the events `evs[0], …, evs[n-1]` is a list of `n` natural
  numbers, bit `j` of row `i` set when `evs[i]` is related to `evs[j]` (`bmat`, `bget`); `Nat`'s
  arithmetic and bitwise operations are the kernel's GMP operations. A composition walks the rows
  of its right operand with the bits of a row of its left one (`orRows`), and stops past that
  row's highest bit.
* `ev Gs G coB evs e`: the rows of the expression `e` on the graph `G`, coherence decided by `coB`.
  Transitive closure is computed by squaring (`bclo`), and checked closed (`evOk`): then the
  rows are exactly the denotation (`ev_spec`), with no counting argument on path lengths.
* `consB Gs G coB evs src c` decides `c.cons src G` (`consB_iff`), given `okB` (the closure
  checks); `checkB` decides both at once (`checkB_eq`).
* **Each node once.** `evS` computes the rows and the closure checks of an expression together, in
  one pass that evaluates each node of the expression's tree once. A subexpression that occurs
  several times in a model, such as a happens-before that several axioms read, is that many
  nodes: the interpreter, which runs `#guard`, evaluates it at each occurrence, while the kernel
  shares a computation between identical terms. `evS` evaluates a subexpression that reads labels
  only (`statB`) on the graph of the threads alone: its terms are then the same for every
  candidate graph with these threads, and the kernel evaluates it once for all of them. It is `ev`
  and `evOk` (`evS_eq`).
* **Graphs from lists.** `mkG thr rfL coL`: the graph of threads `thr`, reads-from pairs `rfL`
  (`Graph.rfOf`) and coherence pairs `coL`; `coOf` decides its coherence (`coOf_iff`), `wfB` its
  well-formedness (`wfB_iff`). `cons_of_check` reads `wfB` and `checkB` as consistency,
  `not_cons_of_check` (`not_cons_of_checkPair`) passing closure checks and a failed `consB` as
  inconsistency, and `holds_of_check`, `not_holds_of_check` one axiom's `axS` as the axiom holding
  or failing.

The verdicts on litmus outcomes, decided with these checks, are `Model.Litmus`'s.

A name that ends in `B` computes with Booleans; where the name without it is a proposition or a
relation, it is the Boolean that decides it: `wfB` decides `Wf`, `consB` decides `cons`, `isRB`
decides `isR`.
-/

namespace FVM.Concurrency.Check

open Graph
/-! ## Rows of bits -/

/-- the number whose bit `j < n` is `p j` -/
def bits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, p => bits k p ||| (if p k then 2 ^ k else 0)

theorem testBit_bits (n : Nat) (p : Nat → Bool) (j : Nat) :
    (bits n p).testBit j = (decide (j < n) && p j) := by
  induction n with
  | zero => simp [bits]
  | succ k ih =>
    simp only [bits, Nat.testBit_or, ih]
    by_cases hj : j = k
    · subst hj; cases h : p j <;> simp
    · have : j < k + 1 ↔ j < k := by omega
      cases h : p k <;> simp [this, Ne.symm hj]

/-- a relation on `0, …, n-1`, as rows of bits -/
def bmat (n : Nat) (p : Nat → Nat → Bool) : List Nat := (List.range n).map fun i => bits n (p i)

/-- an entry of a relation -/
def bget (m : List Nat) (i j : Nat) : Bool := (m.getD i 0).testBit j

theorem bget_bmat (n : Nat) (p : Nat → Nat → Bool) (i j : Nat) :
    bget (bmat n p) i j = (decide (i < n) && decide (j < n) && p i j) := by
  unfold bget bmat
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < n
  · rw [List.getElem?_range hi]; simp [hi, testBit_bits]
  · have : (List.range n)[i]? = none := List.getElem?_eq_none (by simp; omega)
    rw [this]; simp [hi]

/-- some `k < n` passes -/
def anyBelow (n : Nat) (p : Nat → Bool) : Bool := (List.range n).any p

/-- every `k < n` passes -/
def allBelow (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

theorem anyBelow_iff {n : Nat} {p : Nat → Bool} : anyBelow n p = true ↔ ∃ k < n, p k = true := by
  simp [anyBelow]

theorem allBelow_iff {n : Nat} {p : Nat → Bool} : allBelow n p = true ↔ ∀ k < n, p k = true := by
  simp [allBelow]

/-- the row `i` of a relation -/
def row (A : List Nat) (i : Nat) : Nat := A.getD i 0

/-- the relation whose row `i < n` is `r i` -/
def rows (n : Nat) (r : Nat → Nat) : List Nat := (List.range n).map r

theorem row_rows (n : Nat) (r : Nat → Nat) (i : Nat) :
    row (rows n r) i = if i < n then r i else 0 := by
  unfold row rows
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < n
  · rw [List.getElem?_range hi]; simp [hi]
  · have : (List.range n)[i]? = none := List.getElem?_eq_none (by simp; omega)
    rw [this]; simp [hi]

theorem bget_rows (n : Nat) (r : Nat → Nat) (i j : Nat) :
    bget (rows n r) i j = (decide (i < n) && (r i).testBit j) := by
  show (row (rows n r) i).testBit j = _
  rw [row_rows]; by_cases hi : i < n <;> simp [hi]

/-- the union of the rows of `B` for the bits set in `a`: row `k` when bit `k` is set. It walks
`B` with the bits of `a`, from bit `0`, and stops when no bit is left. -/
def orRows : Nat → List Nat → Nat
  | _, [] => 0
  | a, r :: B => bif a.beq 0 then 0 else (bif (a % 2).beq 1 then r else 0) ||| orRows (a / 2) B

theorem orRows_zero (B : List Nat) : orRows 0 B = 0 := by cases B <;> rfl

theorem anyBelow_succ (n : Nat) (p : Nat → Bool) :
    anyBelow (n + 1) p = (p 0 || anyBelow n fun k => p (k + 1)) := by
  simp only [anyBelow, List.range_succ_eq_map, List.any_cons, List.any_map, Function.comp_def]

theorem testBit_orRows (j : Nat) : ∀ (B : List Nat) (a : Nat),
    (orRows a B).testBit j = anyBelow B.length fun k => a.testBit k && (row B k).testBit j
  | [], _ => by simp [orRows, anyBelow]
  | r :: B, a => by
    rw [List.length_cons, anyBelow_succ]
    simp only [row, List.getD_cons_zero, List.getD_cons_succ, Nat.testBit_succ]
    cases h0 : a.beq 0
    · have h1 := testBit_orRows j B (a / 2)
      simp only [row] at h1
      simp only [orRows, h0, Bool.cond_false, Nat.testBit_or, h1, Nat.testBit_zero]
      cases h2 : (a % 2).beq 1
      · have : a % 2 ≠ 1 := Nat.ne_of_beq_eq_false h2
        simp [this]
      · have : a % 2 = 1 := Nat.eq_of_beq_eq_true h2
        simp [this]
    · cases Nat.eq_of_beq_eq_true h0
      simp [orRows, anyBelow]

/-- `A ∪ B` -/
def bor (n : Nat) (A B : List Nat) : List Nat := rows n fun i => row A i ||| row B i

/-- `A ∩ B` -/
def band (n : Nat) (A B : List Nat) : List Nat := rows n fun i => row A i &&& row B i

/-- `A ; B`, row by row -/
def bseq (A B : List Nat) : List Nat := A.map fun a => orRows a B

/-- one squaring step, `A ∪ A ; A` -/
def bsq (A : List Nat) : List Nat := A.map fun a => a ||| orRows a A

theorem row_map {f : Nat → Nat} (hf : f 0 = 0) (A : List Nat) (i : Nat) :
    row (A.map f) i = f (row A i) := by
  unfold row
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases A[i]? <;> simp [hf]

theorem lt_of_bget {A : List Nat} {i j : Nat} (h : bget A i j = true) : i < A.length := by
  refine Nat.lt_of_not_le fun hi => ?_
  unfold bget at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi] at h
  simp at h

theorem bget_bor {n : Nat} {A B : List Nat} {i j : Nat} :
    bget (bor n A B) i j = (decide (i < n) && (bget A i j || bget B i j)) := by
  simp only [bor, bget_rows, Nat.testBit_or]; rfl

theorem bget_band {n : Nat} {A B : List Nat} {i j : Nat} :
    bget (band n A B) i j = (decide (i < n) && (bget A i j && bget B i j)) := by
  simp only [band, bget_rows, Nat.testBit_and]; rfl

theorem bget_bseq {A B : List Nat} {i j : Nat} :
    bget (bseq A B) i j = anyBelow B.length fun k => bget A i k && bget B k j := by
  show (row (bseq A B) i).testBit j = _
  rw [bseq, row_map (orRows_zero B), testBit_orRows]; rfl

theorem bget_bsq {A : List Nat} {i j : Nat} :
    bget (bsq A) i j = (bget A i j || anyBelow A.length fun k => bget A i k && bget A k j) := by
  show (row (bsq A) i).testBit j = _
  rw [bsq, row_map (by simp [orRows_zero]), Nat.testBit_or, testBit_orRows]; rfl

theorem length_bsq (A : List Nat) : (bsq A).length = A.length := List.length_map _

/-- `k` applications of `f` to `A` -/
def biter : Nat → (List Nat → List Nat) → List Nat → List Nat
  | 0, _, A => A
  | k + 1, f, A => biter k f (f A)

/-- the transitive closure, by squaring -/
def bclo (n : Nat) (A : List Nat) : List Nat := biter (Nat.log2 n + 1) bsq A

theorem length_biter_bsq : ∀ (k : Nat) (A : List Nat), (biter k bsq A).length = A.length
  | 0, _ => rfl
  | k + 1, A => (length_biter_bsq k (bsq A)).trans (length_bsq A)

/-- `C` is closed under a step of `A`: every row of `C ; A` is inside the row of `C` -/
def bclosed (C A : List Nat) : Bool := C.all fun c => (orRows c A ||| c).beq c

/-- the relation on indices below `n` -/
def IR (n : Nat) (A : List Nat) (i j : Nat) : Prop := i < n ∧ j < n ∧ bget A i j = true

theorem bsq_sound {n : Nat} {A : List Nat} {i j : Nat} (hA : A.length = n) (hj : j < n)
    (h : bget (bsq A) i j = true) : Relation.TransGen (IR n A) i j := by
  have hi : i < n := hA ▸ length_bsq A ▸ lt_of_bget h
  rw [bget_bsq, hA] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, anyBelow_iff] at h
  rcases h with h | ⟨k, hk, h1, h2⟩
  · exact .single ⟨hi, hj, h⟩
  · exact .tail (.single ⟨hi, hk, h1⟩) ⟨hk, hj, h2⟩

theorem IR_bsq {n : Nat} {A : List Nat} {i j : Nat} (h : IR n A i j) : IR n (bsq A) i j := by
  obtain ⟨hi, hj, h⟩ := h
  exact ⟨hi, hj, by rw [bget_bsq]; simp [h]⟩

theorem transGen_mono_nat {r s : Nat → Nat → Prop} (h : ∀ a b, r a b → s a b) {a b : Nat}
    (hab : Relation.TransGen r a b) : Relation.TransGen s a b := by
  induction hab with
  | single h1 => exact .single (h _ _ h1)
  | tail _ h2 ih => exact .tail ih (h _ _ h2)

theorem transGen_flatten_nat {r : Nat → Nat → Prop} {a b : Nat}
    (h : Relation.TransGen (Relation.TransGen r) a b) : Relation.TransGen r a b := by
  induction h with
  | single h1 => exact h1
  | tail _ h2 ih => exact ih.trans h2

theorem biter_sound (n : Nat) : ∀ (k : Nat) (A : List Nat) {i j : Nat}, A.length = n →
    i < n → j < n → bget (biter k bsq A) i j = true → Relation.TransGen (IR n A) i j
  | 0, _, _, _, _, hi, hj, h => .single ⟨hi, hj, h⟩
  | k + 1, _, _, _, hA, hi, hj, h =>
    transGen_flatten_nat (transGen_mono_nat (fun _ _ h => bsq_sound hA h.2.1 h.2.2)
      (biter_sound n k _ ((length_bsq _).trans hA) hi hj h))

theorem biter_sub (n : Nat) : ∀ (k : Nat) (A : List Nat) {i j : Nat},
    IR n A i j → bget (biter k bsq A) i j = true
  | 0, _, _, _, h => h.2.2
  | k + 1, _, _, _, h => biter_sub n k _ (IR_bsq h)

theorem bclosed_step {C A : List Nat} (hc : bclosed C A = true) {i k j : Nat}
    (hi : i < C.length) (hk : k < A.length) (h1 : bget C i k = true) (h2 : bget A k j = true) :
    bget C i j = true := by
  have hrow : row C i = C[i] := by simp [row, hi]
  have h := Nat.eq_of_beq_eq_true (List.all_eq_true.mp hc _ (List.getElem_mem hi))
  rw [← hrow] at h
  have hb : (orRows (row C i) A ||| row C i).testBit j = (row C i).testBit j := by rw [h]
  rw [Nat.testBit_or, testBit_orRows] at hb
  have : (anyBelow A.length fun k => (row C i).testBit k && (row A k).testBit j) = true :=
    anyBelow_iff.mpr ⟨k, hk, by simp only [Bool.and_eq_true]; exact ⟨h1, h2⟩⟩
  rw [this, Bool.true_or] at hb
  exact hb.symm

/-- In a closed relation containing `A`, every `A`-path is an edge. -/
theorem bclosed_complete {n : Nat} {C A : List Nat} (hc : bclosed C A = true)
    (hC : C.length = n) (hA : A.length = n)
    (hsub : ∀ i j, IR n A i j → bget C i j = true) {i j : Nat}
    (h : Relation.TransGen (IR n A) i j) : bget C i j = true := by
  have hi : i < n := by
    clear hsub hc
    induction h with
    | single h1 => exact h1.1
    | tail _ _ ih => exact ih
  induction h with
  | single h1 => exact hsub _ _ h1
  | tail _ hmk ih => exact bclosed_step hc (hC ▸ hi) (hA ▸ hmk.1) ih hmk.2.2

variable {Md X V O : Type}

section Eval
variable (Gs G : Graph Md X V O) (coB : Eid → Eid → Bool) (evs : List Eid)

/-- the `i`-th event -/
def evAt (i : Nat) : Eid := evs.getD i ⟨0, 0⟩

/-- a static relation on two events of the graph -/
def labB (s : Eid → Lab Md X V O → Eid → Lab Md X V O → Bool) (a b : Eid) : Bool :=
  match G.lab a, G.lab b with
  | some la, some lb => s a la b lb
  | _, _ => false

/-- the event is a read, decided (`isRB_iff`) -/
def isRB (e : Eid) : Bool := (G.lab e).any Lab.isR

/-- the event is a write, decided (`isWB_iff`) -/
def isWB (e : Eid) : Bool := (G.lab e).any Lab.isW

/-- the two events access one location, decided (`sameLocB_iff`) -/
def sameLocB [DecidableEq X] (a b : Eid) : Bool :=
  (G.loc? a).isSome && decide (G.loc? a = G.loc? b)

/-- two names are equal, decided by `Nat.beq`, which the kernel evaluates in one step -/
def eidB (a b : Eid) : Bool := a.tid.beq b.tid && a.idx.beq b.idx

/-- reads-from, `b` reading from `a` -/
def rfB (a b : Eid) : Bool :=
  match G.rf b with
    | some w => eidB w a
    | none => false

/-- from-reads, coherence decided by `coB` -/
def frB (a b : Eid) : Bool :=
  !eidB a b && match G.rf a with
    | some w0 => coB w0 b
    | none => false

/-- from-reads of a sourceless read, labels read off `Gs` -/
def frNoneB [DecidableEq X] (a b : Eid) : Bool :=
  !eidB a b && (G.rf a).isNone && isRB Gs a && isWB Gs b && sameLocB Gs a b

variable [DecidableEq X]

/-- **The rows of an expression** on the events `evs`: labels read off `Gs`, reads-from off `G`,
coherence off `coB`. (A litmus check evaluates many graphs with the same threads: with `Gs` the
graph of the threads alone, the rows of a label relation are the same terms for all of them, and
the kernel evaluates them once; `evS` extends this to every subexpression that reads labels
only.) -/
def ev : RE Md X V O → List Nat
  | .stat s => bmat evs.length fun i j => labB Gs s (evAt evs i) (evAt evs j)
  | .rf => bmat evs.length fun i j => rfB G (evAt evs i) (evAt evs j)
  | .co => bmat evs.length fun i j => coB (evAt evs i) (evAt evs j)
  | .fr => bmat evs.length fun i j => frB G coB (evAt evs i) (evAt evs j)
  | .frNone => bmat evs.length fun i j => frNoneB Gs G (evAt evs i) (evAt evs j)
  | .union a b => bor evs.length (ev a) (ev b)
  | .inter a b => band evs.length (ev a) (ev b)
  | .seq a b => bseq (ev a) (ev b)
  | .plus a => bclo evs.length (ev a)
  | .inv a => bmat evs.length fun i j => bget (ev a) j i

/-- every closure computed by `ev` is closed -/
def evOk : RE Md X V O → Bool
  | .union a b => evOk a && evOk b
  | .inter a b => evOk a && evOk b
  | .seq a b => evOk a && evOk b
  | .plus a => evOk a && bclosed (bclo evs.length (ev Gs G coB evs a)) (ev Gs G coB evs a)
  | .inv a => evOk a
  | _ => true

/-- the expression reads labels only: no reads-from, coherence or from-reads -/
def statB : RE Md X V O → Bool
  | .stat _ => true
  | .rf | .co | .fr | .frNone => false
  | .union a b | .inter a b | .seq a b => statB a && statB b
  | .plus a | .inv a => statB a

/-- no coherence: the coherence of the graph of the threads alone -/
def noCo : Eid → Eid → Bool := fun _ _ => false

/-- the rows of an expression and its closure checks, each node of its tree evaluated once -/
def evB : RE Md X V O → List Nat × Bool
  | .union a b =>
    let (ra, oa) := evB a; let (rb, ob) := evB b; (bor evs.length ra rb, oa && ob)
  | .inter a b =>
    let (ra, oa) := evB a; let (rb, ob) := evB b; (band evs.length ra rb, oa && ob)
  | .seq a b => let (ra, oa) := evB a; let (rb, ob) := evB b; (bseq ra rb, oa && ob)
  | .plus a => let (ra, oa) := evB a; let c := bclo evs.length ra; (c, oa && bclosed c ra)
  | .inv a => let (ra, oa) := evB a; (bmat evs.length fun i j => bget ra j i, oa)
  | .stat s => (ev Gs G coB evs (.stat s), true)
  | .rf => (ev Gs G coB evs .rf, true)
  | .co => (ev Gs G coB evs .co, true)
  | .fr => (ev Gs G coB evs .fr, true)
  | .frNone => (ev Gs G coB evs .frNone, true)

/-- **The rows and closure checks the checker reads**: `evB`, except that a subexpression that
reads labels only (`statB`) is evaluated on `Gs` alone. Its terms then name neither `G` nor `coB`,
so they are the same for every graph with the threads of `Gs`, and the kernel evaluates them once
for all the candidate graphs of a litmus check. -/
def evS : RE Md X V O → List Nat × Bool
  | .union a b => bif statB (.union a b) then evB Gs Gs noCo evs (.union a b) else
    let (ra, oa) := evS a; let (rb, ob) := evS b; (bor evs.length ra rb, oa && ob)
  | .inter a b => bif statB (.inter a b) then evB Gs Gs noCo evs (.inter a b) else
    let (ra, oa) := evS a; let (rb, ob) := evS b; (band evs.length ra rb, oa && ob)
  | .seq a b => bif statB (.seq a b) then evB Gs Gs noCo evs (.seq a b) else
    let (ra, oa) := evS a; let (rb, ob) := evS b; (bseq ra rb, oa && ob)
  | .plus a => bif statB (.plus a) then evB Gs Gs noCo evs (.plus a) else
    let (ra, oa) := evS a; let c := bclo evs.length ra; (c, oa && bclosed c ra)
  | .inv a => bif statB (.inv a) then evB Gs Gs noCo evs (.inv a) else
    let (ra, oa) := evS a; (bmat evs.length fun i j => bget ra j i, oa)
  | .stat s => (ev Gs Gs noCo evs (.stat s), true)
  | .rf => (ev Gs G coB evs .rf, true)
  | .co => (ev Gs G coB evs .co, true)
  | .fr => (ev Gs G coB evs .fr, true)
  | .frNone => (ev Gs G coB evs .frNone, true)

end Eval

section Spec
variable {Gs G : Graph Md X V O} {coB : Eid → Eid → Bool} {evs : List Eid}

theorem isRB_iff {e : Eid} : isRB G e = true ↔ G.isR e := (has_iff _ _).symm
theorem isWB_iff {e : Eid} : isWB G e = true ↔ G.isW e := (has_iff _ _).symm

theorem sameLocB_iff [DecidableEq X] {a b : Eid} : sameLocB G a b = true ↔ G.sameLoc a b := by
  simp [sameLocB, sameLoc_iff]

theorem labB_iff {s : Eid → Lab Md X V O → Eid → Lab Md X V O → Bool} {a b : Eid} :
    labB G s a b = true ↔ (RE.stat s).den G a b := by
  unfold labB RE.den
  cases G.lab a <;> cases G.lab b <;> simp

theorem eidB_iff {a b : Eid} : eidB a b = true ↔ a = b := by
  cases a; cases b; simp [eidB]

theorem eidB_false {a b : Eid} : eidB a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, ne_eq, eidB_iff]

theorem rfB_iff {a b : Eid} : rfB G a b = true ↔ G.rfE a b := by
  unfold rfB Graph.rfE
  cases G.rf b <;> simp [eidB_iff]

theorem frB_iff (hco : ∀ a b, coB a b = true ↔ G.co a b) {a b : Eid} :
    frB G coB a b = true ↔ G.fr a b := by
  unfold frB Graph.fr
  cases h : G.rf a <;> simp [hco, eidB_false]

theorem labB_congr (hl : Gs.lab = G.lab)
    {s : Eid → Lab Md X V O → Eid → Lab Md X V O → Bool} {a b : Eid} :
    labB Gs s a b = labB G s a b := by
  simp only [labB, hl]

theorem frNoneB_iff [DecidableEq X] (hl : Gs.lab = G.lab) {a b : Eid} :
    frNoneB Gs G a b = true ↔ G.frNone a b := by
  have hR : ∀ e, isRB Gs e = isRB G e := fun e => by simp only [isRB, hl]
  have hW : ∀ e, isWB Gs e = isWB G e := fun e => by simp only [isWB, hl]
  have hL : sameLocB Gs a b = sameLocB G a b := by unfold sameLocB Graph.loc?; rw [hl]
  simp only [frNoneB, hR, hW, hL, Graph.frNone, Bool.and_eq_true, Bool.not_eq_true', eidB_false,
    Option.isNone_iff_eq_none, isRB_iff, isWB_iff, sameLocB_iff, and_assoc]

theorem evAt_eq {i : Nat} (h : i < evs.length) : evAt evs i = evs[i] := by
  simp [evAt, List.getD_eq_getElem?_getD, h]

theorem exists_evAt {e : Eid} (h : e ∈ evs) : ∃ k < evs.length, evAt evs k = e := by
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp h
  exact ⟨k, hk, by rw [evAt_eq hk, he]⟩

variable [DecidableEq X]

omit [DecidableEq X] in
theorem length_bmat (n : Nat) (p : Nat → Nat → Bool) : (bmat n p).length = n := by simp [bmat]

theorem length_ev : ∀ e : RE Md X V O, (ev Gs G coB evs e).length = evs.length
  | .stat _ | .rf | .co | .fr | .frNone | .inv _ => length_bmat _ _
  | .union _ _ | .inter _ _ => by simp [ev, bor, band, rows]
  | .seq a _ => (List.length_map _).trans (length_ev a)
  | .plus a => (length_biter_bsq _ _).trans (length_ev a)

/-- **The rows are the denotation**, on a well-formed graph whose events are all listed, when
every closure checks. -/
theorem ev_spec (hl : Gs.lab = G.lab) (hG : G.Wf) (hco : ∀ a b, coB a b = true ↔ G.co a b)
    (hevs : ∀ e, G.mem e → e ∈ evs) :
    ∀ (e : RE Md X V O), evOk Gs G coB evs e = true → ∀ i j, i < evs.length → j < evs.length →
      (bget (ev Gs G coB evs e) i j = true ↔ e.den G (evAt evs i) (evAt evs j)) := by
  have idx : ∀ {x : Eid}, G.mem x → ∃ k < evs.length, evAt evs k = x :=
    fun hx => exists_evAt (hevs _ hx)
  intro e
  induction e with
  | stat s => intro _ i j hi hj; simp [ev, bget_bmat, hi, hj, labB_congr hl, labB_iff]
  | rf => intro _ i j hi hj; simp [ev, bget_bmat, hi, hj, RE.den, rfB_iff]
  | co => intro _ i j hi hj; simp [ev, bget_bmat, hi, hj, RE.den, hco]
  | fr => intro _ i j hi hj; simp [ev, bget_bmat, hi, hj, RE.den, frB_iff hco]
  | frNone => intro _ i j hi hj; simp [ev, bget_bmat, hi, hj, RE.den, frNoneB_iff hl]
  | union a b iha ihb =>
    intro hok i j hi hj
    simp only [evOk, Bool.and_eq_true] at hok
    simp [ev, bget_bor, hi, RE.den, Rel.union, iha hok.1 i j hi hj, ihb hok.2 i j hi hj]
  | inter a b iha ihb =>
    intro hok i j hi hj
    simp only [evOk, Bool.and_eq_true] at hok
    simp [ev, bget_band, hi, RE.den, Rel.inter, iha hok.1 i j hi hj, ihb hok.2 i j hi hj]
  | seq a b iha ihb =>
    intro hok i j hi hj
    simp only [evOk, Bool.and_eq_true] at hok
    simp only [ev, bget_bseq, length_ev, anyBelow_iff, Bool.and_eq_true, RE.den, Rel.seq]
    constructor
    · rintro ⟨k, hk, h1, h2⟩
      exact ⟨_, (iha hok.1 i k hi hk).mp h1, (ihb hok.2 k j hk hj).mp h2⟩
    · rintro ⟨z, h1, h2⟩
      obtain ⟨k, hk, rfl⟩ := idx (RE.mem_of_den hG a h1).2
      exact ⟨k, hk, (iha hok.1 i k hi hk).mpr h1, (ihb hok.2 k j hk hj).mpr h2⟩
  | plus a iha =>
    intro hok i j hi hj
    simp only [evOk, Bool.and_eq_true] at hok
    have edge : ∀ k l, IR evs.length (ev Gs G coB evs a) k l ↔
        k < evs.length ∧ l < evs.length ∧ a.den G (evAt evs k) (evAt evs l) :=
      fun k l => ⟨fun ⟨hk, hl, h⟩ => ⟨hk, hl, (iha hok.1 k l hk hl).mp h⟩,
        fun ⟨hk, hl, h⟩ => ⟨hk, hl, (iha hok.1 k l hk hl).mpr h⟩⟩
    simp only [ev, RE.den, Rel.plus]
    constructor
    · intro h
      have key : ∀ k l, Relation.TransGen (IR evs.length (ev Gs G coB evs a)) k l →
          Relation.TransGen (a.den G) (evAt evs k) (evAt evs l) := by
        intro k l hkl
        induction hkl with
        | single h1 => exact .single ((edge _ _).mp h1).2.2
        | tail _ h2 ih => exact .tail ih ((edge _ _).mp h2).2.2
      exact key _ _ (biter_sound evs.length _ _ (length_ev a) hi hj h)
    · intro h
      refine bclosed_complete hok.2 ((length_biter_bsq _ _).trans (length_ev a)) (length_ev a)
        (fun k l hkl => biter_sub _ _ _ hkl) ?_
      have key : ∀ x y, Relation.TransGen (a.den G) x y → ∀ k l, k < evs.length →
          l < evs.length → evAt evs k = x → evAt evs l = y →
          Relation.TransGen (IR evs.length (ev Gs G coB evs a)) k l := by
        intro x y hxy
        induction hxy with
        | single h1 =>
          rintro k l hk hl rfl rfl; exact .single ((edge k l).mpr ⟨hk, hl, h1⟩)
        | @tail m y _ h2 ih =>
          rintro k l hk hl rfl rfl
          obtain ⟨p, hp, rfl⟩ := idx (RE.mem_of_den hG a h2).1
          exact .tail (ih k p hk hp rfl rfl) ((edge p l).mpr ⟨hp, hl, h2⟩)
      exact key _ _ h i j hi hj rfl rfl
  | inv a iha =>
    intro hok i j hi hj
    simp only [evOk] at hok
    simp [ev, bget_bmat, hi, hj, RE.den, Rel.inv, iha hok j i hj hi]

theorem evB_eq : ∀ e : RE Md X V O, evB Gs G coB evs e = (ev Gs G coB evs e, evOk Gs G coB evs e)
  | .union a b | .inter a b | .seq a b => by simp only [evB, evB_eq a, evB_eq b, ev, evOk]
  | .plus a | .inv a => by simp only [evB, evB_eq a, ev, evOk]
  | .stat _ | .rf | .co | .fr | .frNone => by simp only [evB, evOk]

/-- An expression that reads labels only has the same rows on every graph. -/
theorem ev_stat (G' : Graph Md X V O) (coB' : Eid → Eid → Bool) :
    ∀ e : RE Md X V O, statB e = true → ev Gs G coB evs e = ev Gs G' coB' evs e
  | .stat _, _ => rfl
  | .union a b, h | .inter a b, h | .seq a b, h => by
    simp only [statB, Bool.and_eq_true] at h
    simp only [ev, ev_stat G' coB' a h.1, ev_stat G' coB' b h.2]
  | .plus a, h | .inv a, h => by
    simp only [statB] at h
    simp only [ev, ev_stat G' coB' a h]

theorem evOk_stat (G' : Graph Md X V O) (coB' : Eid → Eid → Bool) :
    ∀ e : RE Md X V O, statB e = true → evOk Gs G coB evs e = evOk Gs G' coB' evs e
  | .stat _, _ => rfl
  | .union a b, h | .inter a b, h | .seq a b, h => by
    simp only [statB, Bool.and_eq_true] at h
    simp only [evOk, evOk_stat G' coB' a h.1, evOk_stat G' coB' b h.2]
  | .plus a, h => by
    simp only [statB] at h
    simp only [evOk, evOk_stat G' coB' a h, ev_stat G' coB' a h]
  | .inv a, h => by
    simp only [statB] at h
    simp only [evOk, evOk_stat G' coB' a h]

/-- the rows and closure checks of an expression that reads labels only, from the graph of the
threads alone -/
theorem evB_stat {e : RE Md X V O} (h : statB e = true) :
    evB Gs Gs noCo evs e = (ev Gs G coB evs e, evOk Gs G coB evs e) := by
  rw [evB_eq, ev_stat (G := G) (coB := coB) Gs noCo e h,
    evOk_stat (G := G) (coB := coB) Gs noCo e h]

/-- **`evS` computes `ev` and `evOk`.** -/
theorem evS_eq : ∀ e : RE Md X V O, evS Gs G coB evs e = (ev Gs G coB evs e, evOk Gs G coB evs e)
  | .union a b => by
    cases h : statB (.union a b)
    · simp only [evS, h, Bool.cond_false, evS_eq a, evS_eq b, ev, evOk]
    · simp only [evS, h, Bool.cond_true]; exact evB_stat h
  | .inter a b => by
    cases h : statB (.inter a b)
    · simp only [evS, h, Bool.cond_false, evS_eq a, evS_eq b, ev, evOk]
    · simp only [evS, h, Bool.cond_true]; exact evB_stat h
  | .seq a b => by
    cases h : statB (.seq a b)
    · simp only [evS, h, Bool.cond_false, evS_eq a, evS_eq b, ev, evOk]
    · simp only [evS, h, Bool.cond_true]; exact evB_stat h
  | .plus a => by
    cases h : statB (.plus a)
    · simp only [evS, h, Bool.cond_false, evS_eq a, ev, evOk]
    · simp only [evS, h, Bool.cond_true]; exact evB_stat h
  | .inv a => by
    cases h : statB (.inv a)
    · simp only [evS, h, Bool.cond_false, evS_eq a, ev, evOk]
    · simp only [evS, h, Bool.cond_true]; exact evB_stat h
  | .stat _ => rfl
  | .rf | .co | .fr | .frNone => by simp only [evS, evOk]

end Spec

/-! ## Axioms and consistency -/

section Cons
variable (Gs G : Graph Md X V O) (coB : Eid → Eid → Bool) (evs : List Eid) [DecidableEq X]

/-- an axiom, decided on the rows -/
def holdsB : Ax Md X V O → Bool
  | .acyclic r => !(anyBelow evs.length fun i => bget (ev Gs G coB evs (.plus r)) i i)
  | .irrefl r => !(anyBelow evs.length fun i => bget (ev Gs G coB evs r) i i)
  | .empty r =>
    allBelow evs.length fun i => allBelow evs.length fun j => !bget (ev Gs G coB evs r) i j

/-- the closure checks an axiom needs -/
def axOk : Ax Md X V O → Bool
  | .acyclic r => evOk Gs G coB evs (.plus r)
  | .irrefl r => evOk Gs G coB evs r
  | .empty r => evOk Gs G coB evs r

/-- an axiom, decided on the rows of `evS`, and its closure checks -/
def axS : Ax Md X V O → Bool × Bool
  | .acyclic r =>
    let (m, o) := evS Gs G coB evs (.plus r); (!(anyBelow evs.length fun i => bget m i i), o)
  | .irrefl r => let (m, o) := evS Gs G coB evs r; (!(anyBelow evs.length fun i => bget m i i), o)
  | .empty r =>
    let (m, o) := evS Gs G coB evs r
    (allBelow evs.length fun i => allBelow evs.length fun j => !bget m i j, o)

theorem axS_eq (ax : Ax Md X V O) :
    axS Gs G coB evs ax = (holdsB Gs G coB evs ax, axOk Gs G coB evs ax) := by
  cases ax <;> simp only [axS, evS_eq, holdsB, axOk]

variable [DecidableEq V]

/-- values along reads-from, on the listed events -/
def valB : Bool :=
  evs.all fun r => match G.rf r with
    | some w => decide ((G.lab r).bind Lab.rval? = (G.lab w).bind Lab.wval?)
    | none => true

/-- the rule for sourceless reads, on the listed events -/
def srcB : Sourceless → Bool
  | .forbidden => evs.all fun r => !isRB G r || (G.rf r).isSome
  | .anyValue => true

/-- the closure checks of a model -/
def okB (c : Cat Md X V O) : Bool := c.axs.all (axOk Gs G coB evs)

/-- **The consistency of a cat model, decided.** -/
def consB (src : Sourceless) (c : Cat Md X V O) : Bool :=
  valB G evs && srcB G evs src && c.axs.all (holdsB Gs G coB evs)

/-- **`okB` and `consB` at once**, each axiom decided with its closure checks on `evS`
(`checkB_eq`). -/
def checkB (src : Sourceless) (c : Cat Md X V O) : Bool :=
  valB G evs && srcB G evs src &&
    c.axs.all fun ax => (axS Gs G coB evs ax).2 && (axS Gs G coB evs ax).1

theorem checkB_eq (src : Sourceless) (c : Cat Md X V O) :
    checkB Gs G coB evs src c = (okB Gs G coB evs c && consB Gs G coB evs src c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkB, okB, consB, axS_eq, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨hv, hs⟩, h⟩
    exact ⟨fun ax hax => (h ax hax).1, ⟨hv, hs⟩, fun ax hax => (h ax hax).2⟩
  · rintro ⟨ho, ⟨hv, hs⟩, hh⟩
    exact ⟨⟨hv, hs⟩, fun ax hax => ⟨ho ax hax, hh ax hax⟩⟩

end Cons

section ConsSpec
variable {Gs G : Graph Md X V O} {coB : Eid → Eid → Bool} {evs : List Eid} [DecidableEq X]

theorem holdsB_iff (hl : Gs.lab = G.lab) (hG : G.Wf) (hco : ∀ a b, coB a b = true ↔ G.co a b)
    (hevs : ∀ e, G.mem e → e ∈ evs) {ax : Ax Md X V O} (hok : axOk Gs G coB evs ax = true) :
    holdsB Gs G coB evs ax = true ↔ ax.holds G := by
  have spec := ev_spec hl hG hco hevs
  have idx : ∀ {x : Eid}, G.mem x → ∃ k < evs.length, evAt evs k = x :=
    fun hx => exists_evAt (hevs _ hx)
  cases ax with
  | acyclic r =>
    simp only [holdsB, Bool.not_eq_true', Ax.holds]
    constructor
    · intro h a ha
      obtain ⟨k, hk, rfl⟩ := idx (RE.mem_of_den hG (.plus r) ha).1
      have := (spec (.plus r) hok k k hk hk).mpr ha
      have h' : anyBelow evs.length (fun i => bget (ev Gs G coB evs (.plus r)) i i) = true :=
        anyBelow_iff.mpr ⟨k, hk, this⟩
      rw [h] at h'; cases h'
    · intro h
      cases hb : anyBelow evs.length (fun i => bget (ev Gs G coB evs (.plus r)) i i)
      · rfl
      · obtain ⟨k, hk, hkk⟩ := anyBelow_iff.mp hb
        exact absurd ((spec (.plus r) hok k k hk hk).mp hkk) (h _)
  | irrefl r =>
    simp only [holdsB, Bool.not_eq_true', Ax.holds]
    constructor
    · intro h a ha
      obtain ⟨k, hk, rfl⟩ := idx (RE.mem_of_den hG r ha).1
      have h' : anyBelow evs.length (fun i => bget (ev Gs G coB evs r) i i) = true :=
        anyBelow_iff.mpr ⟨k, hk, (spec r hok k k hk hk).mpr ha⟩
      rw [h] at h'; cases h'
    · intro h
      cases hb : anyBelow evs.length (fun i => bget (ev Gs G coB evs r) i i)
      · rfl
      · obtain ⟨k, hk, hkk⟩ := anyBelow_iff.mp hb
        exact absurd ((spec r hok k k hk hk).mp hkk) (h _)
  | empty r =>
    simp only [holdsB, Ax.holds, allBelow_iff, Bool.not_eq_true']
    constructor
    · intro h a b hab
      obtain ⟨k, hk, rfl⟩ := idx (RE.mem_of_den hG r hab).1
      obtain ⟨l, hl, rfl⟩ := idx (RE.mem_of_den hG r hab).2
      have := h k hk l hl
      rw [(spec r hok k l hk hl).mpr hab] at this; cases this
    · intro h k hk l hl
      cases hb : bget (ev Gs G coB evs r) k l
      · rfl
      · exact absurd ((spec r hok k l hk hl).mp hb) (h _ _)

variable [DecidableEq V]

omit [DecidableEq X] in
theorem valB_iff (hG : G.Wf) (hevs : ∀ e, G.mem e → e ∈ evs) : valB G evs = true ↔ G.ValOk := by
  simp only [valB, List.all_eq_true, ValOk]
  constructor
  · intro h r w hrw
    have := h r (hevs r (mem_of_rf hG hrw).1)
    simpa [hrw] using this
  · intro h r _
    cases hrw : G.rf r with
    | none => rfl
    | some w => simpa using h r w hrw

omit [DecidableEq X] [DecidableEq V] in
theorem srcB_iff (hevs : ∀ e, G.mem e → e ∈ evs) {src : Sourceless} :
    srcB G evs src = true ↔ src.ok G := by
  cases src with
  | forbidden =>
    simp only [srcB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Sourceless.ok]
    constructor
    · intro h r hr
      rcases h r (hevs r (mem_of_has hr)) with h | h
      · rw [isRB_iff.mpr hr] at h; cases h
      · exact h
    · intro h r _
      cases hr : isRB G r
      · exact .inl rfl
      · exact .inr (h r (isRB_iff.mp hr))
  | anyValue => simp [srcB, Sourceless.ok]

/-- **The decision is exact** when the closures check. -/
theorem consB_iff (hl : Gs.lab = G.lab) (hG : G.Wf) (hco : ∀ a b, coB a b = true ↔ G.co a b)
    (hevs : ∀ e, G.mem e → e ∈ evs) {src : Sourceless} {c : Cat Md X V O}
    (hok : okB Gs G coB evs c = true) : consB Gs G coB evs src c = true ↔ c.cons src G := by
  simp only [okB, List.all_eq_true] at hok
  simp only [consB, Bool.and_eq_true, List.all_eq_true, valB_iff hG hevs, srcB_iff hevs, Cat.cons]
  constructor
  · rintro ⟨⟨hv, hs⟩, h⟩
    exact ⟨hv, hs, fun ax hax => (holdsB_iff hl hG hco hevs (hok ax hax)).mp (h ax hax)⟩
  · rintro ⟨hv, hs, h⟩
    exact ⟨⟨hv, hs⟩, fun ax hax => (holdsB_iff hl hG hco hevs (hok ax hax)).mpr (h ax hax)⟩

end ConsSpec

/-! ## Graphs from lists, and their well-formedness -/

/-- **A graph from lists**: the graph of threads `thr`, reads-from pairs `rfL` (the first pair of a
read counts, `Graph.rfOf`) and coherence pairs `coL`. -/
def mkG (thr : List (List (Lab Md X V O))) (rfL coL : List (Eid × Eid)) : Graph Md X V O :=
  ⟨thr, rfOf rfL, fun a b => (a, b) ∈ coL⟩

/-- coherence of a list of pairs, decided -/
def coOf (coL : List (Eid × Eid)) (a b : Eid) : Bool := coL.any fun p => eidB p.1 a && eidB p.2 b

theorem coOf_iff {thr : List (List (Lab Md X V O))} {rfL coL : List (Eid × Eid)} (a b : Eid) :
    coOf coL a b = true ↔ (mkG thr rfL coL).co a b := by
  simp only [coOf, mkG, List.any_eq_true, Bool.and_eq_true, eidB_iff]
  constructor
  · rintro ⟨p, hp, rfl, rfl⟩; exact hp
  · intro h; exact ⟨_, h, rfl, rfl⟩

section Wf
variable [DecidableEq X]

/-- **The well-formedness of a graph from lists, decided** (`wfB_iff`). -/
def wfB (thr : List (List (Lab Md X V O))) (rfL coL : List (Eid × Eid)) : Bool :=
  let H := mkG thr rfL coL
  rfL.all (fun p => rfOf rfL p.1 != some p.2 ||
    (isRB H p.1 && isWB H p.2 && sameLocB H p.1 p.2)) &&
  coL.all (fun p => isWB H p.1 && isWB H p.2 && sameLocB H p.1 p.2 && p.1 != p.2) &&
  coL.all (fun p => coL.all fun q => p.2 != q.1 || decide ((p.1, q.2) ∈ coL)) &&
  H.events.all (fun a => H.events.all fun b =>
    !(isWB H a && isWB H b && sameLocB H a b && a != b) || decide ((a, b) ∈ coL) ||
      decide ((b, a) ∈ coL))

theorem wfB_iff {thr : List (List (Lab Md X V O))} {rfL coL : List (Eid × Eid)} :
    wfB thr rfL coL = true ↔ (mkG thr rfL coL).Wf := by
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true', decide_eq_true_eq, isRB_iff, isWB_iff, sameLocB_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨fun r w hrw => ?_, fun a b hab => ?_, fun a ha => ?_, fun a b c hab hbc => ?_,
      fun a b ha hb hab hne => ?_⟩
    · rcases h1 _ (mem_of_rfOf hrw) with h | h
      · exact absurd hrw h
      · exact ⟨h.1.1, h.1.2, h.2⟩
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h2 _ hab; exact ⟨h1, h2, h3⟩
    · exact (h2 _ ha).2 rfl
    · rcases h3 _ hab _ hbc with h | h
      · exact absurd rfl h
      · exact h
    · have hma := (mem_events a).mpr (mem_of_has ha)
      have hmb := (mem_events b).mpr (mem_of_has hb)
      rcases h4 a hma b hmb with (h | h) | h
      · exfalso; revert h; simp [isWB_iff, sameLocB_iff, ha, hb, hab, hne]
      · exact .inl h
      · exact .inr h
  · intro hw
    refine ⟨⟨⟨fun p hp => ?_, fun p hp => ?_⟩, fun p hp q hq => ?_⟩, fun a _ b _ => ?_⟩
    · by_cases h : rfOf rfL p.1 = some p.2
      · obtain ⟨h1, h2, h3⟩ := hw.rf_dom _ _ h; exact .inr ⟨⟨h1, h2⟩, h3⟩
      · exact .inl h
    · obtain ⟨h1, h2, h3⟩ := hw.co_dom _ _ hp
      refine ⟨⟨⟨h1, h2⟩, h3⟩, fun h => hw.co_irrefl p.1 ?_⟩
      have hp' : (p.1, p.1) = p := Prod.ext rfl h
      show (p.1, p.1) ∈ coL
      rw [hp']; exact hp
    · by_cases h : p.2 = q.1
      · exact .inr (hw.co_trans p.1 p.2 q.2 hp (h ▸ hq))
      · exact .inl h
    · cases hc : (isWB (mkG thr rfL coL) a && isWB (mkG thr rfL coL) b &&
          sameLocB (mkG thr rfL coL) a b && a != b)
      · exact .inl (.inl rfl)
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, isWB_iff, sameLocB_iff] at hc
        obtain ⟨⟨⟨ha, hb⟩, hl⟩, hne⟩ := hc
        rcases hw.co_total a b ha hb hl hne with h | h
        · exact .inl (.inr h)
        · exact .inr h

/-- One axiom on a graph from lists holds when its closure checks pass and `holdsB` says so, both
read from one `axS` (`axS_eq`). -/
theorem holds_of_check {thr : List (List (Lab Md X V O))} {rfL coL : List (Eid × Eid)}
    {ax : Ax Md X V O} (hw : wfB thr rfL coL = true)
    (h : ((axS (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events ax).2 &&
      (axS (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events ax).1) = true) :
    ax.holds (mkG thr rfL coL) := by
  simp only [axS_eq, Bool.and_eq_true] at h
  exact (holdsB_iff rfl (wfB_iff.mp hw) (coOf_iff (rfL := rfL))
    (fun e he => (mem_events e).mpr he) h.1).mp h.2

/-- One axiom on a graph from lists fails when its closure checks pass and `holdsB` says so, both
read from one `axS` (`axS_eq`). -/
theorem not_holds_of_check {thr : List (List (Lab Md X V O))} {rfL coL : List (Eid × Eid)}
    {ax : Ax Md X V O} (hw : wfB thr rfL coL = true)
    (h : ((axS (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events ax).2 &&
      !(axS (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events ax).1) =
        true) :
    ¬ ax.holds (mkG thr rfL coL) := by
  simp only [axS_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro hax
  have := (holdsB_iff rfl (wfB_iff.mp hw) (coOf_iff (rfL := rfL))
    (fun e he => (mem_events e).mpr he) h.1).mpr hax
  rw [h.2] at this; cases this

/-- A graph from lists is consistent when the checks pass (`checkB_eq`). -/
theorem cons_of_check [DecidableEq V] {thr : List (List (Lab Md X V O))}
    {rfL coL : List (Eid × Eid)} {src : Sourceless} {c : Cat Md X V O}
    (hw : wfB thr rfL coL = true)
    (h : checkB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events src c =
      true) :
    c.cons src (mkG thr rfL coL) := by
  simp only [checkB_eq, Bool.and_eq_true] at h
  exact (consB_iff rfl (wfB_iff.mp hw) (coOf_iff (rfL := rfL)) (fun e he => (mem_events e).mpr he)
    h.1).mp h.2

/-- A graph from lists is inconsistent when its closure checks pass (`okB`) and its consistency
check fails (`consB`). -/
theorem not_cons_of_check [DecidableEq V] {thr : List (List (Lab Md X V O))}
    {rfL coL : List (Eid × Eid)} {src : Sourceless} {c : Cat Md X V O}
    (hw : wfB thr rfL coL = true)
    (hok : okB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events c = true)
    (h : consB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events src c =
      false) :
    ¬ c.cons src (mkG thr rfL coL) := fun hc => by
  have := (consB_iff rfl (wfB_iff.mp hw) (coOf_iff (rfL := rfL))
    (fun e he => (mem_events e).mpr he) hok).mpr hc
  rw [h] at this; cases this

/-- `not_cons_of_check` with its two checks as one pair, `(okB …, consB …) = (true, false)`: one
`decide` evaluates both, and the kernel shares the rows they both read. -/
theorem not_cons_of_checkPair [DecidableEq V] {thr : List (List (Lab Md X V O))}
    {rfL coL : List (Eid × Eid)} {src : Sourceless} {c : Cat Md X V O}
    (hw : wfB thr rfL coL = true)
    (h : (okB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events c,
      consB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events src c) =
        (true, false)) :
    ¬ c.cons src (mkG thr rfL coL) := by
  simp only [Prod.mk.injEq] at h
  exact not_cons_of_check hw h.1 h.2

end Wf

end FVM.Concurrency.Check
