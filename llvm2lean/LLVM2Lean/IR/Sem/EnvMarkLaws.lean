import LLVM2Lean.IR.Sem.Callback

/-!
# The environment's fragment marks, as laws (`Mem.markEnvFrags`)

An environment step's havoc may store copies of the address of a local a live frame holds: each is
a fragment the step wrote, with no root (`Mem.envCall_held`, `Sem/Havoc.lean`). After the step,
`checkEnvStep` (`Sem/Callback.lean`) gives each such fragment the roots of the frames that hold
the local (`Mem.markEnvFrags`), which revoke it when the first of them returns (`Ptr.revokedFor`):
the environment may then no longer use the copy. This module proves that the marks reach every
such copy.

* `mem_changedRuns`: the runs `changedRuns` lists cover every offset below the size at which the
  two memories differ;
* `byteAt_markEnvFrags_of_ne`: at an offset inside a block that existed before the step, whose
  byte the step changed, the marked memory reads the step's byte marked (`Byte.envMark`);
  `byteAt_markEnvFrags`: at every other place it reads the step's byte, or that byte marked;
* `envCall_held_marked`: every copy `Mem.envCall_held` describes, inside its block, carries after
  the marks the roots `tagsOf` gives the local.

The marks cover the offsets inside each block (below its size before the step). No other offset
matters: a well-formed memory stores no byte past a block's end (`Mem.Wf.contents`), which the
environment's step keeps when each answer list ends within its block (`Mem.Wf.envCall`, as the
environment's answers are drawn), and neither the escape (`Mem.fragTargets` below `Mem.sizeOf`) nor
an access (bounds-checked) reads past it.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

/-- **A byte as the environment's marks leave it** (`Mem.markEnvFrags`): a fragment with no root,
of a pointer into a block `tagsOf` gives roots, gets those roots; every other byte is kept. -/
def Byte.envMark (tagsOf : BlockId → List Root) : Byte → Byte
  | .frag p j as =>
    if p.tags.isEmpty && !(tagsOf p.blk).isEmpty then .frag { p with tags := tagsOf p.blk } j as
    else .frag p j as
  | .bits v pm => .bits v pm
  | .unspec => .unspec

/-- A fragment with no root, into a block `tagsOf` gives roots, is marked with them. -/
theorem Byte.envMark_frag {tagsOf : BlockId → List Root} {b : BlockId} {x : BitVec 64}
    {j : Fin 8} {as : AddrSpace} (h : tagsOf b ≠ []) :
    (Byte.frag ⟨b, x, []⟩ j as).envMark tagsOf = .frag ⟨b, x, tagsOf b⟩ j as := by
  simp [Byte.envMark, h]

/-! ## The runs of changed bytes -/

/-- A fold over `List.range n` whose step keeps each covered offset covered and covers each new
offset satisfying `P` covers every offset below `n` satisfying `P`. -/
private theorem foldl_range_cover {g : List (Nat × Nat) → Nat → List (Nat × Nat)} {P : Nat → Prop}
    (hmono : ∀ acc x o, (∃ r ∈ acc, r.1 ≤ o ∧ o < r.1 + r.2) →
      ∃ r ∈ g acc x, r.1 ≤ o ∧ o < r.1 + r.2)
    (hnew : ∀ acc x, P x → ∃ r ∈ g acc x, r.1 ≤ x ∧ x < r.1 + r.2) :
    ∀ n o, o < n → P o → ∃ r ∈ (List.range n).foldl g [], r.1 ≤ o ∧ o < r.1 + r.2
  | 0, _, ho, _ => absurd ho (Nat.not_lt_zero _)
  | n + 1, o, ho, hP => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ho with ho | rfl
    · exact hmono _ _ _ (foldl_range_cover hmono hnew n o ho hP)
    · exact hnew _ _ hP

/-- **The runs cover every changed offset**: an offset below `size` at which `before` and `after`
differ lies in one of the runs `changedRuns` lists. -/
theorem mem_changedRuns {before after : Mem} {b : BlockId} {size o : Nat} (ho : o < size)
    (hne : before.byteAt b o ≠ after.byteAt b o) :
    ∃ r ∈ changedRuns before after b size, r.1 ≤ o ∧ o < r.1 + r.2 := by
  unfold changedRuns
  simp only [List.mem_reverse]
  refine foldl_range_cover (P := fun o => before.byteAt b o ≠ after.byteAt b o) ?_ ?_ size o ho hne
  · intro acc x o ⟨r, hr, h1, h2⟩
    split
    · exact ⟨r, hr, h1, h2⟩
    · split
      · rename_i st n rest
        split
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨_, List.mem_cons_self .., h1, by simp only at h2 ⊢; omega⟩
          · exact ⟨r, List.mem_cons_of_mem _ hr, h1, h2⟩
        · exact ⟨r, List.mem_cons_of_mem _ hr, h1, h2⟩
      · cases hr
  · intro acc x hx
    split
    · rename_i h; exact absurd (beq_iff_eq.mp h) hx
    · split
      · rename_i st n rest
        split
        · rename_i h
          have := beq_iff_eq.mp h
          exact ⟨_, List.mem_cons_self .., by simp only; omega, by simp only; omega⟩
        · exact ⟨_, List.mem_cons_self .., by simp, by simp⟩
      · exact ⟨_, List.mem_cons_self .., by simp, by simp⟩

/-! ## The marks -/

/-- The marks' fold keeps this: at the places `D` already visited the memory reads the step's byte
marked, elsewhere the step's byte. -/
private def MarkInv (after : Mem) (tagsOf : BlockId → List Root) (D : BlockId → Nat → Prop)
    (mm : Mem) : Prop :=
  ∀ c o, (D c o → mm.byteAt c o = (after.byteAt c o).envMark tagsOf) ∧
    (¬ D c o → mm.byteAt c o = after.byteAt c o)

private theorem MarkInv.congr {after : Mem} {tagsOf : BlockId → List Root}
    {D D' : BlockId → Nat → Prop} {mm : Mem} (hD : ∀ c o, D c o ↔ D' c o)
    (h : MarkInv after tagsOf D mm) : MarkInv after tagsOf D' mm := fun c o =>
  ⟨fun hd => (h c o).1 ((hD c o).mpr hd), fun hd => (h c o).2 fun h' => hd ((hD c o).mp h')⟩

/-- A fold whose step visits the places `S x` keeps the invariant, over the places of every step. -/
private theorem markInv_foldl {α : Type} {after : Mem} {tagsOf : BlockId → List Root}
    {f : Mem → α → Mem} {S : α → BlockId → Nat → Prop}
    (hf : ∀ D mm x, MarkInv after tagsOf D mm →
      MarkInv after tagsOf (fun c o => D c o ∨ S x c o) (f mm x)) :
    ∀ (l : List α) (D : BlockId → Nat → Prop) (mm : Mem), MarkInv after tagsOf D mm →
      MarkInv after tagsOf (fun c o => D c o ∨ ∃ x ∈ l, S x c o) (l.foldl f mm)
  | [], _, _, h => h.congr fun c o => by simp
  | x :: l, D, mm, h => by
    rw [List.foldl_cons]
    exact (markInv_foldl hf l _ _ (hf D mm x h)).congr fun c o => by simp [or_assoc]

/-- Visiting a place whose byte the marks keep changes nothing. -/
private theorem MarkInv.keep {after : Mem} {tagsOf : BlockId → List Root}
    {D : BlockId → Nat → Prop} {mm : Mem} {b : BlockId} {q : Nat}
    (h : MarkInv after tagsOf D mm) (hx : (after.byteAt b q).envMark tagsOf = after.byteAt b q) :
    MarkInv after tagsOf (fun c o => D c o ∨ (c = b ∧ o = q)) mm := by
  intro c o
  by_cases hco : c = b ∧ o = q
  · obtain ⟨rfl, rfl⟩ := hco
    refine ⟨fun _ => ?_, fun hn => absurd (.inr ⟨rfl, rfl⟩) hn⟩
    by_cases hd : D c o
    · exact (h c o).1 hd
    · rw [(h c o).2 hd, hx]
  · refine ⟨fun hd => (h c o).1 (hd.resolve_right hco), fun hn => (h c o).2 fun hd => hn (.inl hd)⟩

/-- Visiting a place by writing its byte marked. -/
private theorem MarkInv.write {after : Mem} {tagsOf : BlockId → List Root}
    {D : BlockId → Nat → Prop} {mm : Mem} {b : BlockId} {q : Nat} {y : Byte}
    (h : MarkInv after tagsOf D mm) (hy : (after.byteAt b q).envMark tagsOf = y) :
    MarkInv after tagsOf (fun c o => D c o ∨ (c = b ∧ o = q)) (mm.writeBytes b q [y]) := by
  intro c o
  by_cases hco : c = b ∧ o = q
  · obtain ⟨rfl, rfl⟩ := hco
    refine ⟨fun _ => ?_, fun hn => absurd (.inr ⟨rfl, rfl⟩) hn⟩
    simp [hy]
  · have hw : (mm.writeBytes b q [y]).byteAt c o = mm.byteAt c o := by
      rw [Mem.byteAt_writeBytes]
      split
      · rename_i hh
        obtain ⟨rfl, h1, h2⟩ := hh
        exact absurd ⟨rfl, by simp at h2; omega⟩ hco
      · rfl
    rw [hw]
    exact ⟨fun hd => (h c o).1 (hd.resolve_right hco), fun hn => (h c o).2 fun hd => hn (.inl hd)⟩

/-- The places the marks visit: an offset of a run of changed bytes of a block that existed before
the step and whose bytes the step changed. -/
private def MarkCov (before after : Mem) (c : BlockId) (o : Nat) : Prop :=
  c < after.blocks.size ∧ ∃ k, before.meta? c = some k ∧
    before.readBytes c 0 k.size ≠ after.readBytes c 0 k.size ∧
    ∃ r ∈ changedRuns before after c k.size, r.1 ≤ o ∧ o < r.1 + r.2

private theorem markInv_markEnvFrags (before after : Mem) (tagsOf : BlockId → List Root) :
    MarkInv after tagsOf (MarkCov before after) (Mem.markEnvFrags before after tagsOf) := by
  have h₀ : MarkInv after tagsOf (fun _ _ => False) after := fun _ _ => ⟨False.elim, fun _ => rfl⟩
  unfold Mem.markEnvFrags
  refine (markInv_foldl (S := fun b c o => c = b ∧ ∃ k, before.meta? b = some k ∧
      before.readBytes b 0 k.size ≠ after.readBytes b 0 k.size ∧
      ∃ r ∈ changedRuns before after b k.size, r.1 ≤ o ∧ o < r.1 + r.2) ?_ _ _ _ h₀).congr ?_
  · intro D mm b h
    dsimp only
    split
    · rename_i k hk
      split
      · rename_i heq
        exact h.congr fun c o => by
          simp only [hk, Option.some.injEq, exists_eq_left', beq_iff_eq.mp heq, ne_eq,
            not_true_eq_false, false_and, and_false, or_false]
      · rename_i hne
        refine (markInv_foldl (S := fun r c o => c = b ∧ r.1 ≤ o ∧ o < r.1 + r.2) ?_ _ _ _ h).congr
          fun c o => ?_
        · intro D mm r h
          obtain ⟨o, n⟩ := r
          dsimp only
          refine (markInv_foldl (S := fun i c o' => c = b ∧ o' = o + i) ?_ _ _ _ h).congr
            fun c o' => ?_
          · intro D mm i h
            split
            · rename_i p j as hb
              split
              · exact h.write (by rw [hb]; simp_all [Byte.envMark])
              · exact h.keep (by rw [hb]; simp_all [Byte.envMark])
            · rename_i hb; exact h.keep (by simp [hb, Byte.envMark])
            · rename_i hb; exact h.keep (by simp [hb, Byte.envMark])
          · simp only [List.mem_range]
            constructor
            · rintro (hd | ⟨i, hi, rfl, rfl⟩)
              · exact .inl hd
              · exact .inr ⟨rfl, by omega, by omega⟩
            · rintro (hd | ⟨rfl, h1, h2⟩)
              · exact .inl hd
              · exact .inr ⟨o' - o, by omega, rfl, by omega⟩
        · have hne' : before.readBytes b 0 k.size ≠ after.readBytes b 0 k.size := by
            simpa using hne
          constructor
          · rintro (hd | ⟨r, hr, rfl, h1, h2⟩)
            · exact .inl hd
            · exact .inr ⟨rfl, k, hk, hne', r, hr, h1, h2⟩
          · rintro (hd | ⟨rfl, k', hk', hne'', r, hr, h1, h2⟩)
            · exact .inl hd
            · rw [hk] at hk'; cases hk'
              exact .inr ⟨r, hr, rfl, h1, h2⟩
    · rename_i hk
      exact h.congr fun c o => by simp [hk]
  · intro c o
    simp only [MarkCov, List.mem_range, false_or]
    constructor
    · rintro ⟨b, hb, rfl, hc⟩; exact ⟨hb, hc⟩
    · rintro ⟨hb, hc⟩; exact ⟨c, hb, rfl, hc⟩

/-- **The marks reach every changed byte inside its block**: at an offset below the size of a
block that existed before the step, where the step changed the byte, the marked memory reads the
step's byte marked (`Byte.envMark`). -/
theorem byteAt_markEnvFrags_of_ne {before after : Mem} {tagsOf : BlockId → List Root}
    {c : BlockId} {k : BlockMeta} {o : Nat} (hc : c < after.blocks.size)
    (hk : before.meta? c = some k) (ho : o < k.size)
    (hne : before.byteAt c o ≠ after.byteAt c o) :
    (Mem.markEnvFrags before after tagsOf).byteAt c o = (after.byteAt c o).envMark tagsOf := by
  refine (markInv_markEnvFrags before after tagsOf c o).1 ⟨hc, k, hk, fun heq => hne ?_, ?_⟩
  · have := congrArg (·[o]?) heq
    simpa [Mem.readBytes, ho] using this
  · exact mem_changedRuns ho hne

/-- **The marks change nothing else**: every byte of the marked memory is the step's, or the
step's marked (`Byte.envMark`: only a fragment with no root changes). -/
theorem byteAt_markEnvFrags (before after : Mem) (tagsOf : BlockId → List Root) (c : BlockId)
    (o : Nat) :
    (Mem.markEnvFrags before after tagsOf).byteAt c o = after.byteAt c o ∨
      (Mem.markEnvFrags before after tagsOf).byteAt c o = (after.byteAt c o).envMark tagsOf := by
  by_cases hd : MarkCov before after c o
  · exact .inr ((markInv_markEnvFrags before after tagsOf c o).1 hd)
  · exact .inl ((markInv_markEnvFrags before after tagsOf c o).2 hd)

/-- An environment step keeps the number of blocks. -/
theorem Mem.envCall_blocks_size {a : FnAttrs} {args held frags roots scan : List BlockId}
    {live : Nat → Bool} {lim : Option Nat} {m m' : Mem} {ans : List (List Nat)} {fs : List Nat}
    (h : m.envCall a args held frags roots scan live lim ans fs = .ok m') :
    m'.blocks.size = m.blocks.size := by
  obtain ⟨m₁, h₁, rfl⟩ := Mem.envCall_eq_ok h
  simp only [Mem.envApply, Mem.envFrees_size, (Mem.havocAll_blocks ..).1]
  exact (Mem.escExt_envEscape h₁).size

/-- **Every copy `Mem.envCall_held` describes gets the holding frames' roots**: after an
environment step (`Mem.envCall`) that leaves the local `b` unescaped, each byte inside a block that
the escape would follow to `b` is, once marked (`Mem.markEnvFrags`, as `checkEnvStep` marks it with
the roots `tagsOf` gives `b`), a fragment of a pointer into `b` that carries those roots. -/
theorem Mem.envCall_held_marked {m m' : Mem} {a : FnAttrs}
    {args held frags roots scan : List BlockId} {live : Nat → Bool} {lim : Option Nat}
    {ans : List (List Nat)} {fs : List Nat} {b : BlockId}
    (he : m.isEscaped b = false) (hm : ∀ k, m.meta? b = some k → k.moduleLevel = false)
    (hf : ∀ c o, (m.byteAt c o).reachBlk? live ≠ some b) (hr : b ∉ roots)
    (h : m.envCall a args held frags roots scan live lim ans fs = .ok m')
    {tagsOf : BlockId → List Root} (ht : tagsOf b ≠ []) {c : BlockId} {k : BlockMeta} {o : Nat}
    (hk : m.meta? c = some k) (ho : o < k.size) (hcb : (m'.byteAt c o).reachBlk? live = some b) :
    ∃ x j, (Mem.markEnvFrags m m' tagsOf).byteAt c o = .frag ⟨b, x, tagsOf b⟩ j 0 := by
  obtain ⟨-, -, hcp⟩ := Mem.envCall_held he hm hf hr h
  obtain ⟨hne, x, j, hx⟩ := hcp c o hcb
  have hc : c < m'.blocks.size := by
    rw [Mem.envCall_blocks_size h]
    exact (Array.getElem?_eq_some_iff.mp hk).1
  refine ⟨x, j, ?_⟩
  rw [byteAt_markEnvFrags_of_ne hc hk ho (Ne.symm hne), hx, Byte.envMark_frag ht]

end LLVM2Lean.IR
