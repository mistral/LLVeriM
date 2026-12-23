import LLVM2Lean.IR.Memory.Wf

/-!
# No heap block is dead

`free_agree` (`Equiv/Ops/MemHeap.lean`) takes `hdead`: the freed pointer's block, if a heap block,
is not `.dead`. LLVM2Lean's `free` accepts a dead heap block (`Mem.free` rejects only `.freed`),
whose bytes `MemRel` no longer relates, so the hypothesis is needed for the statement; but no
operation makes a heap block dead. The only writers of `.dead` are `endAll` (`popFrame`: the
innermost frame's blocks, stack blocks by `Wf.owned`), `lifetime` end (a block of the frame, a stack
block by `Wf.owned`, or one already dead) and `alloca` with `startsDead` (a `.stack` block).

`HeapNotDead m` is that invariant. It holds of `Mem.empty` and is preserved by `pushFrame`,
`malloc`, `free`, `store`, `memset`, `memcpy`, `alloca`, and, under `Mem.Wf`, by `popFrame` and
`lifetime`; so `hdead` is discharged by `HeapNotDead.hdead` on every state the semantics reaches
through these operations. The remaining LLVM2Lean memory operations (globals at initialisation,
`calloc`, `realloc`, `stackrestore`, the copy blocks of `byval`, the meta-only flags) and the
lemma over every operation, `heapNotDead_step`, are in `HeapNotDeadF4.lean`, under the second
invariant `CopyStack`; initialisation is in `HeapNotDeadF4Init.lean`.
-/

namespace Equiv.Ops
open LLVM2Lean.IR

/-- **No heap block is dead** (LLVM2Lean side): every block of kind `.heap fam` is alive or freed. -/
def HeapNotDead (m : Mem) : Prop :=
  ∀ b k fam, m.meta? b = some k → k.kind = .heap fam → k.live ≠ .dead

namespace HeapNotDead
variable {m m' : Mem}

theorem of_meta (h : HeapNotDead m) (he : ∀ b, m'.meta? b = m.meta? b) : HeapNotDead m' :=
  fun b k fam hk => h b k fam (by rw [← he]; exact hk)

theorem empty : HeapNotDead Mem.empty := by
  intro b k fam hk hkind
  simp only [Mem.empty, Mem.meta?] at hk
  match b, hk with
  | 0, hk => cases hk; simp [BlockMeta.null] at hkind

theorem pushFrame (h : HeapNotDead m) : HeapNotDead m.pushFrame := h.of_meta fun _ => rfl

theorem writeBytes (h : HeapNotDead m) (b : BlockId) (o : Nat) (bs : List Byte) :
    HeapNotDead (m.writeBytes b o bs) := h.of_meta fun _ => rfl

theorem setLive (h : HeapNotDead m) (b : BlockId) {l : Live} (hl : l ≠ .dead) :
    HeapNotDead (m.setLive b l) := by
  intro b' k fam hk hkind
  rw [Mem.setLive, Mem.meta?_modifyMeta] at hk
  split at hk
  · cases hm : m.meta? b' <;> rw [hm] at hk <;> cases hk
    exact hl
  · exact h b' k fam hk hkind

theorem malloc {fam : Fam} {size align c : Nat} {s : Bool} {p : Ptr} (h : HeapNotDead m)
    (hm : m.malloc fam size align s c = .ok (p, m')) : HeapNotDead m' := by
  unfold Mem.malloc at hm
  split at hm
  · cases hm; exact h
  · obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok hm
    intro b k fam' hk hkind
    rw [Mem.meta?_push] at hk
    split at hk
    · cases hk; simp
    · exact h b k fam' hk hkind

theorem free {fam : Fam} {p : PPtr} (h : HeapNotDead m) (hm : m.free fam p = .ok m') :
    HeapNotDead m' := by
  cases p with
  | poison => simp [Mem.free, Mem.ub] at hm
  | noprov a =>
    simp only [Mem.free] at hm
    split at hm
    · cases hm; exact h
    · cases hm
  | val q =>
    by_cases hq : q = Ptr.null
    · subst hq; simp [Mem.free] at hm; subst hm; exact h
    · obtain ⟨k, -, -, -, -, rfl⟩ := Mem.free_eq_ok hm hq
      exact h.setLive _ (by simp)

theorem store {t : Ty} {p : PPtr} {v : Val} {a : Nat} (h : HeapNotDead m)
    (hm : m.store t p v a = .ok m') : HeapNotDead m' := by
  obtain ⟨q, k, -, -, -, -, rfl⟩ := Mem.store_eq_ok hm
  exact h.writeBytes _ _ _

theorem memset {d : PPtr} {v : PVal 8} {len : Nat} (h : HeapNotDead m)
    (hm : m.memset d v len = .ok m') : HeapNotDead m' := by
  by_cases hl : len = 0
  · simp [Mem.memset, hl, pure, Except.pure] at hm; subst hm; exact h
  cases d with
  | poison => simp [Mem.memset, hl, Mem.deref, Mem.ub, bind, Except.bind] at hm
  | noprov _ => simp [Mem.memset, hl, Mem.deref, bind, Except.bind] at hm
  | val d =>
    simp only [Mem.memset, hl, ite_false, Mem.deref_val, bind, Except.bind, pure, Except.pure] at hm
    cases hd : m.check d len 1 .write with
    | error e => simp [hd] at hm
    | ok kd =>
      simp only [hd, Except.ok.injEq] at hm
      subst hm
      exact h.writeBytes _ _ _

theorem memcpy {d s : PPtr} {len : Nat} (h : HeapNotDead m) (hm : m.memcpy d s len = .ok m') :
    HeapNotDead m' := by
  by_cases hl : len = 0
  · simp [Mem.memcpy, hl] at hm; subst hm; exact h
  obtain ⟨d, s, rfl, rfl⟩ := Mem.memcpy_ok_val hm hl
  obtain ⟨ks, kd, -, -, -, -, rfl⟩ := Mem.memcpy_eq_ok hm hl
  exact h.writeBytes _ _ _

theorem alloca {size align c : Nat} {d : Bool} {p : Ptr} (h : HeapNotDead m)
    (hm : m.alloca size align d c = .ok (p, m')) : HeapNotDead m' := by
  intro b k fam hk hkind
  by_cases hb : b = p.blk
  · obtain ⟨fr, frs, x, -, -, -, rfl, rfl⟩ := Mem.alloca_eq_ok hm
    subst hb
    simp [Mem.meta?] at hk
    subst hk; cases hkind
  · rw [Mem.meta?_alloca hm hb] at hk
    exact h b k fam hk hkind

theorem popFrame (h : HeapNotDead m) (hw : m.Wf) (hm : m.popFrame = .ok m') : HeapNotDead m' := by
  cases hf : m.frames with
  | nil => simp [Mem.popFrame, hf] at hm
  | cons fr frs =>
    intro b k fam hk hkind
    rw [Mem.meta?_popFrame hf hm b] at hk
    cases hk0 : m.meta? b with
    | none => rw [hk0] at hk; cases hk
    | some k0 =>
      rw [hk0] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      by_cases hb : b ∈ fr.blks
      · obtain ⟨k1, hk1, hs, -⟩ := hw.owned fr (by simp [hf]) b hb
        rw [hk0] at hk1; cases hk1
        simp only [hb, ite_true] at hk; subst hk
        rw [hs] at hkind; cases hkind
      · simp only [hb, ite_false] at hk; subst hk
        exact h b _ fam hk0 hkind

theorem lifetime {start : Bool} {p : PPtr} (h : HeapNotDead m) (hw : m.Wf)
    (hm : m.lifetime start p = .ok m') : HeapNotDead m' := by
  cases p with
  | poison => cases hm; exact h
  | noprov _ => simp [Mem.lifetime, Mem.ub] at hm
  | val q =>
    obtain ⟨fr, frs, k, hf, hk, hown, -, rfl⟩ := Mem.lifetime_eq_ok hm
    cases start
    · intro b k' fam hk' hkind
      simp only [Bool.false_eq_true, ite_false] at hk'
      rw [Mem.setLive, Mem.meta?_modifyMeta] at hk'
      split at hk'
      · rename_i hb; subst hb
        rw [hk] at hk'; cases hk'
        rcases hown with hown | ⟨-, hd⟩
        · obtain ⟨k1, hk1, hs, -⟩ := hw.owned fr (by simp [hf]) q.blk hown
          rw [hk] at hk1; cases hk1; simp only at hkind; rw [hs] at hkind; cases hkind
        · exact absurd hd (h q.blk k fam hk hkind)
      · exact h b k' fam hk' hkind
    · simp only [ite_true]
      exact (h.setLive q.blk (by simp)).of_meta fun _ => rfl

/-- **`free_agree`'s `hdead`** from the invariant. -/
theorem hdead (h : HeapNotDead m) (b : BlockId) :
    ∀ k fam, m.meta? b = some k → k.kind = .heap fam → k.live ≠ .dead :=
  fun k fam => h b k fam

end HeapNotDead
end Equiv.Ops
