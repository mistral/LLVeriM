import Equiv.Ops.MemInvVOnly

/-!
# Late pairing of a Vellvm-only allocation

The two sides of a program entry allocate in different orders: Vellvm's `build_main_args` and
`build_global_environment` allocate everything in its globals' frame before `@main` is called, while
LLVM2Lean's `initModule` and `argvSetup` allocate their blocks in another order (`argv` after the
module, for example). The allocations Vellvm makes first are recorded as Vellvm-only (`VOnly`,
`MemInv.alloca_vonly_global`, `MemInv.store_vonly`). When LLVM2Lean later allocates the block that
corresponds to one of them, that id is **paired late**: it is mapped to the fresh block, and stops
being Vellvm-only.

* `MemRel.pair_late` / `MemInv.pair_late`: Vellvm's state is unchanged; LLVM2Lean allocates a fresh
  frameless alive block of kind `.global`, `.const` or `.func` and writes `lbs` at its start. The
  Vellvm-only id `aid`, whose bytes are exactly `[base, base + n)`, is mapped to the block with size
  `n`. Every Vellvm byte must be related to LLVM2Lean's byte at the same offset (`lbs`, or poison
  past it); LLVM2Lean's block may be larger than Vellvm's allocation (`n ≤ size`), as for `argv`'s
  16-byte array against Vellvm's `[1 x ptr]`, or a code block (`.func`, size 0).
* `MemInv.pair_late_func`: the code-block case (`allocFunc`, nothing written).

The map after pairing is not an extension (`MemMap.Le`) of the map before: `Le.vo` keeps Vellvm-only
ids unmapped forever. Late pairing is therefore for the entry only, where the map is existential
(`∃ μ0, MemInv μ0 …`); no later step compares it with an earlier map.

Equations only; the axioms are propext, Classical.choice and Quot.sound.
-/

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open LLVM2Lean.IR (Mem Live BlockId BlockMeta Ptr Kind Byte)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- `CellRel` along a map that keeps the old entries and the padding (not necessarily `vo`). -/
theorem _root_.Equiv.Bridge.CellRel.mono_ι {μ μ' : MemMap} (hι : ∀ aid e, μ.ι.blockOf aid = some e → μ'.ι.blockOf aid = some e)
    (hpad : μ'.pad = μ.pad) {b : BlockId} {k : BlockMeta} {o : Nat} {mb : memory_byte} {lb : Byte} :
    CellRel μ b k o mb lb → CellRel μ' b k o mb lb := by
  rintro (hb | ⟨hp, hk, hpo, hl⟩)
  · exact .inl (ByteRel.mono hι hb)
  · exact .inr ⟨hpad ▸ hp, hk, ByteRel.mono hι hpo, hl⟩

/-- A Vellvm-only id other than the paired one stays Vellvm-only. -/
theorem _root_.Equiv.Bridge.VOnly.extend_ne {μ : MemMap} {aid x : N} (hx : x ≠ aid) (b : BlockId) (base : Z) (n : Nat)
    (h : VOnly μ.ι μ.vo x) : VOnly (μ.extend aid b base n).ι (μ.extend aid b base n).vo x :=
  ⟨h.1, by simp [MemMap.extend, hx, h.2]⟩

/-- **Late pairing under `MemRel`** (module docstring). -/
theorem _root_.Equiv.Bridge.MemRel.pair_late {μ : MemMap} {s : VState} {m m1 : Mem} (hmem : MemRel μ s m) (hw : m.Wf)
    {g : List VPtr} (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g)
    {aid : N} (hvo : VOnly μ.ι μ.vo aid) (base : Z) (n : Nat)
    (hown : ∀ a mb, read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a =
        some (mb, some aid) → base.toInt ≤ a.toInt ∧ (a.toInt - base.toInt).toNat < n)
    (hfull : ∀ o < n, ∃ mb, read_byte_raw_mem (Memory_stack_memory (state_memory_stack s))
        (Z.ofInt (base.toInt + o)) = some (mb, some aid))
    {size al c : Nat} {kind : Kind} {u l : Bool} {sp r} {q : Ptr}
    (hL : m.alloc size al kind .alive c u l sp r false = .ok (q, m1))
    (hkind : kind = .global ∨ kind = .const ∨ kind = .func)
    (hsize : n ≤ size ∨ kind = .func) (lbs : List Byte)
    (hrel : ∀ (o : Nat) mb, o < n → o < size →
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) (Z.ofInt (base.toInt + o)) =
        some (mb, some aid) →
      ByteRel (μ.extend aid q.blk base n).ι mb (lbs.getD o Byte.poison)) :
    MemRel (μ.extend aid q.blk base n) s (m1.writeBytes q.blk 0 lbs) := by
  obtain ⟨x, -, hq, hm'⟩ := LLVM2Lean.IR.Mem.alloc_eq_ok hL
  have hqb : q.blk = m.blocks.size := by rw [hq]
  have hmo : ∀ b, b ≠ q.blk → (m1.writeBytes q.blk 0 lbs).meta? b = m.meta? b := fun b hb => by
    have : ¬ b = m.blocks.size := by rw [← hqb]; exact hb
    rw [LLVM2Lean.IR.Mem.meta?_writeBytes, hm', LLVM2Lean.IR.Mem.meta?_push]; simp [this]
  obtain ⟨kq, hkq', hkqs, hkqk, hkql, hkqc⟩ : ∃ kq : BlockMeta,
      (m1.writeBytes q.blk 0 lbs).meta? q.blk = some kq ∧ kq.size = size ∧
      kq.kind = kind ∧ kq.live = .alive ∧ kq.copy = false := by
    rw [LLVM2Lean.IR.Mem.meta?_writeBytes, hm', LLVM2Lean.IR.Mem.meta?_push,
      ite_eq_left_of_eq_true _ _ (eq_true hqb)]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  have hfq : m.meta? q.blk = none := by
    rw [hqb]; simp [LLVM2Lean.IR.Mem.meta?]
  have hq0 : q.blk ≠ 0 := by rw [hqb]; exact Nat.ne_of_gt hw.nonnull
  have hne : ∀ b k, m.meta? b = some k → b ≠ q.blk := fun b k hk he => by
    rw [he, hfq] at hk; cases hk
  have hby : ∀ b o, b ≠ q.blk → (m1.writeBytes q.blk 0 lbs).byteAt b o = m.byteAt b o := fun b o hb => by
    rw [LLVM2Lean.IR.Mem.byteAt_writeBytes, dif_neg (fun h => hb h.1.symm), hm']; rfl
  have hpq0 : ∀ o, m.byteAt q.blk o = Byte.poison := fun o => by
    unfold LLVM2Lean.IR.Mem.byteAt
    apply Std.ExtTreeMap.getD_eq_fallback
    intro hmem
    obtain ⟨k, hk, -⟩ := hw.contents _ _ hmem
    rw [hfq] at hk; cases hk
  have hpq : ∀ o, (m1.writeBytes q.blk 0 lbs).byteAt q.blk o = lbs.getD o Byte.poison := fun o => by
    rw [LLVM2Lean.IR.Mem.byteAt_writeBytes]
    split
    · rename_i h; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show o < lbs.length by omega)]
    · rename_i h
      have : ¬ o < lbs.length := fun h' => h ⟨rfl, Nat.zero_le _, by omega⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none, hm']
      exact hpq0 o
  have hfrm : (m1.writeBytes q.blk 0 lbs).frames = m.frames := by
    rw [LLVM2Lean.IR.Mem.frames_writeBytes, hm']
  have hιx : ∀ x, x ≠ aid → (μ.extend aid q.blk base n).ι.blockOf x = μ.ι.blockOf x := fun x hx => by
    simp [MemMap.extend, hx]
  have hsx : ∀ x, x ≠ aid → (μ.extend aid q.blk base n).size x = μ.size x := fun x hx => by
    simp [MemMap.extend, hx]
  have hιa : (μ.extend aid q.blk base n).ι.blockOf aid = some (q.blk, base) := by simp [MemMap.extend]
  have hsa : (μ.extend aid q.blk base n).size aid = n := by simp [MemMap.extend]
  have hxa : ∀ x e, μ.ι.blockOf x = some e → x ≠ aid := fun x e hx he => by
    rw [he, hvo.2] at hx; cases hx
  have hle_ι : ∀ x e, μ.ι.blockOf x = some e → (μ.extend aid q.blk base n).ι.blockOf x = some e :=
    fun x e hx => (hιx x (hxa x e hx)).trans hx
  have hvo' : ∀ x, VOnly μ.ι μ.vo x → x ≠ aid →
      VOnly (μ.extend aid q.blk base n).ι (μ.extend aid q.blk base n).vo x :=
    fun x hx hne => VOnly.extend_ne hne _ _ _ hx
  obtain ⟨h1, h2, h3, h4, h5, ⟨fs, g', h6a, h6b, h6c⟩, h7⟩ := hmem
  rw [hst] at h6a
  have hfs : fs = [] ∧ g' = g := by
    cases fs with
    | nil => simp [framesV] at h6a; exact ⟨rfl, h6a.symm⟩
    | cons _ fs => simp [framesV] at h6a
  obtain ⟨rfl, hgg⟩ := hfs
  rw [hgg] at h6c
  have hmf : m.frames = [] := by
    generalize m.frames = frs at h6b; cases h6b; rfl
  refine ⟨⟨fun x b base' hx => ?_, fun x x' b b1 b2 hx hx' => ?_⟩, fun x b base' hx => ?_,
    fun a mb aid' ha => ?_, fun x b base' k o hx hk hl ho => ?_, fun b k hb0 hk hl hsz hcp => ?_,
    ?_, ?_⟩
  · by_cases e : x = aid
    · subst e; rw [hιa] at hx; cases hx; exact hq0
    · rw [hιx x e] at hx; exact h1.1 x b base' hx
  · by_cases e1 : x = aid <;> by_cases e2 : x' = aid
    · rw [e1, e2]
    · subst e1; rw [hιa] at hx; cases hx; rw [hιx x' e2] at hx'
      obtain ⟨k, hk⟩ := h2 x' _ _ hx'; rw [hfq] at hk; cases hk
    · subst e2; rw [hιa] at hx'; cases hx'; rw [hιx x e1] at hx
      obtain ⟨k, hk⟩ := h2 x _ _ hx; rw [hfq] at hk; cases hk
    · rw [hιx x e1] at hx; rw [hιx x' e2] at hx'; exact h1.2 x x' b b1 b2 hx hx'
  · by_cases e : x = aid
    · subst e; rw [hιa] at hx; cases hx; exact ⟨kq, hkq'⟩
    · rw [hιx x e] at hx; obtain ⟨k, hk⟩ := h2 x b base' hx
      exact ⟨k, (hmo b (hne b k hk)).trans hk⟩
  · rcases h3 a mb aid' ha with ⟨x, e1, hvx⟩ | ⟨x, b, b', k, e1, e2, e3, e4, e5, e6, e7, e8⟩
    · by_cases hxa' : x = aid
      · subst hxa'; subst e1
        obtain ⟨hlo, hlt⟩ := hown a mb ha
        have hao : a = Z.ofInt (base.toInt + ((a.toInt - base.toInt).toNat : Nat)) := by
          rw [← Equiv.Bridge.Num.Z_ofInt_toInt a]; congr 1; rw [Z.toInt_ofInt]; omega
        refine .inr ⟨x, q.blk, base, kq, rfl, hιa, hkq', hlo, by rw [hsa]; exact hlt, fun _ => ?_,
          (fun h => by rw [hkql] at h; cases h), (by rw [hkql]; simp)⟩
        split
        · rename_i hc
          rw [hkqs] at hc
          left; rw [hpq]
          exact hrel _ mb hlt hc (hao ▸ ha)
        · rename_i hc
          rcases hsize with hs | hs
          · rw [hkqs] at hc; omega
          · rw [hkqk, hs]
      · exact .inl ⟨x, e1, hvo' x hvx hxa'⟩
    · have hx := hxa x _ e2
      have hb := hne b k e3
      refine .inr ⟨x, b, b', k, e1, (hιx x hx).trans e2, (hmo b hb).trans e3, e4,
        (by rw [hsx x hx]; exact e5), fun hl => ?_, e7, e8⟩
      have := e6 hl
      rw [hby b _ hb]
      split at this
      · rename_i hc; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        exact CellRel.mono_ι hle_ι rfl this
      · rename_i hc; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact this
  · by_cases e : x = aid
    · subst e; rw [hιa] at hx; cases hx; rw [hsa] at ho
      exact hfull o ho
    · rw [hιx x e] at hx; rw [hsx x e] at ho
      obtain ⟨k0, hk0⟩ := h2 x b base' hx
      rw [hmo b (hne b k0 hk0)] at hk
      exact h4 x b base' k o hx hk hl ho
  · by_cases hb : b = q.blk
    · subst hb; exact ⟨aid, base, hιa⟩
    · rw [hmo b hb] at hk
      obtain ⟨x, base', hx⟩ := h5 b k hb0 hk hl hsz hcp
      exact ⟨x, base', hle_ι x _ hx⟩
  · refine ⟨[], g, by rw [hst]; rfl, by rw [hfrm, hmf]; exact .nil, fun p hp => ?_⟩
    rcases h6c p hp with ⟨x, a1, hvx⟩ | ⟨x, b, b', a1, a2⟩
    · by_cases hxa' : x = aid
      · subst hxa'; exact .inr ⟨x, q.blk, base, a1, hιa⟩
      · exact .inl ⟨x, a1, hvo' x hvx hxa'⟩
    · exact .inr ⟨x, b, b', a1, hle_ι _ _ a2⟩
  · obtain ⟨t1, t2⟩ := h7
    refine ⟨fun r' ps hr' p hp => ?_, fun b k fam hk hkind' hl hsz => ?_⟩
    · obtain ⟨x, b, k, fam, a1, a2, a3, a4, a5⟩ := t1 r' ps hr' p hp
      exact ⟨x, b, k, fam, a1, hle_ι _ _ a2, (hmo b (hne b k a3)).trans a3, a4, a5⟩
    · by_cases hb : b = q.blk
      · subst hb; rw [hkq'] at hk; cases hk; rw [hkqk] at hkind'
        rcases hkind with h | h | h <;> rw [h] at hkind' <;> cases hkind'
      · rw [hmo b hb] at hk
        obtain ⟨x, r', ps, a1, a2, a3⟩ := t2 b k fam hk hkind' hl hsz
        exact ⟨x, r', ps, hle_ι _ _ a1, a2, a3⟩

/-- **Late pairing keeps `MemInv`** (module docstring): Vellvm's state is unchanged; LLVM2Lean
allocates a fresh frameless block and writes `lbs` at its start (at most the block's size). -/
theorem MemInv.pair_late {μ : MemMap} {s : VState} {m m1 : Mem} (h : MemInv μ s m)
    {g : List VPtr} (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g)
    {aid : N} (hvo : VOnly μ.ι μ.vo aid) (base : Z) (n : Nat)
    (hown : ∀ a mb, read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a =
        some (mb, some aid) → base.toInt ≤ a.toInt ∧ (a.toInt - base.toInt).toNat < n)
    (hfull : ∀ o < n, ∃ mb, read_byte_raw_mem (Memory_stack_memory (state_memory_stack s))
        (Z.ofInt (base.toInt + o)) = some (mb, some aid))
    {size al c : Nat} {kind : Kind} {u l : Bool} {sp r} {q : Ptr}
    (hL : m.alloc size al kind .alive c u l sp r false = .ok (q, m1))
    (hkind : kind = .global ∨ kind = .const ∨ kind = .func)
    (hsize : n ≤ size ∨ kind = .func) (lbs : List Byte) (hlen : lbs.length ≤ size)
    (hrel : ∀ (o : Nat) mb, o < n → o < size →
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) (Z.ofInt (base.toInt + o)) =
        some (mb, some aid) →
      ByteRel (μ.extend aid q.blk base n).ι mb (lbs.getD o Byte.poison)) :
    MemInv (μ.extend aid q.blk base n) s (m1.writeBytes q.blk 0 lbs) := by
  have hw1 := h.wf.alloc hL
  obtain ⟨x, -, hq, hm'⟩ := LLVM2Lean.IR.Mem.alloc_eq_ok hL
  obtain ⟨k1, hk1, hk1s⟩ : ∃ k1 : BlockMeta, m1.meta? q.blk = some k1 ∧ k1.size = size := by
    rw [hm', LLVM2Lean.IR.Mem.meta?_push, ite_eq_left_of_eq_true _ _ (eq_true (by rw [hq]))]
    exact ⟨_, rfl, rfl⟩
  refine ⟨h.rel.pair_late h.wf hst hvo base n hown hfull hL hkind hsize lbs hrel, ⟨fun x e hx => ?_,
    fun x hx => h.prov.2 x hx⟩, h.vframes, h.vheap, hw1.writeBytes hk1 (by rw [hk1s]; simpa using hlen),
    (h.heapNotDead.alloc_notHeap hL ?_).writeBytes _ _ _, h.globs,
    (h.copyStack.alloc hL).writeBytes _ _ _⟩
  · by_cases e' : x = aid
    · subst e'; exact h.prov.2 x hvo.1
    · exact h.prov.1 x e (by simpa [MemMap.extend, e'] using hx)
  · intro fam he; rcases hkind with e | e | e <;> rw [e] at he <;> cases he

/-- **Late pairing with a code block** (`allocFunc`: a `.func` block of size 0, nothing written):
a Vellvm-only pointer-sized slot (a definition's or declaration's address in
`build_global_environment`) is mapped to LLVM2Lean's code block. -/
theorem MemInv.pair_late_func {μ : MemMap} {s : VState} {m m1 : Mem} (h : MemInv μ s m)
    {g : List VPtr} (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g)
    {aid : N} (hvo : VOnly μ.ι μ.vo aid) (base : Z) (n : Nat)
    (hown : ∀ a mb, read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a =
        some (mb, some aid) → base.toInt ≤ a.toInt ∧ (a.toInt - base.toInt).toNat < n)
    (hfull : ∀ o < n, ∃ mb, read_byte_raw_mem (Memory_stack_memory (state_memory_stack s))
        (Z.ofInt (base.toInt + o)) = some (mb, some aid))
    {c : Nat} {u l : Bool} {q : Ptr} (hL : m.allocFunc c u l = .ok (q, m1)) :
    MemInv (μ.extend aid q.blk base n) s m1 := by
  have := h.pair_late hst hvo base n hown hfull hL (Or.inr (Or.inr rfl)) (Or.inr rfl) [] (Nat.zero_le _)
    (fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _))
  exact this

end Equiv.Ops
