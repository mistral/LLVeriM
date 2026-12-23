import LLVM2Lean.IR.Sem.Callback

/-!
# `Mem.Wf` of the memory operations defined above the memory layer

(docs: memory, "The memory invariant and its laws")

`IR/Memory/Wf.lean` proves that the operations of `Memory/Mem.lean` keep `Mem.Wf`. The operations
here are defined in modules that import it, so their lemmas cannot sit beside the others: the
budgeted operations (`Memory/Budget.lean`), escapes and the environment's memory effects
(`Sem/Havoc.lean`), the access policy's writes (`Sem/State.lean`) and the environment's fragment
marks (`Sem/Callback.lean`). They sit in the semantics' sub-layer (11.4 in `scripts/layers.py`)
because their two users are siblings above it, which may not import each other (11.6): Sound
(`IR/Sound/Mem.lean`, which imports this module, so its importers see them as before) and CallKept
(`IR/CallKept/Local.lean`, the `WfK` walk of a call). The state triples over them stay with their
logic: Sound's `ST.envEffects_wf` in `IR/Sound/Mem.lean`, CallKept's `wfK_envEffects` in
`IR/CallKept/WfCall.lean`.

The last section, the frames of functions without `alloca`, sits here for the same reason:
`TopFrameEmpty` (the innermost frame holds no block), `popFrame_of_empty` (its pop keeps the blocks
and contents), `popFrame_ok_of_empty`, `TopFrameEmpty.store`, `TopFrameEmpty.frames_ne` and
`TopFrameEmpty.of_frames`. Their users are the program logic (`IR/Spec/Mem.lean`, which imports
this module, so its importers see them as before) and CallKept (`ltripleL_popFrame`,
`IR/CallKept/Local.lean`), which does not import that logic.
-/

namespace LLVM2Lean.IR.Mem
open FVM

/-! ## The budgeted operations and escapes -/

/-- Charging stack bytes changes counters only. -/
theorem Wf.charge {m m' : Mem} {B : Option Nat} {n : Nat} (hw : m.Wf) (h : m.charge B n = .ok m') : m'.Wf := by
  unfold Mem.charge at h
  split at h
  · cases h
    exact { nonnull := hw.nonnull, contents := hw.contents, owned := hw.owned, unique := hw.unique,
            placed := hw.placed.of_blocks rfl }
  · cases h

theorem Wf.allocaB {m m' : Mem} {cfg : SemCfg} {st : Bool} {size align : Nat} {d : Bool} {c : Nat} {p : Ptr}
    (hw : m.Wf) (h : m.allocaB cfg st size align d c = .ok (p, m')) : m'.Wf := by
  unfold Mem.allocaB at h
  cases h1 : m.charge cfg.budget (cfg.cost.alloca st size) with
  | error e => simp [h1, bind, Except.bind] at h
  | ok m₁ =>
    simp only [h1, bind, Except.bind] at h
    exact (hw.charge h1).alloca h

theorem Wf.pushFrameB {m m' : Mem} {cfg : SemCfg} {f : Nat} (hw : m.Wf) (h : m.pushFrameB cfg f = .ok m') :
    m'.Wf :=
  hw.pushFrame.charge h

theorem Wf.escapeVal {m : Mem} {v : Val} (hw : m.Wf) : (m.escapeVal v).Wf := by
  unfold Mem.escapeVal
  generalize v.ptrBlocks = bs
  induction bs generalizing m with
  | nil => exact hw
  | cons b bs ih => simp only [List.foldl_cons]; exact ih (hw.escape b)

/-! ## The environment's memory effects (`Sem/Havoc.lean`)

The escape step (`envEscape`, `closeFrom`) only sets escape flags; the havoc (`havocBlock`,
`havocAll`) writes inside the candidate blocks, one answer per byte; the frees (`envFrees`) are of
heap blocks, which no frame owns. `ST.envEffects_wf` (`IR/Sound/Mem.lean`) and `wfK_envEffects`
(`IR/CallKept/WfCall.lean`) put them together as `envEffects` runs them. The C++ runtime's effects
(`envExcEffects`) and the `initializes` writes are below and in `IR/CallKept/Local.lean`. -/

theorem Wf.escapeNew {m : Mem} (hw : m.Wf) : ∀ ts, (m.escapeNew ts).1.Wf := by
  intro ts
  induction ts generalizing m with
  | nil => exact hw
  | cons t ts ih =>
    unfold Mem.escapeNew
    split
    · exact ih (hw.escape t)
    · exact ih hw

theorem Wf.closeFrom {live : Nat → Bool} :
    ∀ (fuel : Nat) {m m' : Mem} {lim : Option Nat} {work : List BlockId},
    m.Wf → m.closeFrom live lim fuel work = .ok m' → m'.Wf
  | fuel, m, m', lim, [], hw, h => by
    unfold Mem.closeFrom at h; cases h; exact hw
  | 0, m, m', lim, _ :: _, hw, h => by
    unfold Mem.closeFrom at h; cases h
  | fuel + 1, m, m', lim, c :: work, hw, h => by
    unfold Mem.closeFrom at h
    split at h
    · cases h
    · exact Wf.closeFrom fuel (hw.escapeNew _) h

theorem Wf.envEscape {m m' : Mem} {live : Nat → Bool} {lim : Option Nat} {roots scan : List BlockId}
    (hw : m.Wf)
    (h : m.envEscape live lim roots scan = .ok m') : m'.Wf := by
  unfold Mem.envEscape at h
  refine Wf.closeFrom _ ?_ h
  have key : ∀ (bs : List BlockId) (m : Mem), m.Wf → (bs.foldl Mem.escape m).Wf := by
    intro bs
    induction bs with
    | nil => exact fun _ hw => hw
    | cons b bs ih => exact fun m hw => ih _ (hw.escape b)
  exact key _ _ hw

theorem havocBlock_frames (esc : BlockId → Bool) (b : BlockId) :
    ∀ (m : Mem) (o : Nat) (cs : List Nat), (havocBlock esc b m o cs).frames = m.frames
  | m, _, [] => rfl
  | m, o, c :: cs => by
    unfold Mem.havocBlock
    rw [havocBlock_frames esc b _ (o + 1) cs]
    split <;> rfl

/-- Havoc inside a block: one answer per byte, at most the block's size from `o`. -/
theorem Wf.havocBlock {esc : BlockId → Bool} {b : BlockId} {k : BlockMeta} :
    ∀ {m : Mem} {o : Nat} {cs : List Nat}, m.Wf → m.meta? b = some k → o + cs.length ≤ k.size →
      (Mem.havocBlock esc b m o cs).Wf
  | m, _, [], hw, _, _ => hw
  | m, o, c :: cs, hw, hk, hl => by
    unfold Mem.havocBlock
    simp only [List.length_cons] at hl
    have hw' : (if c = 0 then m else m.writeBytes b o [Byte.ofEnv esc (c - 1)]).Wf := by
      split
      · exact hw
      · exact hw.writeBytes hk (by simp; omega)
    have hk' : (if c = 0 then m else m.writeBytes b o [Byte.ofEnv esc (c - 1)]).meta? b = some k := by
      split <;> exact hk
    exact Wf.havocBlock hw' hk' (by omega)

theorem havocAll_frames (esc : BlockId → Bool) :
    ∀ (m : Mem) (l : List (BlockId × List Nat)), (havocAll esc m l).frames = m.frames
  | m, [] => rfl
  | m, (b, cs) :: rest => by
    unfold Mem.havocAll; rw [havocAll_frames esc _ rest, havocBlock_frames]

/-- Havoc of listed blocks, each answer list within its block. -/
theorem Wf.havocAll {esc : BlockId → Bool} :
    ∀ {m : Mem} {l : List (BlockId × List Nat)}, m.Wf →
      (∀ x ∈ l, ∃ k, m.meta? x.1 = some k ∧ x.2.length ≤ k.size) → (Mem.havocAll esc m l).Wf
  | m, [], hw, _ => hw
  | m, (b, cs) :: rest, hw, hl => by
    unfold Mem.havocAll
    obtain ⟨k, hk, hs⟩ := hl (b, cs) (List.mem_cons_self ..)
    refine Wf.havocAll (Wf.havocBlock hw hk (by simpa using hs)) fun x hx => ?_
    obtain ⟨k', hk', hs'⟩ := hl x (List.mem_cons_of_mem _ hx)
    exact ⟨k', by simpa [Mem.meta?, havocBlock_blocks] using hk', hs'⟩

/-- Frees of blocks no frame owns. -/
theorem Wf.envFrees {nofree : Bool} :
    ∀ {m : Mem} {l : List (BlockId × Nat)}, m.Wf → (∀ x ∈ l, x.1 ∉ m.owned) →
      (Mem.envFrees nofree m l).Wf
  | m, [], hw, _ => hw
  | m, (b, c) :: rest, hw, hl => by
    unfold Mem.envFrees
    have hw' : (if nofree || c = 0 then m else m.setLive b .freed).Wf := by
      split
      · exact hw
      · exact hw.setLive_freed (hl (b, c) (List.mem_cons_self ..))
    refine Wf.envFrees hw' fun x hx => ?_
    have := hl x (List.mem_cons_of_mem _ hx)
    -- `setLive` keeps the frames, so the owned blocks, by definition
    split <;> exact this

theorem havocPlan_mem {cands : List BlockId} {m : Mem} {x : BlockId × Nat}
    (hx : x ∈ m.havocPlan cands) : ∃ k, m.meta? x.1 = some k ∧ x.2 = k.size := by
  simp only [Mem.havocPlan, List.mem_filterMap, List.mem_range] at hx
  obtain ⟨b, -, hb⟩ := hx
  split at hb
  · rename_i hc
    cases hb
    unfold Mem.envCandidate at hc
    split at hc
    · rename_i k hk; exact ⟨k, hk, by simp [Mem.sizeOf, hk]⟩
    · cases hc
  · cases hb

theorem heapBlocks_not_owned {m : Mem} (hw : m.Wf) {plan : List (BlockId × Nat)} {b : BlockId}
    (hb : b ∈ m.heapBlocks plan) : b ∉ m.owned := fun ho => by
  obtain ⟨fr, hfr, hb'⟩ := mem_owned.mp ho
  obtain ⟨k, hk, hkind, -⟩ := hw.owned fr hfr b hb'
  simp only [Mem.heapBlocks, List.mem_filter] at hb
  rw [hk] at hb
  simp [hkind] at hb

/-- **The environment's havoc and frees** (`envApply`), when each answer list is no longer than
its candidate block (as `envEffects` draws them, one answer per byte). -/
theorem Wf.envApply {a : FnAttrs} {args held frags cands : List BlockId} {m : Mem}
    {ans : List (List Nat)} {fs : List Nat} (hw : m.Wf)
    (hans : ∀ x ∈ (m.havocPlan cands).zip ans, x.2.length ≤ x.1.2) :
    (m.envApply a args held frags cands ans fs).Wf := by
  unfold Mem.envApply
  dsimp only
  refine Wf.envFrees (Wf.havocAll hw fun x hx => ?_) fun x hx => ?_
  · obtain ⟨hx, -⟩ := List.mem_filter.mp hx
    rw [List.zip_map_left] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, hk, hs⟩ := havocPlan_mem (List.of_mem_zip hy).1
    exact ⟨k, hk, hs ▸ hans y hy⟩
  · obtain ⟨hx, -⟩ := List.mem_filter.mp hx
    have := heapBlocks_not_owned hw (List.of_mem_zip hx).1
    simpa [Mem.owned, havocAll_frames] using this

/-- **The environment's memory effect** (`envCall`): escape, then havoc and frees, under the
condition of `Wf.envApply` on the escaped memory. -/
theorem Wf.envCall {a : FnAttrs} {args held frags roots scan : List BlockId} {live : Nat → Bool}
    {lim : Option Nat}
    {m m' : Mem} {ans : List (List Nat)} {fs : List Nat} (hw : m.Wf)
    (hans : ∀ m₁, m.envEscape live lim roots scan = .ok m₁ →
      ∀ x ∈ (m₁.havocPlan scan).zip ans, x.2.length ≤ x.1.2)
    (h : m.envCall a args held frags roots scan live lim ans fs = .ok m') : m'.Wf := by
  unfold Mem.envCall at h
  cases he : m.envEscape live lim roots scan with
  | error e => simp [he, Except.map] at h
  | ok m₁ =>
    simp only [he, Except.map, Except.ok.injEq] at h
    subst h
    exact (hw.envEscape he).envApply (hans m₁ he)

/-! ## The access policy's writes and the environment's marks

The `initializes` writes (`ParamShadow.finalize`, `CReq.poisonRun`, `CReq.poisonAt`), the dead
arguments' poison (`ParamAttrs.poisonMem`), the `writable` store-back and the copies' masks
(`Mem.maskUnread`, `Mem.maskCopied`), the environment's fragment marks (`Mem.markEnvFrags`) and the
C++ runtime's havoc of thrown values (`envExcEffects`): each writes bytes with `writeBytes`, which
checks nothing, so each keeps `Mem.Wf` when its bytes lie inside their block. `finalize`,
`poisonMem` and `markEnvFrags` compute their offsets from the block's own size or from bytes the
memory holds, so they keep it with no hypothesis; the masks take the bound as a hypothesis, which
`IR/CallKept/Local.lean` carries into the preconditions of `kt_storeBack_wf`, `kt_maskCopied_wf`
and `kt_poisonInits_wf` (with `InitPz.InBlock`), and the walks discharge from the check that
computed each mask: `abiCheck`'s `checkR` and `storeBackRead`'s range (`kt_abiStoreBack`,
`IR/CallKept/WfStep.lean`), the copy's check of its destination (`kt_copyWrite`,
`IR/CallKept/WfIntrinsic.lean`; `realloc_dst`, `IR/CallKept/WfCall.lean`), `StG.unmarkedInits`'s
block size (`inBlock_unmarkedInits`, `IR/CallKept/WfInst.lean`). -/

/-- A `foldl` keeps an invariant that each step keeps, for the elements of the list. -/
theorem Wf.foldl_inv {α β : Type} (P : β → Prop) {f : β → α → β} :
    ∀ (l : List α) {b : β}, P b → (∀ b, ∀ a ∈ l, P b → P (f b a)) → P (l.foldl f b)
  | [], _, h, _ => h
  | a :: l, _, h, hf =>
    Wf.foldl_inv P l (hf _ a (List.mem_cons_self ..) h) fun b x hx => hf b x (List.mem_cons_of_mem _ hx)

/-- `Wf.foldl_inv` for a fold named by its value. -/
theorem Wf.foldl_inv_eq {α β : Type} (P : β → Prop) {f : β → α → β} {l : List α} {b r : β}
    (h : l.foldl f b = r) (hb : P b) (hf : ∀ b, ∀ a ∈ l, P b → P (f b a)) : P r :=
  h ▸ Wf.foldl_inv P l hb hf

/-- **The gaps of a run lie inside it** (`ivGaps`): each gap `(g, c)` of `[o, o + n)` ends at or
below `o + n`. -/
theorem _root_.LLVM2Lean.IR.ivGaps_le {o n : Nat} {l : List (Nat × Nat)} {r : Nat × Nat}
    (h : r ∈ ivGaps o n l) : r.1 + r.2 ≤ o + n := by
  unfold ivGaps at h
  split at h
  rename_i cur acc heq
  have hacc := Wf.foldl_inv_eq (fun p : Nat × List (Nat × Nat) => ∀ x ∈ p.2, x.1 + x.2 ≤ o + n)
    heq (by simp) (by
      rintro ⟨c, ac⟩ ⟨a, b⟩ - hp
      dsimp only at hp ⊢
      split
      · exact hp
      · rename_i hc
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hc
        split
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · dsimp only; omega
          · exact hp x hx
        · exact hp)
  dsimp only at hacc
  rw [List.mem_reverse] at h
  split at h
  · simp only [List.mem_cons] at h
    rcases h with rfl | h
    · dsimp only; omega
    · exact hacc r h
  · exact hacc r h

/-- **`initializes` at a normal return** (`ParamShadow.finalize`): its writes are the gaps of the
`initializes` runs of the block's own size (`initializesRuns_le`, `ivGaps_le`). -/
theorem Wf.finalize {m : Mem} (hw : m.Wf) (pr : ParamShadow) : (pr.finalize m).Wf := by
  unfold ParamShadow.finalize
  split
  · rename_i k hk
    split
    · exact hw
    · refine (Wf.foldl_inv (fun mm : Mem => mm.Wf ∧ mm.meta? pr.blk = some k) _ ⟨hw, hk⟩
        fun mm sl _ hmm => ?_).1
      obtain ⟨st, len⟩ := sl
      dsimp only
      refine Wf.foldl_inv (fun mm : Mem => mm.Wf ∧ mm.meta? pr.blk = some k) _ hmm
        fun mm on hon hmm => ?_
      obtain ⟨o, n⟩ := on
      have hrun := initializesRuns_le hon
      dsimp only
      refine Wf.foldl_inv (fun mm : Mem => mm.Wf ∧ mm.meta? pr.blk = some k) _ hmm
        fun mm gc hgc hmm => ?_
      obtain ⟨g, c⟩ := gc
      have hgap := ivGaps_le hgc
      dsimp only at hrun hgap ⊢
      refine ⟨hmm.1.writeBytes hmm.2 (by simp; omega), ?_⟩
      rw [meta?_writeBytes]; exact hmm.2
  · exact hw

/-- **The memory a parameter leaves dead** (`ParamAttrs.poisonMem`, `poisonParam`). -/
theorem Wf.poisonMem {m : Mem} (hw : m.Wf) (a : ParamAttrs) (unwind : Bool) (x : Option Val) :
    (a.poisonMem unwind x m).Wf := by
  unfold ParamAttrs.poisonMem
  split
  · exact hw.poisonArg
  · exact hw

/-- **Poison bytes at offsets of a pointer's block, each inside it** (`Mem.maskUnread`: the
`writable` store-back's write, `CReq.storeBack`). -/
theorem Wf.maskUnread {m : Mem} (hw : m.Wf) {p : PPtr} {ur : List Nat}
    (h : ∀ q : Ptr, p = .val q → ∀ y ∈ ur, ∃ k, m.meta? q.blk = some k ∧ y < k.size) :
    (m.maskUnread p ur).Wf := by
  unfold Mem.maskUnread
  split
  · exact hw
  · split
    · rename_i q
      refine (Wf.foldl_inv (fun mm : Mem => mm.Wf ∧ mm.blocks = m.blocks) _ ⟨hw, rfl⟩
        fun mm y hy hmm => ?_).1
      obtain ⟨k, hk, hyk⟩ := h q rfl y hy
      have hk' : mm.meta? q.blk = some k := by simpa [meta?, hmm.2] using hk
      exact ⟨hmm.1.writeBytes hk' (by simp only [List.length_singleton]; exact hyk), hmm.2⟩
    · exact hw

/-- **A copy's mask on its destination** (`Mem.maskCopied`, after `memcpy`/`memmove`): each masked
source offset lands inside the destination's block. -/
theorem Wf.maskCopied {m : Mem} (hw : m.Wf) {d s : PPtr} {ur : List Nat}
    (h : ∀ d' s' : Ptr, d = .val d' → s = .val s' → ∀ y ∈ ur,
      ∃ k, m.meta? d'.blk = some k ∧ d'.off.toNat + (y - s'.off.toNat) < k.size) :
    (m.maskCopied d s ur).Wf := by
  unfold Mem.maskCopied
  split
  · rename_i d' s'
    refine hw.maskUnread fun q hq y hy => ?_
    cases hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact h d' s' rfl rfl x hx
  · exact hw

/-- A fragment byte is a byte the memory holds (`byteAt` reads a missing byte as poison). -/
theorem mem_contents_of_byteAt_frag {m : Mem} {b : BlockId} {o : Nat} {p : Ptr} {j : Fin 8}
    {as : AddrSpace} (h : m.byteAt b o = .frag p j as) : (b, o) ∈ m.contents := by
  refine Classical.byContradiction fun hn => ?_
  simp [byteAt, Std.ExtTreeMap.getD_eq_fallback hn, Byte.poison] at h

/-- **The environment's fragment marks** (`Mem.markEnvFrags`): each rewrites a fragment byte the
memory holds, so it stays inside its block. -/
theorem Wf.markEnvFrags {before after : Mem} (hw : after.Wf) (tagsOf : BlockId → List Root) :
    (Mem.markEnvFrags before after tagsOf).Wf := by
  unfold Mem.markEnvFrags
  refine (Wf.foldl_inv (fun mm : Mem => mm.Wf ∧ mm.blocks = after.blocks) _ ⟨hw, rfl⟩
    fun mm b _ hmm => ?_).1
  dsimp only
  split
  · split
    · exact hmm
    · refine Wf.foldl_inv (fun mm : Mem => mm.Wf ∧ mm.blocks = after.blocks) _ hmm
        fun mm on _ hmm => ?_
      obtain ⟨o, n⟩ := on
      refine Wf.foldl_inv (fun mm : Mem => mm.Wf ∧ mm.blocks = after.blocks) _ hmm
        fun mm i _ hmm => ?_
      dsimp only
      split
      · rename_i p j as hbyte
        split
        · obtain ⟨k, hk, hko⟩ := hw.contents b (o + i) (mem_contents_of_byteAt_frag hbyte)
          have hk' : mm.meta? b = some k := by simpa [meta?, hmm.2] using hk
          exact ⟨hmm.1.writeBytes hk' (by simp only [List.length_singleton]; exact hko), hmm.2⟩
        · exact hmm
      · exact hmm
      · exact hmm
  · exact hmm

end LLVM2Lean.IR.Mem

/-! ## Frames of functions without `alloca` -/

namespace LLVM2Lean.IR
open FVM

section
variable [Who]

/-- The innermost frame holds no block: in a function without `alloca`, from entry to exit. -/
def TopFrameEmpty (m : Mem) : Prop := ∃ fr frs, m.frames = fr :: frs ∧ fr.blks = []

end

section
variable {w : Who}

/-- The frame pop of a frame that holds no block changes neither the blocks nor the contents:
every points-to of the caller (`IntArr.congr`) survives the callee's `ret`. -/
theorem popFrame_of_empty {m m' : Mem} (h : TopFrameEmpty m) (hp : m.popFrame = .ok m') :
    m'.blocks = m.blocks ∧ m'.contents = m.contents := by
  obtain ⟨fr, frs, hf, hb⟩ := h
  unfold Mem.popFrame at hp
  rw [hf] at hp
  cases hp
  simp [hb, Mem.endAll]

/-- The frame pop of a non-empty frame stack succeeds. -/
theorem popFrame_ok_of_empty {m : Mem} (h : TopFrameEmpty m) : ∃ m', m.popFrame = .ok m' := by
  obtain ⟨fr, frs, hf, -⟩ := h
  unfold Mem.popFrame; rw [hf]; exact ⟨_, rfl⟩

theorem TopFrameEmpty.store {m m' : Mem} {t : Ty} {p : PPtr} {v : Val} {a : Nat}
    (h : TopFrameEmpty m) (hs : m.store t p v a = .ok m') : TopFrameEmpty m' := by
  rw [TopFrameEmpty, (Mem.store_meta hs).2]; exact h

theorem TopFrameEmpty.frames_ne {m : Mem} (h : TopFrameEmpty m) : m.frames ≠ [] := by
  obtain ⟨fr, frs, hf, -⟩ := h; simp [hf]

/-- `TopFrameEmpty` reads only the frames: a callee that gives its caller the frames back keeps
it. -/
theorem TopFrameEmpty.of_frames {m m' : Mem} (h : TopFrameEmpty m) (hf : m'.frames = m.frames) :
    TopFrameEmpty m' :=
  have ⟨fr, frs, he, hb⟩ := h
  ⟨fr, frs, hf.trans he, hb⟩

end

end LLVM2Lean.IR
