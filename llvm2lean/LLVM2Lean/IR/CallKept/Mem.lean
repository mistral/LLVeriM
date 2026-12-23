import LLVM2Lean.IR.CallKept.Defs

/-!
# Memory functions that keep `CallKept`

The `Mem` functions the semantics' steps call (`IR/Memory/Mem.lean`, `IR/Sem/Havoc.lean`), as facts
on the global part (`globOf`): from the memory before to the memory after, `CallKept`, or, for the
steps that move the innermost frame, a running frame's assertion (`FnKept`). The `Keeps` proofs of
the monadic steps (`IR/CallKept/Keeps.lean` and the modules after it) close their memory updates
with them. No `Mem.Wf` is assumed: each fact is about which field the function writes.

* **Bytes** (`writeBytes`: stores, the bulk operations, poison, the environment's havoc, `Root.env`
  marks, a global's initialiser) leave the global part as it is.
* **Metadata** (`modifyMeta`: `setLive`, hence `free`, `freeAll`, `endAll`, `freeCopy`, `lifetime` and the
  environment's frees; `escape`, hence the environment's escape step) keeps the static fields and
  `hidden`, and sets `escaped` only to `true`; `GRel` lets the alive set move.
* **A fresh block** (`alloc`: `malloc`, `calloc`, `realloc`, `allocCopy`) is pushed after the old
  ones, owned by no frame.
* **The frame-moving steps** (`pushFrameB`, `popFrame`, `alloca` and its `charge`, `stacksave`,
  `stackrestore`, docs: memory, "Lifetime") are the only ones that change the frames or `used`: each
  is a lemma on `FnKept`.
* **`OwnedLt`**: every frame-owned block exists, the clause of `Mem.Wf` that `freeCopy`'s guard
  needs (`ownedLt_of_wf`); a step that keeps `CallKept` keeps it (`OwnedLt.callKept`).

A `tail` call's `hidden` flags are `IR/CallKept/Tail.lean`'s.
-/

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst

/-! ## The global part read on the memory -/

/-- The visible blocks of a memory's global part, read on the memory. -/
theorem visible_globOf {mm : Mem} {b : BlockId} :
    (globOf mm).Visible b ↔ ∃ k, mm.blocks[b]? = some k ∧ k.hidden = false := by
  simp only [Glob.Visible, globOf, Array.getElem?_map]
  constructor
  · rintro ⟨k, hk, hh⟩
    obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.mp hk
    exact ⟨k₀, hk₀, hh⟩
  · rintro ⟨k, hk, hh⟩
    exact ⟨normLive k, by rw [hk]; rfl, hh⟩

/-- The global part is unchanged (a write of bytes). -/
theorem callKept_of_globOf_eq {mm mm' : Mem} (h : globOf mm' = globOf mm) :
    CallKept (globOf mm) (globOf mm') :=
  h ▸ CallKept.refl _

theorem callKept_foldl {γ : Type} (step : Mem → γ → Mem)
    (h : ∀ mm x, CallKept (globOf mm) (globOf (step mm x))) :
    ∀ (xs : List γ) (mm : Mem), CallKept (globOf mm) (globOf (xs.foldl step mm))
  | [], _ => CallKept.refl _
  | x :: xs, mm => (h mm x).trans (callKept_foldl step h xs (step mm x))

/-- A fold of steps that leave the global part as it is (writes of bytes) leaves it as it is. -/
theorem globOf_foldl {γ : Type} (step : Mem → γ → Mem) (h : ∀ mm x, globOf (step mm x) = globOf mm) :
    ∀ (xs : List γ) (mm : Mem), globOf (xs.foldl step mm) = globOf mm
  | [], _ => rfl
  | x :: xs, mm => (globOf_foldl step h xs (step mm x)).trans (h mm x)

/-! ## Metadata: liveness and escape -/

/-- **A record update** that keeps the static fields and `hidden`, and never clears `escaped`:
`setLive` (so `freeAll`, `endAll`, `freeCopy`), `escape`. -/
theorem callKept_modifyMeta (mm : Mem) (b : BlockId) {f : BlockMeta → BlockMeta}
    (hs : ∀ k, stat (f k) = stat k) (he : ∀ k, k.escaped = true → (f k).escaped = true)
    (hh : ∀ k, (f k).hidden = k.hidden) : CallKept (globOf mm) (globOf (mm.modifyMeta b f)) where
  grel := grel_modifyMeta mm b hs he
  frames := rfl
  used := rfl
  visible b' h := by
    obtain ⟨k, hk, hk'⟩ := visible_globOf.mp h
    refine visible_globOf.mpr ?_
    simp only [Mem.modifyMeta, Array.getElem?_modify, hk]
    split
    · exact ⟨f k, rfl, (hh k).trans hk'⟩
    · exact ⟨k, rfl, hk'⟩

theorem callKept_setLive (mm : Mem) (b : BlockId) (l : Live) :
    CallKept (globOf mm) (globOf (mm.setLive b l)) :=
  callKept_modifyMeta mm b (fun _ => rfl) (fun _ h => h) (fun _ => rfl)

theorem callKept_escape (mm : Mem) (b : BlockId) : CallKept (globOf mm) (globOf (mm.escape b)) :=
  callKept_modifyMeta mm b (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

theorem callKept_freeAll (mm : Mem) (bs : List BlockId) :
    CallKept (globOf mm) (globOf (mm.freeAll bs)) :=
  callKept_foldl _ (fun mm b => callKept_setLive mm b .freed) bs mm

/-- **The mark of the hide LLVM exploits** (`Mem.setNoModRef`): a flag, not `hidden`. -/
theorem callKept_setNoModRef (mm : Mem) (bs : List BlockId) (v : Bool) :
    CallKept (globOf mm) (globOf (mm.setNoModRef bs v)) :=
  callKept_foldl (fun mm b => mm.modifyMeta b fun k => { k with noModRef := v })
    (fun mm b => callKept_modifyMeta mm b (fun _ => rfl) (fun _ h => h) (fun _ => rfl)) bs mm

theorem callKept_endAll (mm : Mem) (bs : List BlockId) :
    CallKept (globOf mm) (globOf (mm.endAll bs)) :=
  callKept_foldl _ (fun mm b => callKept_setLive mm b .dead) bs mm

theorem callKept_escapeVal (mm : Mem) (v : Val) :
    CallKept (globOf mm) (globOf (mm.escapeVal v)) :=
  callKept_foldl _ callKept_escape _ mm

/-- **A write of the stack's list of `byval` copies** (`Stack.noteCopy`, `Stack.dropCopy`) keeps
everything else of the global part. -/
theorem callKept_setCopies (mm : Mem) (c : List (Nat × BlockId)) :
    CallKept (globOf mm) (globOf { mm with copies := c }) :=
  ⟨⟨Nat.le_refl _, fun _ k h => ⟨k, h, rfl, id⟩, Nat.le_refl _, fun _ _ h => h⟩, rfl, rfl,
    fun _ h => h⟩

theorem callKept_freeCopy (mm : Mem) (v : Val) : CallKept (globOf mm) (globOf (mm.freeCopy v)) := by
  unfold Mem.freeCopy
  split
  · exact callKept_endAll mm _
  · exact CallKept.refl _

/-- `lifetime.start`/`lifetime.end` (docs: memory, "llvm.lifetime.start and llvm.lifetime.end"): a
`setLive` of the block, and its bytes erased on `start`, which the global part does not see
(`globOf_lifeStep`). -/
theorem callKept_lifetime {mm mm' : Mem} {start : Bool} {p : PPtr}
    (h : mm.lifetime start p = .ok mm') : CallKept (globOf mm) (globOf mm') := by
  rcases lifetime_ok h with rfl | ⟨q, k, -, -, rfl⟩
  · exact CallKept.refl _
  · rw [globOf_lifeStep]; exact callKept_setLive _ _ _

/-- **`free`** sets the liveness of a heap block (`Mem.free`); a non-heap block is UB. -/
theorem callKept_free {mm mm' : Mem} {fam : Fam} {p : PPtr} (h : mm.free fam p = .ok mm') :
    CallKept (globOf mm) (globOf mm') := by
  rcases free_ok h with rfl | ⟨q, k, -, -, -, rfl⟩
  · exact CallKept.refl _
  · exact callKept_setLive _ _ _

/-! ## Bytes -/

theorem callKept_writeBytes (mm : Mem) (b : BlockId) (o : Nat) (bs : List Byte) :
    CallKept (globOf mm) (globOf (mm.writeBytes b o bs)) :=
  callKept_of_globOf_eq rfl

theorem callKept_poisonArg (mm : Mem) (n : Option Nat) (v : Val) :
    CallKept (globOf mm) (globOf (mm.poisonArg n v)) := by
  unfold Mem.poisonArg
  split
  · split
    · split
      · exact CallKept.refl _
      · split
        · unfold Mem.poisonFrom
          split <;> exact callKept_of_globOf_eq rfl
        · refine callKept_foldl _ ?_ _ mm
          intro mm x
          obtain ⟨o, c⟩ := x
          exact callKept_of_globOf_eq rfl
    · exact CallKept.refl _
  · exact CallKept.refl _

theorem callKept_maskUnread (mm : Mem) (p : PPtr) (ur : List Nat) :
    CallKept (globOf mm) (globOf (mm.maskUnread p ur)) := by
  unfold Mem.maskUnread
  split
  · exact CallKept.refl _
  · split
    · exact callKept_foldl _ (fun _ _ => callKept_writeBytes _ _ _ _) _ mm
    · exact CallKept.refl _

theorem callKept_maskCopied (mm : Mem) (d s : PPtr) (ur : List Nat) :
    CallKept (globOf mm) (globOf (mm.maskCopied d s ur)) := by
  unfold Mem.maskCopied
  split
  · exact callKept_maskUnread _ _ _
  · exact CallKept.refl _

theorem callKept_store {mm mm' : Mem} {t : Ty} {p : PPtr} {v : Val} {a : Nat}
    (h : mm.store t p v a = .ok mm') : CallKept (globOf mm) (globOf mm') := by
  obtain ⟨q, k, rfl, -, -, -, rfl⟩ := Mem.store_eq_ok h
  exact callKept_writeBytes _ _ _ _

theorem callKept_storeVia {mm mm' : Mem} {sp : AccSpace} {t : Ty} {p : PPtr} {v : Val} {a : Nat}
    (h : mm.storeVia sp t p v a = .ok mm') : CallKept (globOf mm) (globOf mm') :=
  callKept_store (Mem.storeVia_ok h)

theorem callKept_poisonBytes (b : BlockId) (size : Nat) (pz : List Nat) (mm : Mem) :
    CallKept (globOf mm) (globOf (pz.foldl (fun mm y =>
      if y < size then mm.writeBytes b y [Byte.poison] else mm) mm)) :=
  callKept_foldl _ (fun _ _ => by
    split
    · exact callKept_writeBytes _ _ _ _
    · exact CallKept.refl _) _ mm

theorem callKept_finalize (pr : ParamShadow) (mm : Mem) :
    CallKept (globOf mm) (globOf (pr.finalize mm)) := by
  unfold ParamShadow.finalize
  split
  · split
    · exact CallKept.refl _
    · refine callKept_foldl _ (fun mm _ => ?_) _ mm
      refine callKept_foldl _ (fun mm _ => ?_) _ mm
      exact callKept_foldl _ (fun _ _ => callKept_writeBytes _ _ _ _) _ mm
  · exact CallKept.refl _

theorem callKept_memcpy {mm mm' : Mem} {d s : PPtr} {n : Nat} (h : mm.memcpy d s n = .ok mm') :
    CallKept (globOf mm) (globOf mm') := by
  rcases memcpy_ok h with rfl | ⟨_, _, _, _, -, -, -, -, -, rfl⟩
  · exact CallKept.refl _
  · exact callKept_writeBytes _ _ _ _

theorem callKept_memmove {mm mm' : Mem} {d s : PPtr} {n : Nat} (h : mm.memmove d s n = .ok mm') :
    CallKept (globOf mm) (globOf mm') := by
  rcases memmove_ok h with rfl | ⟨_, _, _, _, -, -, -, -, -, rfl⟩
  · exact CallKept.refl _
  · exact callKept_writeBytes _ _ _ _

theorem callKept_memset {mm mm' : Mem} {d : PPtr} {v : PVal 8} {n : Nat}
    (h : mm.memset d v n = .ok mm') : CallKept (globOf mm) (globOf mm') := by
  rcases memset_ok h with rfl | ⟨_, _, -, -, -, rfl⟩
  · exact CallKept.refl _
  · exact callKept_writeBytes _ _ _ _

/-- `initGlobal` writes bytes only. -/
theorem callKept_initGlobal {mm mm' : Mem} {b : BlockId} {t : Ty} {v : Val}
    (h : mm.initGlobal b t v = .ok mm') : CallKept (globOf mm) (globOf mm') := by
  unfold Mem.initGlobal at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h; exact callKept_writeBytes _ _ _ _
    · cases h
  · cases h

/-! ## Fresh blocks: the heap and `byval` copies -/

/-- A block pushed after the old ones leaves them as they are: a visible block stays visible
(`alloc`, `alloca`, `stacksave`). -/
theorem visible_push {mm mm' : Mem} {K : BlockMeta} (h : mm'.blocks = mm.blocks.push K)
    {b : BlockId} (hb : (globOf mm).Visible b) : (globOf mm').Visible b := by
  obtain ⟨k, hk, hh⟩ := visible_globOf.mp hb
  have hlt : b < mm.blocks.size := (Array.getElem?_eq_some_iff.mp hk).1
  refine visible_globOf.mpr ⟨k, ?_, hh⟩
  rw [h, Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]; exact hk

/-- Appending a block (`Mem.alloc`'s update): the old blocks, the frames and `used` are untouched. -/
theorem callKept_push (mm : Mem) (K : BlockMeta) {mk : Nat} :
    CallKept (globOf mm) (globOf ({ mm with blocks := mm.blocks.push K, mark := mk } : Mem)) :=
  ⟨grel_push rfl rfl fun _ _ h => h, rfl, rfl, fun _ hb => visible_push rfl hb⟩

/-- **A fresh block** (`Mem.alloc`, hence `malloc`, `allocCopy`, `allocGlobal`): the old blocks,
the frames and `used` are untouched. -/
theorem callKept_alloc {mm mm' : Mem} {size align : Nat} {kind : Kind} {live : Live} {c : Nat}
    {u l : Bool} {sp : AddrSpace} {p : Ptr} (h : mm.alloc size align kind live c u l sp = .ok (p, mm')) :
    CallKept (globOf mm) (globOf mm') := by
  unfold Mem.alloc at h
  split at h
  · cases h; exact callKept_push _ _
  · cases h

theorem callKept_allocCopy {mm mm' : Mem} {size align c : Nat} {bs : List Byte} {p : Ptr}
    (h : mm.allocCopy size align bs c = .ok (p, mm')) : CallKept (globOf mm) (globOf mm') := by
  obtain ⟨x, -, rfl, rfl⟩ := Mem.allocCopy_eq_ok h
  exact (callKept_push _ _).trans (callKept_writeBytes _ _ _ _)

theorem callKept_malloc {mm mm' : Mem} {fam : Fam} {size align : Nat} {ok : Bool} {c : Nat}
    {p : Ptr} (h : mm.malloc fam size align ok c = .ok (p, mm')) :
    CallKept (globOf mm) (globOf mm') := by
  unfold Mem.malloc at h
  split at h
  · cases h; exact CallKept.refl _
  · exact callKept_alloc h

theorem callKept_calloc {mm mm' : Mem} {k n c : Nat} {ok : Bool} {p : Ptr}
    (h : mm.calloc k n ok c = .ok (p, mm')) : CallKept (globOf mm) (globOf mm') := by
  rw [calloc_eq] at h
  split at h
  · cases h; exact CallKept.refl _
  · split at h
    · rename_i hm
      split at h
      · cases h; exact callKept_malloc hm
      · cases h; exact (callKept_malloc hm).trans (callKept_writeBytes _ _ _ _)
    · cases h

/-- **`realloc`** frees the old block, then allocates and fills a fresh one (`Mem.realloc`). -/
theorem callKept_realloc {mm mm' : Mem} {p : PPtr} {n c : Nat} {ok : Bool} {r : Ptr}
    (h : mm.realloc p n ok c = .ok (r, mm')) : CallKept (globOf mm) (globOf mm') := by
  rcases realloc_ok h with ⟨-, hm⟩ | ⟨q, k, -, -, -, -, rfl | ⟨x, rfl⟩⟩
  · exact callKept_malloc hm
  · exact CallKept.refl _
  · exact ((callKept_setLive _ _ _).trans (callKept_push _ _)).trans (callKept_writeBytes _ _ _ _)

/-! ## The environment's escape and havoc

The memory effect of an environment step (`Mem.envCall`, `IR/Sem/Havoc.lean`): the escape step
marks blocks escaped; the havoc writes bytes of writable blocks (`Mem.envWritable` reads `hidden`,
never writes it) and frees heap blocks. -/

theorem callKept_escapeNew : ∀ (mm : Mem) (ts : List BlockId),
    CallKept (globOf mm) (globOf (mm.escapeNew ts).1)
  | _, [] => CallKept.refl _
  | mm, c :: cs => by
    simp only [Mem.escapeNew]
    split
    · exact (callKept_escape mm c).trans (callKept_escapeNew _ cs)
    · exact callKept_escapeNew mm cs

theorem callKept_closeFrom {live : Nat → Bool} :
    ∀ (fuel : Nat) {lim : Option Nat} {mm mm' : Mem} {work : List BlockId},
    mm.closeFrom live lim fuel work = .ok mm' → CallKept (globOf mm) (globOf mm')
  | _, _, mm, mm', [], h => by simp only [Mem.closeFrom] at h; cases h; exact CallKept.refl _
  | 0, _, _, _, _ :: _, h => by cases h
  | fuel + 1, _, mm, mm', c :: work, h => by
    simp only [Mem.closeFrom] at h
    split at h
    · cases h
    · exact (callKept_escapeNew mm _).trans (callKept_closeFrom fuel h)

/-- **The escape step** (`Mem.envEscape`) marks blocks escaped: `escaped` only grows; the frames,
`used`, `peak`, the static fields and `hidden` are untouched (the `used`/`peak` half of what
`Mem.EscExt` leaves out). -/
theorem callKept_envEscape {mm mm' : Mem} {live : Nat → Bool} {lim : Option Nat}
    {roots scan : List BlockId}
    (h : mm.envEscape live lim roots scan = .ok mm') : CallKept (globOf mm) (globOf mm') :=
  (callKept_foldl _ callKept_escape _ mm).trans (callKept_closeFrom _ h)

theorem globOf_havocBlock (esc : BlockId → Bool) (b : BlockId) :
    ∀ (mm : Mem) (o : Nat) (cs : List Nat), globOf (Mem.havocBlock esc b mm o cs) = globOf mm
  | _, _, [] => rfl
  | mm, o, c :: cs => by
    simp only [Mem.havocBlock]
    rw [globOf_havocBlock]
    split <;> rfl

theorem globOf_havocAll (esc : BlockId → Bool) :
    ∀ (mm : Mem) (l : List (BlockId × List Nat)), globOf (Mem.havocAll esc mm l) = globOf mm
  | _, [] => rfl
  | mm, (b, cs) :: rest => by
    simp only [Mem.havocAll]
    rw [globOf_havocAll, globOf_havocBlock]

theorem callKept_envFrees (nofree : Bool) :
    ∀ (mm : Mem) (l : List (BlockId × Nat)), CallKept (globOf mm) (globOf (Mem.envFrees nofree mm l))
  | _, [] => CallKept.refl _
  | mm, (b, c) :: rest => by
    simp only [Mem.envFrees]
    refine CallKept.trans ?_ (callKept_envFrees nofree _ rest)
    split
    · exact CallKept.refl _
    · exact callKept_setLive _ _ _

/-- **The havoc** (`Mem.envApply`) writes bytes and frees heap blocks: `setLive` keeps the static
fields and `hidden`. -/
theorem callKept_envApply (a : FnAttrs) (args held frags cands : List BlockId) (mm : Mem)
    (ans : List (List Nat)) (fs : List Nat) :
    CallKept (globOf mm) (globOf (mm.envApply a args held frags cands ans fs)) := by
  simp only [Mem.envApply]
  refine CallKept.trans ?_ (callKept_envFrees _ _ _)
  rw [globOf_havocAll]
  exact CallKept.refl _

/-- **One environment step's memory effect keeps `CallKept`**, for every environment answer. -/
theorem callKept_envCall {a : FnAttrs} {args held frags roots scan : List BlockId}
    {live : Nat → Bool} {lim : Option Nat}
    {mm mm' : Mem} {ans : List (List Nat)} {fs : List Nat}
    (h : mm.envCall a args held frags roots scan live lim ans fs = .ok mm') :
    CallKept (globOf mm) (globOf mm') := by
  obtain ⟨m₁, h₁, rfl⟩ := Mem.envCall_eq_ok h
  exact (callKept_envEscape h₁).trans (callKept_envApply _ _ _ _ _ _ _ _)

/-- `Root.env` marks on the bytes the environment wrote (`Mem.markEnvFrags`): bytes only. -/
theorem globOf_markEnvFrags (before after : Mem) (tagsOf : BlockId → List Root) :
    globOf (Mem.markEnvFrags before after tagsOf) = globOf after := by
  unfold Mem.markEnvFrags
  refine globOf_foldl _ (fun mm b => ?_) _ _
  dsimp only
  split
  · split
    · rfl
    · refine globOf_foldl _ (fun mm x => ?_) _ _
      obtain ⟨o, n⟩ := x
      dsimp only
      refine globOf_foldl _ (fun mm i => ?_) _ _
      split
      · split <;> rfl
      · rfl
      · rfl
  · rfl

/-! ## The frame-moving steps -/

/-- **Entering a function**: pushing its frame (and charging it) from a state that kept `CallKept`
since `g` gives a running frame's assertion. -/
theorem fnKept_pushFrameB {g : Glob} {mm mm' : Mem} {cfg : SemCfg} {f : Nat}
    (h : CallKept g (globOf mm)) (hp : mm.pushFrameB cfg f = .ok mm') : FnKept g (globOf mm') := by
  unfold Mem.pushFrameB Mem.charge at hp
  split at hp
  · cases hp
    refine ⟨⟨{ usedAt := mm.used }, ?_, ?_, fun _ hb => by simp at hb⟩, ?_, ?_⟩
    · show { usedAt := mm.used } :: mm.frames = _
      rw [show mm.frames = (globOf mm).frames from rfl, h.frames]
    · exact h.used
    · refine h.grel.trans ⟨?_, fun b k hk => ⟨k, ?_, rfl, id⟩, ?_, fun b _ hb => ?_⟩
      · exact Nat.le_refl _
      · exact hk
      · show mm.peak ≤ max mm.peak _; exact Nat.le_max_left _ _
      · simpa [Glob.owned, globOf, Mem.pushFrame] using hb
    · intro b hb
      obtain ⟨k, hk, hh⟩ := h.visible b hb
      exact ⟨k, hk, hh⟩
  · cases hp

/-- **Leaving a function**: popping the frame of a running frame's assertion gives `CallKept`. -/
theorem callKept_popFrame {g : Glob} {mm mm' : Mem} (h : FnKept g (globOf mm))
    (hp : mm.popFrame = .ok mm') : CallKept g (globOf mm') := by
  obtain ⟨⟨top, hf, hu, hfresh⟩, hg, hv⟩ := h
  have hf' : mm.frames = top :: g.frames := hf
  unfold Mem.popFrame at hp
  rw [hf'] at hp
  cases hp
  have hk := callKept_endAll mm top.blks
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl, hu, fun b hb => ?_⟩
  · exact Nat.le_trans hg.count hk.grel.count
  · exact fun b k hk' => by
      obtain ⟨k₁, h₁, hs₁, he₁⟩ := hg.static b k hk'
      obtain ⟨k₂, h₂, hs₂, he₂⟩ := hk.grel.static b k₁ h₁
      exact ⟨k₂, h₂, hs₂.trans hs₁, fun he => he₂ (he₁ he)⟩
  · exact Nat.le_trans hg.peak hk.grel.peak
  · intro b _ ho
    exact ho
  · obtain ⟨k, hk', hh⟩ := hk.visible b (hv b hb)
    exact ⟨k, hk', hh⟩

/-- The memory after giving `n` stack bytes back (`Mem.uncharge`). -/
abbrev uncharged (mm : Mem) (n : Nat) : Mem := { mm with used := mm.used - n }

theorem uncharge_ok {n : Nat} {mm mm' : Mem} (h : mm.uncharge n = .ok mm') :
    mm' = uncharged mm n :=
  (Except.ok.inj h).symm

theorem grel_uncharged (mm : Mem) (n : Nat) :
    MemInst.GRel (globOf mm) (globOf (uncharged mm n)) :=
  GRel.of_blocks rfl (Nat.le_refl _) fun _ h => h

/-- **Giving stack bytes back** (`Mem.uncharge`, a call's copies at its end): it moves `used`
only. -/
theorem fnKept_uncharged {g : Glob} {mm : Mem} {n : Nat} (h : FnKept g (globOf mm)) :
    FnKept g (globOf (uncharged mm n)) := by
  obtain ⟨hup, hg, hv⟩ := h
  exact ⟨hup, hg.trans (grel_uncharged _ _), hv⟩

theorem suspKept_uncharged {m : Module} {g : Glob} {fr : FnFrame} {mm : Mem} {n : Nat}
    (h : SuspKept m g fr (globOf mm)) : SuspKept m g fr (globOf (uncharged mm n)) := by
  obtain ⟨hup, hg, hv⟩ := h
  exact ⟨hup, hg.trans (grel_uncharged _ _), hv⟩

/-- **A stack charge** (`Mem.charge`, `allocaStep`'s first memory step): it moves `used` and `peak`
only, and the frame's `usedAt` is untouched. -/
theorem fnKept_charge {g : Glob} {mm mm' : Mem} {B : Option Nat} {n : Nat}
    (h : FnKept g (globOf mm)) (hc : mm.charge B n = .ok mm') : FnKept g (globOf mm') := by
  obtain rfl := charge_ok hc
  obtain ⟨hup, hg, hv⟩ := h
  exact ⟨hup, hg.trans (grel_charged _ _), hv⟩

/-- **`alloca`** (`Mem.alloca`, `allocaStep`'s placement, after its charge): the new block joins
the running frame's memory frame and is fresh (its id is the block count, at least the
snapshot's); the frame's `usedAt` is untouched. -/
theorem fnKept_alloca {g : Glob} {mm mm' : Mem} {size align : Nat} {sd : Bool} {c : Nat} {p : Ptr}
    (h : FnKept g (globOf mm)) (ha : mm.alloca size align sd c = .ok (p, mm')) :
    FnKept g (globOf mm') := by
  obtain ⟨⟨top, hf, hu, hfresh⟩, hg, hv⟩ := h
  have hf' : mm.frames = top :: g.frames := hf
  obtain ⟨fr, frs, x, hf₀, -, -, rfl, hm₁⟩ := Mem.alloca_eq_ok ha
  rw [hf'] at hf₀
  obtain ⟨h₁, h₂⟩ := List.cons.inj hf₀
  subst h₁ h₂
  have hg₁ : MemInst.GRel (globOf mm) (globOf mm') :=
    grel_push (by rw [hm₁]) (by rw [hm₁]) fun b hb ho => by
      rw [hm₁]; exact not_owned_cons hf' rfl hb ho
  subst hm₁
  have hcount : g.blocks.size ≤ mm.blocks.size := by
    have := hg.count; simpa [globOf] using this
  refine ⟨⟨{ top with blks := mm.blocks.size :: top.blks }, rfl, hu, fun b hb => ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hcount
    · exact hfresh b hb
  · exact hg.trans hg₁
  · exact fun b hb => visible_push rfl (hv b hb)

/-- **`stacksave`** (`LangRef c46feed:15557-15563`): the token is a fresh block registered in the
innermost frame, so that frame still owns only blocks created since `g`, its `usedAt` is kept, and
the old blocks are untouched (`stacksave_ok`). -/
theorem fnKept_stacksave {g : Glob} {mm mm' : Mem} {c : Nat} {p : Ptr}
    (h : FnKept g (globOf mm)) (hs : mm.stacksave c = .ok (p, mm')) : FnKept g (globOf mm') := by
  obtain ⟨⟨top, hf, hu, hfresh⟩, hg, hv⟩ := h
  have hf' : mm.frames = top :: g.frames := hf
  obtain ⟨x, fr, frs, hfr, rfl⟩ := stacksave_ok hs
  rw [hf'] at hfr
  obtain ⟨rfl, rfl⟩ := List.cons.inj hfr
  have hle : g.blocks.size ≤ mm.blocks.size := by
    have := hg.count; simpa [globOf] using this
  have hgrel : MemInst.GRel (globOf mm) (globOf (saved mm x top g.frames)) :=
    grel_push rfl rfl fun b hb ho => not_owned_cons hf' rfl hb ho
  refine ⟨⟨_, rfl, hu, fun b hb => ?_⟩, hg.trans hgrel, fun b hb => ?_⟩
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hle
    · exact hfresh b hb
  · exact visible_push rfl (hv b hb)

/-- The frames `stackrestore` leaves (`restorePlan`): the innermost frame with a suffix of its
blocks and the same `usedAt`, the frames below it unchanged. -/
theorem restorePlan_top {top : Frame} {frs : List Frame} {tok : PPtr} {bs : List BlockId}
    {F : List Frame} {u : Nat} (h : restorePlan (top :: frs) tok = .ok (bs, F, u)) :
    ∃ top', F = top' :: frs ∧ top'.usedAt = top.usedAt ∧ ∀ b ∈ top'.blks, b ∈ top.blks := by
  cases tok with
  | poison => cases h
  | noprov _ => cases h
  | val t =>
    unfold restorePlan at h
    dsimp only at h
    cases hs : top.saves.find? (·.1 = t.blk) with
    | none => rw [hs] at h; cases h
    | some au =>
      obtain ⟨a, u'⟩ := au
      cases hi : top.blks.idxOf? t.blk with
      | none => rw [hs, hi] at h; cases h
      | some i =>
        rw [hs, hi] at h
        cases h
        exact ⟨_, rfl, rfl, fun b hb => List.mem_of_mem_drop hb⟩

/-- **`stackrestore`** (`LangRef c46feed:15557-15563`): it frees blocks (a `setLive`, `hidden`
kept), drops them from the innermost frame and sets `used` back; the frames below and the frame's
`usedAt` are untouched (`stackrestore_eq`, `restorePlan_top`). -/
theorem fnKept_stackrestore {g : Glob} {mm mm' : Mem} {tok : PPtr}
    (h : FnKept g (globOf mm)) (hs : mm.stackrestore tok = .ok mm') : FnKept g (globOf mm') := by
  obtain ⟨⟨top, hf, hu, hfresh⟩, hg, hv⟩ := h
  have hf' : mm.frames = top :: g.frames := hf
  rw [stackrestore_eq, hf'] at hs
  cases hp : restorePlan (top :: g.frames) tok with
  | error e => rw [hp] at hs; cases hs
  | ok r =>
    obtain ⟨bs, F, u⟩ := r
    rw [hp] at hs
    cases hs
    obtain ⟨top', rfl, hu', hsub⟩ := restorePlan_top hp
    have hF : ∀ b ∈ (top' :: g.frames).flatMap (·.blks), b ∈ mm.owned := by
      intro b hb
      simp only [List.flatMap_cons, List.mem_append] at hb
      show b ∈ mm.frames.flatMap (·.blks)
      rw [hf', List.flatMap_cons, List.mem_append]
      exact hb.imp_left (hsub b)
    refine ⟨⟨top', rfl, hu'.trans hu, fun b hb => hfresh b (hsub b hb)⟩,
      hg.trans (grel_restored mm bs u hF), fun b hb => ?_⟩
    exact (callKept_endAll mm bs).visible b (hv b hb)

/-! ## Every frame-owned block exists

`OwnedLt`, a clause of `Mem.Wf` (a `byval` copy made where it holds is owned by no frame,
`allocCopy_ownedLt`, `IR/CallKept/Step.lean`); every run keeps it (`IR/CallKept/Owned.lean`), and
the layer equivalence carries it (`IR/CallKept/Layer.lean`). `freeCopy`'s guard reads the copy
mark instead (`Mem.copyAt`). -/

/-- Every block a frame owns exists (`Mem.Wf`'s `owned` clause, on the global part). -/
def OwnedLt (g : Glob) : Prop := ∀ b ∈ g.owned, b < g.blocks.size

theorem ownedLt_of_wf {mm : Mem} (hw : mm.Wf) : OwnedLt (globOf mm) := by
  intro b hb
  rw [owned_glob] at hb
  obtain ⟨fr, hfr, hb'⟩ := Mem.mem_owned.mp hb
  obtain ⟨k, hk, -⟩ := hw.owned fr hfr b hb'
  simpa [globOf] using Mem.meta?_lt hk

/-- A step that keeps `CallKept` keeps `OwnedLt`: the frames are the same, blocks only added. -/
theorem OwnedLt.callKept {g g' : Glob} (h : OwnedLt g) (hk : CallKept g g') : OwnedLt g' :=
  fun b hb => Nat.lt_of_lt_of_le (h b (hk.owned_eq ▸ hb)) hk.grel.count

end LLVM2Lean.IR.CallKept
