import LLVM2Lean.IR.CallKept.WfInst
import LLVM2Lean.IR.CallKept.Intrinsic

/-!
# `Mem.Wf` across an intrinsic

The `WfK` walk of `Intrinsic.exec` (`IR/CallKept/Intrinsic.lean`'s, with `WfK` for `Keeps`):

* **the offsets the effect check returns lie in the access's range** (`kt_checkEffect_range`:
  `unreadBytes`, the shadows' unmarked `initializes` bytes, `accessVerdict_range`), the data a
  copy's mask is bounded by;
* **a copy** (`memcpy`, `memcpy.inline`, `memmove`; `wfK_copyThen`, `kt_copyWrite`): the read of the source returns a
  mask in the source's range and a post-read poison inside its block (`CopyRd`); the copy, which
  checked its destination for `n` bytes, keeps both, and its destination's bound (`DstIn`), so the
  poison outside the copy (`InitPz.outside`) and the copy's mask (`Mem.maskCopied`) land inside
  their blocks (`kt_copyWrite`). This is the bound `kt_maskCopied_wf` takes, discharged at its site;
* **the other memory intrinsics**: `lifetime` (`Mem.Wf.lifetime`), `memset`, `stacksave`,
  `stackrestore`, a system call's copies out (`wfK_sysRaw`, `Mem.Wf.storeVia`); every other
  intrinsic keeps the view.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst Sound SemM

/-! ## The offsets of the effect check -/
/-- The offsets `l` lie in `[x, x + n)`. -/
def InRange (x n : Nat) (l : List Nat) : Prop := ∀ y ∈ l, x ≤ y ∧ y < x + n

theorem InRange.nil {x n : Nat} : InRange x n [] := fun _ h => nomatch h

theorem InRange.append {x n : Nat} {l₁ l₂ : List Nat} (h₁ : InRange x n l₁)
    (h₂ : InRange x n l₂) : InRange x n (l₁ ++ l₂) := fun y hy =>
  (List.mem_append.mp hy).elim (h₁ y) (h₂ y)

theorem inRange_filterMap {x n : Nat} {f : Nat → Option Nat}
    (hf : ∀ i y, f i = some y → y = x + i) : InRange x n ((List.range n).filterMap f) :=
  fun y hy => by
    obtain ⟨i, hi, hfi⟩ := List.mem_filterMap.mp hy
    have := hf i y hfi
    have hi' := List.mem_range.mp hi
    omega

/-- The unmarked `initializes` bytes a shadow reports lie in the access's range. -/
theorem ParamShadow.access_range {pr : ParamShadow} {r o : Bool} {blk x n : Nat} {wr mk : Bool}
    {res : ParamShadow × List Nat} (h : pr.access r o blk x n wr mk = .ok res) :
    InRange x n res.2 := by
  have hX : InRange x n (if (r && blk == pr.blk && !pr.inits.isEmpty) = true then
      if wr = true then
        ((if (mk && !o) = true then { pr with marked := ivInsert x (x + n) pr.marked } else pr), [])
      else (pr, (List.range n).filterMap fun i =>
        if (inInits pr.inits (x + i) && !ivMem (x + i) pr.marked) = true then some (x + i) else none)
    else (pr, [])).2 := by
    split
    · split
      · exact InRange.nil
      · exact inRange_filterMap fun i y h => by split at h <;> cases h; rfl
    · exact InRange.nil
  unfold ParamShadow.access at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  revert hX
  generalize (if (r && blk == pr.blk && !pr.inits.isEmpty) = true then
      if wr = true then
        ((if (mk && !o) = true then { pr with marked := ivInsert x (x + n) pr.marked } else pr), [])
      else (pr, (List.range n).filterMap fun i =>
        if (inInits pr.inits (x + i) && !ivMem (x + i) pr.marked) = true then some (x + i) else none)
    else (pr, [])) = X at h
  intro hX
  obtain ⟨pr1, pz1⟩ := X
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · split at h
          · cases h; exact hX
          · cases h
        · cases h; exact hX
  · split at h
    · split at h
      · cases h; exact hX
      · cases h
    · cases h; exact hX

theorem ParamShadow.accessAll_range {aid : Nat} {blk : BlockId} {cands : List (List Root)}
    {x n : Nat} {wr mk : Bool} :
    ∀ {prs : List ParamShadow} {res : List ParamShadow × List Nat},
      ParamShadow.accessAll aid blk cands x n wr mk prs = .ok res → InRange x n res.2
  | [], res, h => by cases h; exact InRange.nil
  | pr :: prs, res, h => by
    simp only [ParamShadow.accessAll, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i v₁ h₁
      split at h
      · cases h
      · rename_i v₂ h₂
        cases h
        exact (ParamShadow.access_range h₁).append (ParamShadow.accessAll_range h₂)

theorem Act.accessAll_range {blk : BlockId} {cands : List (List Root)} {x n : Nat} {wr mk : Bool} :
    ∀ {as : List Act} {res : List Act × List Nat},
      Act.accessAll blk cands x n wr mk as = .ok res → InRange x n res.2
  | [], res, h => by cases h; exact InRange.nil
  | a :: as, res, h => by
    simp only [Act.accessAll, bind, Except.bind, pure, Except.pure] at h
    by_cases hp : a.params.isEmpty = true
    · simp only [hp, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i v₂ h₂
        cases h
        exact InRange.nil.append (Act.accessAll_range h₂)
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i v₁ h₁
        split at h
        · cases h
        · rename_i v₂ h₂
          cases h
          exact (ParamShadow.accessAll_range h₁).append (Act.accessAll_range h₂)

theorem accessCheckIn_range {s : St} {b : BlockId} {x : Nat} {cands : List (List Root)} {n : Nat}
    {wr mk : Bool} {r : BlockMeta × List Act × List Nat}
    (h : accessCheckIn s b x cands n wr mk = .ok (some r)) : InRange x n r.2.2 := by
  unfold accessCheckIn at h
  simp only [HeapReg.recsOf_mem] at h
  split at h
  · cases h
  · cases hk : s.mem.meta? b with
    | none => simp [hk, pure, Except.pure] at h
    | some k =>
      simp only [hk] at h
      split at h
      · cases h
      split at h
      · cases h
      cases ha : Act.accessAll b cands x n wr mk s.acts with
      | error e => simp [ha, bind, Except.bind] at h
      | ok v =>
        simp [ha, bind, Except.bind, pure, Except.pure] at h
        rw [← h]
        exact Act.accessAll_range (res := v) ha

theorem accessCheck_range {s : St} {b : BlockId} {x : Nat} {cands : List (List Root)} {n : Nat}
    {wr mk : Bool} {r : BlockMeta × List Act × List Nat}
    (h : accessCheck s b x cands n wr mk = .ok (some r)) : InRange x n r.2.2 := by
  obtain ⟨s', _, acts, h'⟩ := accessCheck_some h
  exact accessCheckIn_range (r := (r.1, acts, r.2.2)) h'

theorem unreadBytes_range {since : Nat → BlockId → Bool} {q : Ptr} {k : BlockMeta} {x n : Nat}
    {as : List Act} : InRange x n (unreadBytes since q k x n as) :=
  inRange_filterMap fun i y h => by split at h <;> cases h; rfl

theorem accessVerdict_range {s : St} {q : Ptr} {n : Nat} {wr mk : Bool}
    {r : BlockMeta × List Act × List Nat × List Nat}
    (h : accessVerdict s q n wr mk = .ok (some r)) :
    InRange q.off.toNat n r.2.2.1 ∧ InRange q.off.toNat n r.2.2.2 := by
  unfold accessVerdict accessVerdictIn at h
  cases hc : accessCheck s q.blk q.off.toNat (s.rootSets q) n wr mk with
  | error e => simp [hc, bind, Except.bind] at h
  | ok v =>
    cases v with
    | none => simp [hc, bind, Except.bind, pure, Except.pure] at h
    | some v =>
      have := accessCheck_range hc
      simp [hc, bind, Except.bind, pure, Except.pure] at h
      rw [← h]
      refine ⟨this, ?_⟩
      split
      · exact InRange.nil
      · intro y hy
        obtain ⟨T, -, hT⟩ := List.mem_flatMap.mp hy
        exact unreadBytes_range y hT

section
variable {w : Who}

/-- **The offsets the effect check returns lie in the access's range** `[q.off, q.off + n)`; the
check changes no memory. -/
theorem kt_checkEffect_range {p : PPtr} {n : Nat} {wr d : Bool} {R : Mem → Prop} :
    KT (fun s => R s.mem) (checkEffect p n wr d)
      (fun ur s => R s.mem ∧ ∀ q, p = .val q → InRange q.off.toNat n ur) := by
  unfold checkEffect
  simp only [checkForeign_mem, pure_bind]
  refine KT.bind (R := fun a s => a = s ∧ R s.mem)
    (KT.conseq KT.get (fun _ h => h) fun _ _ h => ⟨h.1, h.2⟩) fun s₀ => ?_
  split
  · exact KT.pure _ fun _ h => ⟨h.2, fun _ _ => InRange.nil⟩
  · split
    · rename_i q
      split
      · split
        · split
          · exact KT.ub _
          · exact KT.pure _ fun _ h => ⟨h.2, fun _ _ => InRange.nil⟩
          · rename_i k acts pz ur hv
            refine KT.bind (R := fun _ s => R s.mem) (KT.modify fun _ h => h.2) fun _ =>
              KT.pure _ fun _ h => ⟨h, fun q' hq => ?_⟩
            cases hq
            have := accessVerdict_range hv
            split
            · exact this.2
            · exact this.2.append this.1
        · exact KT.ub _
      · exact KT.pure _ fun _ h => ⟨h.2, fun _ _ => InRange.nil⟩
      · rename_i k acts pz ur hv
        refine KT.bind (R := fun _ s => R s.mem) (KT.modify fun _ h => h.2) fun _ =>
          KT.pure _ fun _ h => ⟨h, fun q' hq => ?_⟩
        cases hq
        have := accessVerdict_range hv
        split
        · exact this.2
        · exact this.2.append this.1
    · exact KT.pure _ fun _ h => ⟨h.2, fun _ _ => InRange.nil⟩



end

/-! ## A copy's write -/

/-- The destination `d` of a copy of `n` bytes lies inside its block. -/
def DstIn (d : PPtr) (n : Nat) (mm : Mem) : Prop :=
  ∀ d' : Ptr, d = .val d' → ∃ k, mm.meta? d'.blk = some k ∧ d'.off.toNat + n ≤ k.size

theorem DstIn.sizes {d : PPtr} {n : Nat} {mm mm' : Mem} (h : DstIn d n mm) (hs : SizesKept mm mm') :
    DstIn d n mm' := fun d' hd => by
  obtain ⟨k, hk, hn⟩ := h d' hd
  obtain ⟨k', hk', he⟩ := hs _ k hk
  exact ⟨k', hk', he ▸ hn⟩

theorem SizesKept.of_blocks {mm mm' : Mem} (h : mm'.blocks = mm.blocks) : SizesKept mm mm' :=
  fun b k hk => ⟨k, by simpa [Mem.meta?, h] using hk, rfl⟩

/-- **A copy that wrote `len ≠ 0` bytes checked its destination**, and moved no block. -/
theorem memmove_dst {m m' : Mem} {d s : PPtr} {len : Nat} (hl : len ≠ 0)
    (h : m.memmove d s len = .ok m') : DstIn d len m' ∧ m'.blocks = m.blocks := by
  obtain ⟨d, s, rfl, rfl⟩ := Mem.memmove_ok_val h hl
  obtain ⟨ks, kd, -, hd, rfl⟩ := Mem.memmove_eq_ok h hl
  have hc := (Mem.check_eq_ok_iff).mp hd
  exact ⟨fun d' hd' => by cases hd'; exact ⟨kd, by simpa using hc.2.1, hc.2.2.2.2.2.1⟩, rfl⟩

theorem memcpy_dst {m m' : Mem} {d s : PPtr} {len : Nat} (hl : len ≠ 0)
    (h : m.memcpy d s len = .ok m') : DstIn d len m' ∧ m'.blocks = m.blocks := by
  obtain ⟨d, s, rfl, rfl⟩ := Mem.memcpy_ok_val h hl
  obtain ⟨ks, kd, -, hd, -, -, rfl⟩ := Mem.memcpy_eq_ok h hl
  have hc := (Mem.check_eq_ok_iff).mp hd
  exact ⟨fun d' hd' => by cases hd'; exact ⟨kd, by simpa using hc.2.1, hc.2.2.2.2.2.1⟩, rfl⟩

theorem memmove_blocks {m m' : Mem} {d s : PPtr} {len : Nat} (h : m.memmove d s len = .ok m') :
    m'.blocks = m.blocks := by
  by_cases hl : len = 0
  · simp [Mem.memmove, hl] at h; subst h; rfl
  · exact (memmove_dst hl h).2

theorem memcpy_blocks {m m' : Mem} {d s : PPtr} {len : Nat} (h : m.memcpy d s len = .ok m') :
    m'.blocks = m.blocks := by
  by_cases hl : len = 0
  · simp [Mem.memcpy, hl] at h; subst h; rfl
  · exact (memcpy_dst hl h).2

/-- The poison outside a copy's destination stays inside its block (`InitPz.outside` keeps the
block and the size). -/
theorem InitPz.outside_inBlock {pz : Option InitPz} {d : PPtr} {n : Nat} {mm : Mem}
    (h : ∀ z, pz = some z → z.InBlock mm) : ∀ z, InitPz.outside pz d n = some z → z.InBlock mm := by
  intro z hz
  unfold InitPz.outside at hz
  split at hz
  · rename_i z₀ q
    have h₀ := h z₀ rfl
    dsimp only at hz
    split at hz
    · split at hz
      · cases hz
      · cases hz; exact h₀
    · cases hz; exact h₀
  · exact h z hz

section
variable {w : Who}

/-- What the read of a copy's source leaves for its write: the post-read poison inside its block,
the mask in the source's range. -/
def CopyRd (s : PPtr) (n : Nat) (r : List Nat × Option InitPz) (st : St) : Prop :=
  WfPz r.2 st ∧ ∀ s' : Ptr, s = .val s' → InRange s'.off.toNat n r.1

/-- The rest of a copy after its read `r` keeps `Mem.Wf` (a goal of the walk of `Intrinsic.exec`,
closed by `kt_copyWrite`). -/
def CopyK (s : PPtr) (n : Nat) (r : List Nat × Option InitPz) {β : Type} (x : M β) : Prop :=
  KT (CopyRd s n r) x (fun _ st => st.mem.Wf)

/-- **The effect check of a read with its mask's range** (`checkRead`): the post-read poison
inside its block, the mask in the read's range. -/
theorem kt_checkRead_range {s : PPtr} {n : Nat} :
    KT (fun st => st.mem.Wf) (checkRead s n) (CopyRd s n) := by
  unfold checkRead
  refine KT.bind (R := fun a st => a = st ∧ st.mem.Wf) KT.get fun s₀ => ?_
  dsimp only
  refine KT.bind (R := fun ur st => WfPz (s₀.readInits s n) st ∧
    ∀ s' : Ptr, s = .val s' → InRange s'.off.toNat n ur) ?_ fun ur => KT.pure _ fun _ h => h
  refine KT.intro fun st hs => ?_
  obtain ⟨rfl, hw⟩ := hs
  exact (kt_checkEffect_range (p := s) (n := n) (wr := false) (d := true)
    (R := fun mm => mm.Wf ∧ ∀ z, s₀.readInits s n = some z → z.InBlock mm)).conseq
    (fun _ h => by subst h; exact ⟨hw, fun _ h => inBlock_readInits h⟩) fun _ _ h => h

/-- The destination's bound of every offset of a copy's mask (`kt_maskCopied_wf`'s). -/
def MaskIn (d s : PPtr) (ur : List Nat) (mm : Mem) : Prop :=
  ∀ d' s' : Ptr, d = .val d' → s = .val s' → ∀ y ∈ ur,
    ∃ k, mm.meta? d'.blk = some k ∧ d'.off.toNat + (y - s'.off.toNat) < k.size

theorem MaskIn.sizes {d s : PPtr} {ur : List Nat} {mm mm' : Mem} (h : MaskIn d s ur mm)
    (hs : SizesKept mm mm') : MaskIn d s ur mm' := fun d' s' hd hs' y hy => by
  obtain ⟨k, hk, hn⟩ := h d' s' hd hs' y hy
  obtain ⟨k', hk', he⟩ := hs _ k hk
  exact ⟨k', hk', he ▸ hn⟩

/-- A mask in the source's range lands inside a destination that holds the copy. -/
theorem maskIn_of_dst {d s : PPtr} {n : Nat} {ur : List Nat} {mm : Mem}
    (hr : ∀ s' : Ptr, s = .val s' → InRange s'.off.toNat n ur) (hd : n ≠ 0 → DstIn d n mm) :
    MaskIn d s ur mm := fun d' s' hd' hs' y hy => by
  have hy' := hr s' hs' y hy
  obtain ⟨k, hk, hn⟩ := hd (by omega) d' hd'
  exact ⟨k, hk, by omega⟩

/-- **A copy's write** (`Intrinsic.exec`'s `memcpy`/`memmove` after the read `r`): the copy writes
inside its checked destination, which holds the read's mask (`maskIn_of_dst`); the post-read
poison outside the destination and the mask land inside their blocks. The bounds of
`kt_poisonInits_wf` and `kt_maskCopied_wf`, discharged from the read (`CopyRd`) and the copy's
check. -/
theorem kt_copyWrite {d s : PPtr} {n : Nat} {move : Prop} {dec : Decidable move}
    {r : List Nat × Option InitPz} {vol : Bool} :
    CopyK s n r
      (LHeap.access w (@CReq.copy move dec d s n vol) >>= fun _ =>
        poisonInits (InitPz.outside r.2 d n) >>= fun _ =>
        if r.1.isEmpty = true then pure Val.unit
        else LHeap.access w (.maskCopied d s r.1) >>= fun _ => pure Val.unit : M Val) := by
  unfold CopyK
  simp only [access_mem, memAccess_copy]
  refine KT.bind (R := fun _ st => st.mem.Wf ∧ (∀ z, r.2 = some z → z.InBlock st.mem) ∧
    MaskIn d s r.1 st.mem) ?_ fun _ => ?_
  · split
    · exact KT.memWrite fun _ ⟨⟨hw, hz⟩, hr⟩ _ hm =>
        ⟨hw.memmove hm, fun z h => (hz z h).sizes (SizesKept.of_blocks (memmove_blocks hm)),
          maskIn_of_dst hr fun hn => (memmove_dst hn hm).1⟩
    · exact KT.memWrite fun _ ⟨⟨hw, hz⟩, hr⟩ _ hm =>
        ⟨hw.memcpy hm, fun z h => (hz z h).sizes (SizesKept.of_blocks (memcpy_blocks hm)),
          maskIn_of_dst hr fun hn => (memcpy_dst hn hm).1⟩
  refine KT.bind (R := fun _ st => st.mem.Wf ∧ MaskIn d s r.1 st.mem) ?_ fun _ => ?_
  · refine KT.and ((kt_poisonInits_wf _).conseq (fun _ h => ⟨h.1,
      InitPz.outside_inBlock h.2.1⟩) fun _ _ h => h) ?_
    exact (keeps_poisonInits.sizes (R := MaskIn d s r.1) fun _ _ h hs => h.sizes hs).conseq
      (fun _ h => h.2.2) fun _ _ h => h
  split
  · exact KT.pure _ fun _ h => h.1
  · exact KT.bind ((kt_maskCopied_wf (w := w) d s r.1).conseq (fun _ h => ⟨h.1, h.2⟩)
      fun _ _ h => h) fun _ => KT.pure _ fun _ h => h

/-- `kt_copyWrite` with the content requests unfolded (`access_mem`, `memAccess`), the form a walk
that rewrote them reaches. -/
theorem kt_copyWriteM {d s : PPtr} {n : Nat} {move : Prop} {dec : Decidable move}
    {r : List Nat × Option InitPz} :
    CopyK s n r
      ((@ite (M Unit) move dec (IR.memWrite (·.memmove d s n)) (IR.memWrite (·.memcpy d s n))) >>=
        fun _ => poisonInits (InitPz.outside r.2 d n) >>= fun _ =>
        if r.1.isEmpty = true then pure Val.unit
        else IR.memWrite (fun mm => .ok (mm.maskCopied d s r.1)) >>= fun _ => pure Val.unit :
        M Val) :=
  kt_copyWrite (w := Who.main) (d := d) (s := s) (n := n) (move := move) (dec := dec) (r := r)
    (vol := false)

theorem _root_.LLVM2Lean.IR.InitPz.outside_none (d : PPtr) (n : Nat) :
    InitPz.outside none d n = none := by
  cases d <;> rfl

/-- **A copy that reads its source** (`n ≠ 0`): the read returns a mask in the source's range and
a post-read poison inside its block (`kt_checkRead_range`), the destination's effect check keeps
them, and the rest of the copy starts from them (`CopyK`, closed by `kt_copyWrite`). A copy of no
bytes reads nothing: its rest is walked directly, with no mask and no poison. -/
theorem wfK_copyThen {β : Type} {s d : PPtr} {n : Nat} {g : List Nat × Option InitPz → M β}
    (hg : ∀ r, CopyK s n r (g r)) :
    WfK β (checkRead s n >>= fun r => Functor.discard (checkEffect d n true) >>= fun _ => g r) := by
  refine KT.bind kt_checkRead_range fun r => ?_
  refine KT.bind (R := fun _ => CopyRd s n r) ?_ fun _ => hg r
  refine KT.map_same ?_ |>.conseq (fun _ h => h) fun _ _ h => h
  exact (kt_checkEffect_range (p := d) (n := n) (wr := true) (R := fun mm => mm.Wf ∧
    (∀ z, r.2 = some z → z.InBlock mm) ∧ ∀ s' : Ptr, s = .val s' → InRange s'.off.toNat n r.1)).conseq
    (fun _ h => ⟨h.1.1, h.1.2, h.2⟩) fun _ _ h => ⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2⟩

/-! ## The intrinsics -/

theorem viewK_emit (e : Event) : ViewK Unit (SemM.emit e : M Unit) :=
  ViewK.of_run fun _ _ _ hs => hs

theorem viewK_immBool {v : Val} : ViewK _ (immBool v : M Bool) := by
  unfold immBool; view_walk

theorem viewK_memLen {w : Nat} {v : Val} : ViewK _ (memLen w v : M Nat) := by
  unfold memLen; view_walk

theorem viewK_checkInlineRanges {i : Intrinsic} {d s : PPtr} {n : Nat} :
    ViewK _ (checkInlineRanges i d s n : M Unit) := by
  unfold checkInlineRanges; view_walk

theorem viewK_copyOverlapUB {d s : PPtr} {n : Nat} : ViewK _ (copyOverlapUB d s n : M Unit) := by
  unfold copyOverlapUB; view_walk

theorem viewK_volatileBulk {vol : Bool} {i : Intrinsic} {d : PPtr} {s : Option PPtr} {n : Nat} :
    ViewK _ (volatileBulk vol i d s n : M Unit) := by
  unfold volatileBulk; view_walk
  all_goals first
    | exact viewK_emit _
    | exact viewK_checkInlineRanges
    | exact viewK_copyOverlapUB

theorem viewK_volatileAfter {vol : Bool} : ViewK _ (volatileAfter vol : M Unit) := by
  unfold volatileAfter; view_walk

/-- `kt_copyWrite` followed by a volatile memory intrinsic's environment answer (`volatileAfter`),
the rest of `Intrinsic.exec`'s copy: the answer draws, or ends the run, and keeps `Mem.Wf`. -/
theorem kt_copyWriteV {d s : PPtr} {n : Nat} {move : Prop} {dec : Decidable move}
    {r : List Nat × Option InitPz} {vol : Bool} :
    CopyK s n r
      (LHeap.access w (@CReq.copy move dec d s n vol) >>= fun _ =>
        poisonInits (InitPz.outside r.2 d n) >>= fun _ =>
        if r.1.isEmpty = true then volatileAfter vol >>= fun _ => pure Val.unit
        else LHeap.access w (.maskCopied d s r.1) >>= fun _ =>
          volatileAfter vol >>= fun _ => pure Val.unit : M Val) := by
  unfold CopyK
  simp only [access_mem, memAccess_copy]
  refine KT.bind (R := fun _ st => st.mem.Wf ∧ (∀ z, r.2 = some z → z.InBlock st.mem) ∧
    MaskIn d s r.1 st.mem) ?_ fun _ => ?_
  · split
    · exact KT.memWrite fun _ ⟨⟨hw, hz⟩, hr⟩ _ hm =>
        ⟨hw.memmove hm, fun z h => (hz z h).sizes (SizesKept.of_blocks (memmove_blocks hm)),
          maskIn_of_dst hr fun hn => (memmove_dst hn hm).1⟩
    · exact KT.memWrite fun _ ⟨⟨hw, hz⟩, hr⟩ _ hm =>
        ⟨hw.memcpy hm, fun z h => (hz z h).sizes (SizesKept.of_blocks (memcpy_blocks hm)),
          maskIn_of_dst hr fun hn => (memcpy_dst hn hm).1⟩
  refine KT.bind (R := fun _ st => st.mem.Wf ∧ MaskIn d s r.1 st.mem) ?_ fun _ => ?_
  · refine KT.and ((kt_poisonInits_wf _).conseq (fun _ h => ⟨h.1,
      InitPz.outside_inBlock h.2.1⟩) fun _ _ h => h) ?_
    exact (keeps_poisonInits.sizes (R := MaskIn d s r.1) fun _ _ h hs => h.sizes hs).conseq
      (fun _ h => h.2.2) fun _ _ h => h
  split
  · exact KT.bind ((ViewK.wfK viewK_volatileAfter).conseq (fun _ h => h.1) fun _ _ h => h)
      fun _ => KT.pure _ fun _ h => h
  · exact KT.bind ((kt_maskCopied_wf (w := w) d s r.1).conseq (fun _ h => ⟨h.1, h.2⟩)
      fun _ _ h => h) fun _ =>
        KT.bind (ViewK.wfK viewK_volatileAfter) fun _ => KT.pure _ fun _ h => h

/-- `kt_copyWriteV` with the content requests unfolded (`access_mem`, `memAccess`). -/
theorem kt_copyWriteVM {d s : PPtr} {n : Nat} {move : Prop} {dec : Decidable move}
    {r : List Nat × Option InitPz} {vol : Bool} :
    CopyK s n r
      ((@ite (M Unit) move dec (IR.memWrite (·.memmove d s n)) (IR.memWrite (·.memcpy d s n))) >>=
        fun _ => poisonInits (InitPz.outside r.2 d n) >>= fun _ =>
        if r.1.isEmpty = true then volatileAfter vol >>= fun _ => pure Val.unit
        else IR.memWrite (fun mm => .ok (mm.maskCopied d s r.1)) >>= fun _ =>
          volatileAfter vol >>= fun _ => pure Val.unit : M Val) :=
  kt_copyWriteV (w := Who.main) (d := d) (s := s) (n := n) (move := move) (dec := dec) (r := r)
    (vol := vol)

/-- **A copy's rest that needs nothing of its read but `Mem.Wf`**: over the interpreter's cap, the
checks after the read and the refusal (`Intrinsic.exec`). -/
theorem CopyK.of_wfK {s : PPtr} {n : Nat} {r : List Nat × Option InitPz} {β : Type} {x : M β}
    (h : WfK β x) : CopyK s n r x :=
  h.conseq (fun _ h => h.1.1) fun _ _ h => h

theorem viewK_assumeAlignExec {aw ow : Nat} {p a o : Val} :
    ViewK _ (assumeAlignExec aw ow p a o : M Unit) := by
  unfold assumeAlignExec; view_walk

theorem viewK_intLanes {t : Ty} {v : Val} : ViewK _ (intLanes t v : M _) := by
  unfold intLanes; view_walk

theorem viewK_ofLanes {w : Nat} {isVec : Bool} {xs : List (PVal w)} :
    ViewK _ (ofLanes w isVec xs : M _) := by
  unfold ofLanes; view_walk

theorem viewK_typeidFor {v : Val} : ViewK _ (Eh.typeidFor v : M _) := by
  unfold Eh.typeidFor; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_emit _)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_immBool)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_memLen)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_checkInlineRanges)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_copyOverlapUB)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_volatileBulk)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_volatileAfter)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_assumeAlignExec)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_intLanes)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_ofLanes)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_typeidFor)

theorem viewK_lanes1 {t : Ty} {f : {w : Nat} → PVal w → PVal w} {a : Val} :
    ViewK _ (lanes1 t f a : M Val) := by
  unfold lanes1; view_walk

theorem viewK_lanes2 {t : Ty} {f : {w : Nat} → PVal w → PVal w → PVal w} {a b : Val} :
    ViewK _ (lanes2 t f a b : M Val) := by
  unfold lanes2; view_walk

theorem viewK_lanes3 {t : Ty} {f : {w : Nat} → PVal w → PVal w → PVal w → PVal w} {a b c : Val} :
    ViewK _ (lanes3 t f a b c : M Val) := by
  unfold lanes3; view_walk

macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_lanes1)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_lanes2)
macro_rules | `(tactic| view_leaf) => `(tactic| with_reducible exact viewK_lanes3)

/-- The body of a `wfK_intrinsicExec` case: the call unfolded, then the walk with the memory
intrinsics' writes. -/
macro "intr_wf_body" : tactic => `(tactic| (
  delta Intrinsic.exec; dsimp only
  repeat' (first
    | wf_struct
    | (with_reducible refine WfK.memWrite fun _ _ h hm => ?_
       first | exact h.lifetime hm | exact h.memset hm | exact h.stackrestore hm)
    | (with_reducible refine WfK.liftMem fun _ _ _ h hm => ?_
       exact h.stacksave hm)
    | wf_leaf)))

/-- The body of a copy (`memcpy`, `memcpy.inline`, `memmove`): the read's join point bound
(`pure_bind`), a copy of no bytes simplified (no mask, no poison), then the walk with the read
(`wfK_copyThen`) on the `WfK` goals only, and the rest of each copy (`CopyK`) closed last by
`kt_copyWriteV` (the copy, then the volatile answer, `volatileAfter`), or, over the interpreter's
cap, walked as a `WfK` goal (`CopyK.of_wfK`: its checks and its refusal write nothing). -/
macro "intr_wf_copy" : tactic => `(tactic| (
  delta Intrinsic.exec; dsimp only
  simp only [pure_bind, InitPz.outside_none, poisonInits_none, List.isEmpty_nil, ↓reduceIte]
  repeat' (first
    | (with_reducible refine wfK_copyThen fun _ => ?_)
    | ((with_reducible change WfK _ _); wf_struct)
    | (with_reducible refine WfK.memWrite fun _ _ h hm => ?_
       first | exact h.memmove hm | exact h.memcpy hm)
    | wf_leaf)
  all_goals first
    | exact kt_copyWriteVM
    | exact kt_copyWriteV
    | exact kt_copyWriteM
    | exact kt_copyWrite
    | (refine CopyK.of_wfK ?_
       repeat' (first
         | exact KT.unsupported_bind _
         | with_reducible exact ViewK.wfK viewK_poisonInits
         | wf_struct
         | wf_leaf))))

/-! ## The variable argument intrinsics (`Sem/VaList.lean`)

The tag's copy is `memcpy`'s (`wfK_copyThen`, `kt_copyWrite`); `va_start`'s first run makes the
areas (`Mem.Wf.alloca`) and stores the images and the tag, `va_end` stores poison
(`Mem.Wf.storeVia`). -/

theorem wfK_vaCopyBytes {d s : PPtr} : WfK Val (vaCopyBytes d s : M Val) := by
  delta vaCopyBytes; dsimp only
  simp only [pure_bind]
  repeat' (first
    | (with_reducible refine wfK_copyThen fun _ => ?_)
    | ((with_reducible change WfK _ _); wf_struct)
    | wf_leaf)
  all_goals first | exact kt_copyWriteM | exact kt_copyWrite

/-- One step of a `WfK` walk over the variable argument intrinsics' writes. -/
macro "va_wf_step" : tactic => `(tactic| first
    | wf_struct
    | (with_reducible refine WfK.memWrite fun _ _ h hm => ?_
       exact h.storeVia hm)
    | (with_reducible refine WfK.liftMem fun _ _ _ h hm => ?_
       exact h.alloca hm)
    | (with_reducible refine WfK.memWrite fun _ _ h hm => ?_
       exact h.initGlobal hm)
    | with_reducible exact wfK_vaCopyBytes
    | wf_leaf)

/-- A `WfK` walk over the variable argument intrinsics' writes. -/
macro "va_wf_walk" : tactic => `(tactic| repeat' va_wf_step)

theorem wfK_vaBuild (pr : VaPrep) : WfK VaRec (vaBuild pr : M VaRec) := by
  unfold vaBuild; va_wf_walk
theorem wfK_vaAreas : WfK (VaRec × Option VaPrep) (vaAreas : M (VaRec × Option VaPrep)) := by
  unfold vaAreas
  repeat' (first | with_reducible exact wfK_vaBuild _ | wf_struct | wf_leaf)
theorem wfK_vaFill (p : Ptr) (bs : List Byte) : WfK Unit (vaFill p bs : M Unit) := by
  unfold vaFill; va_wf_walk
theorem wfK_vaStartExec (p : Val) : WfK Unit (vaStartExec p : M Unit) := by
  unfold vaStartExec
  repeat' (first
    | with_reducible exact wfK_vaAreas
    | with_reducible exact wfK_vaFill _ _
    | va_wf_step)
theorem wfK_vaEndExec (p : Val) : WfK Unit (vaEndExec p : M Unit) := by
  unfold vaEndExec; va_wf_walk
theorem wfK_vaCopyExec (d s : Val) : WfK Unit (vaCopyExec d s : M Unit) := by
  unfold vaCopyExec; va_wf_walk

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_vaStartExec _)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_vaEndExec _)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_vaCopyExec _ _)

/-! ### IR/Sem/Sys/Raw.lean: the raw entry

`Intrinsic.syscall` runs a system call whole in its caller's step (`Sys.raw`): the registers'
words, the OS requests, the environment's answers and the caller's bytes, a copy in a read
(`checkRead`, one load) and a copy out a store, as `Libc.storeBytes`'s (`Mem.Wf.storeVia`). The OS
library's leaves this walk needs (`wfK_osReq`, `wfK_onMain`, `wfK_forM`,
`wfK_draw`, `wfK_ensureStarted`) are here, below the intrinsics' walk, rather than with the C
library's (`IR/CallKept/WfCall.lean`). -/

/-- An OS request at `Mem` is the plain one (`osReqPlain`): it keeps the memory. -/
theorem wfK_osReq {β : Type} (r : OSReq β) : WfK _ (LHeap.osReq (H := Mem) w r) := by
  show WfK β (osReqPlain r : M β)
  cases r <;> (simp only [osReqPlain]; wf_walk)

macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_osReq _)

/-- The main-thread gate (`Sys.onMain`) runs the entry or is `unsupported`. -/
theorem wfK_onMain [Who] {α : Type} {x : M α} (hx : WfK α x) : WfK α (Sys.onMain x) := by
  unfold Sys.onMain; split
  · exact hx
  · wf_walk

macro_rules | `(tactic| wf_struct) => `(tactic| with_reducible refine wfK_onMain ?_)

/-- A list's effects, in order (`List.forM`), keep the memory well formed when each does. -/
theorem wfK_forM {γ : Type} {f : γ → M PUnit} (hf : ∀ a, WfK PUnit (f a)) :
    ∀ l : List γ, WfK PUnit (l.forM f)
  | [] => Closed.pure _
  | a :: l => WfK.bind (hf a) fun _ => wfK_forM hf l
macro_rules | `(tactic| wf_struct) => `(tactic| with_reducible refine wfK_forM (fun _ => ?_) _)
/-- The environment's answer to a question (`Sys.draw`): no memory. -/
theorem wfK_draw {q : OS.Ask} : WfK _ (Sys.draw q : M OS.Answer) := by
  unfold Sys.draw; split <;> wf_walk
/-- The start at the first OS entry (`Sys.ensureStarted`): OS requests and answers only. -/
theorem wfK_ensureStarted {cfg : SemCfg} : WfK _ (Sys.ensureStarted cfg : M Unit) := by
  unfold Sys.ensureStarted Sys.startAnswers; wf_walk
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_draw)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_ensureStarted)
/-- The source's word at a point of a call (`Sys.src`): OS requests and answers only. -/
theorem wfK_src {cfg : SemCfg} {p : Sys.Point} :
    WfK _ (Sys.src cfg p : M (Option (List Nat))) := by
  unfold Sys.src; split <;> wf_walk
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_src)
/-- The answer to a question (`Sys.answer`): the source's numbers, or the reference draw. -/
theorem wfK_answer {cfg : SemCfg} {q : OS.Ask} : WfK _ (Sys.answer cfg q : M OS.Answer) := by
  unfold Sys.answer; split <;> wf_walk
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_answer)

/-- The registers' words (`Sys.rawWords`): reads of values. -/
theorem wfK_rawWords : ∀ vs : List Val, WfK _ (Sys.rawWords vs : M (List Nat))
  | [] => Closed.pure _
  | _ :: vs => by
    rw [Sys.rawWords]
    repeat' (first | with_reducible exact wfK_rawWords vs | wf_struct | wf_leaf)
/-- A call decoded through the kernel's table (`Sys.rawDecode`). -/
theorem wfK_rawDecode {mem : Bool} {num : Val} {args : List Val} :
    WfK _ (Sys.rawDecode mem num args : M (OS.Linux.Call Val)) := by
  unfold Sys.rawDecode
  repeat' (first | with_reducible exact wfK_rawWords _ | wf_struct | wf_leaf)
/-- The caller's bytes read at the raw entry (`Sys.rawCopyIn`): a read. -/
theorem wfK_rawCopyIn {bulk : Option Nat} {p : Val} {n : Nat} :
    WfK _ (Sys.rawCopyIn bulk p n : M (List UInt8)) := by
  unfold Sys.rawCopyIn
  repeat' (first | with_reducible exact ViewK.wfK viewK_poisonInits | wf_struct | wf_leaf)
/-- The bytes stored for the caller at the raw entry (`Sys.rawCopyOut`), as `Libc.storeBytes`. -/
theorem wfK_rawCopyOut {bulk : Option Nat} {p : Val} {bs : List UInt8} :
    WfK _ (Sys.rawCopyOut bulk p bs : M Unit) := by
  unfold Sys.rawCopyOut
  repeat' (first
    | wf_struct
    | (with_reducible refine WfK.memWrite fun _ _ h hm => ?_
       exact h.storeVia hm)
    | wf_leaf)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_rawCopyIn)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_rawCopyOut)

/-- The steps of a section run through an instance at the raw entry (`OSOps.run`). -/
macro "raw_run_wf" : tactic => `(tactic| (
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll
  wf_walk))

/-- A section through the instance at the raw entry (`OSOps.run` over `Sys.rawOps`). -/
theorem wfK_rawOpsRun {cfg : SemCfg} {A R : Type} {sp : OS.Spec PosixExt A Val R} {a : A} :
    WfK _ ((Sys.rawOps cfg).run sp a : M (Option R)) := by
  unfold Sys.rawOps; raw_run_wf
/-- A section that copies nothing (`OSOps.run` over `Sys.quietOps`). -/
theorem wfK_quietOpsRun {cfg : SemCfg} {A R : Type} {sp : OS.Spec PosixExt A Val R} {a : A} :
    WfK _ ((Sys.quietOps cfg).run sp a : M (Option R)) := by
  unfold Sys.quietOps Sys.rawOps; raw_run_wf
/-- A section that only copies in (`OSOps.run` over `Sys.inOps`). -/
theorem wfK_inOpsRun {cfg : SemCfg} {A R : Type} {sp : OS.Spec PosixExt A Val R} {a : A} :
    WfK _ ((Sys.inOps cfg).run sp a : M (Option R)) := by
  unfold Sys.inOps Sys.rawOps; raw_run_wf
/-- What a section's run gives (`Sys.retOf`). -/
theorem wfK_retOf {x : Option (OS.Linux.Next (OS.Linux.Call Val))} :
    WfK _ (Sys.retOf x : M Sys.Ret) := by
  unfold Sys.retOf; wf_walk
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_rawOpsRun)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_quietOpsRun)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_inOpsRun)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_retOf)

/-- The three sections of a call at the raw entry (`Sys.rawSection`, `Sys.quietSection`,
`Sys.inSection`). -/
theorem wfK_rawSection {cfg : SemCfg} {c : OS.Linux.Call Val} :
    WfK _ (Sys.rawSection cfg c : M Sys.Ret) := by
  unfold Sys.rawSection; wf_walk
theorem wfK_quietSection {cfg : SemCfg} {c : OS.Linux.Call Val} :
    WfK _ (Sys.quietSection cfg c : M Sys.Ret) := by
  unfold Sys.quietSection; wf_walk
theorem wfK_inSection {cfg : SemCfg} {c : OS.Linux.Call Val} :
    WfK _ (Sys.inSection cfg c : M Sys.Ret) := by
  unfold Sys.inSection; wf_walk
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_rawSection)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_quietSection)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_inSection)

/-- The sections that copy nothing (`Sys.rawQuiet`), by induction on the fuel. -/
theorem wfK_rawQuiet {cfg : SemCfg} : ∀ k c, WfK _ (Sys.rawQuiet cfg k c : M Sys.Ret)
  | 0, _ => by rw [Sys.rawQuiet]; wf_walk
  | k + 1, _ => by
    have ih := wfK_rawQuiet (cfg := cfg) k
    rw [Sys.rawQuiet]; wf_walk
    all_goals with_reducible exact ih _
/-- A call's sections from its first copying phase (`Sys.rawCopying`). -/
theorem wfK_rawCopying {cfg : SemCfg} {c : OS.Linux.Call Val} :
    WfK _ (Sys.rawCopying cfg c : M Sys.Ret) := by
  have hQ := wfK_rawQuiet (w := w) (cfg := cfg) Sys.rawFuel
  unfold Sys.rawCopying; wf_walk
  all_goals with_reducible exact hQ _
/-- **A system call through the raw entry, whole in this step, keeps the memory well formed**
(`Sys.raw`): the decoding, the start, then every section (`Sys.rawWhole`). -/
theorem wfK_sysRaw {cfg : SemCfg} {mem : Bool} {num : Val} {args : List Val} :
    WfK _ (Sys.raw cfg mem num args : M Sys.Ret) := by
  have hQ := wfK_rawQuiet (w := w) (cfg := cfg) Sys.rawFuel
  unfold Sys.raw Sys.rawWhole
  repeat' (first
    | with_reducible exact wfK_rawDecode
    | with_reducible exact wfK_rawCopying
    | with_reducible exact hQ _
    | wf_struct
    | wf_leaf)
macro_rules | `(tactic| wf_leaf) => `(tactic| with_reducible exact wfK_sysRaw)
/-- **A raw call that goes on in a later step** (`Sys.rawResume`): one section. -/
theorem wfK_rawResume {cfg : SemCfg} {c : OS.Linux.Call Val} :
    WfK _ (Sys.rawResume cfg c : M Sys.Ret) := by
  unfold Sys.rawResume; wf_walk

section Shapes
variable {fty : FnTy} {cfg : SemCfg} {a b c d e : Val} {rest : List Val}

theorem wfK_intrinsicExec_0 (i : Intrinsic) : WfK Val (Intrinsic.exec i [] fty cfg) := by
  cases i <;> intr_wf_body
theorem wfK_intrinsicExec_1 (i : Intrinsic) : WfK Val (Intrinsic.exec i [a] fty cfg) := by
  cases i <;> intr_wf_body
/-- The `fminmax` family, a costly two-argument case of `wfK_intrinsicExec_2`. -/
theorem wfK_intrinsicExec_fminmax {k : FMinMax} :
    WfK Val (Intrinsic.exec (.fminmax k) [a, b] fty cfg) := by
  intr_wf_body
/-- The six `with.overflow` intrinsics (`OvfIntr.ofIntrinsic`), the costliest two-argument cases
of `wfK_intrinsicExec_2`. -/
theorem wfK_intrinsicExec_ovf : ∀ i : Intrinsic, (OvfIntr.ofIntrinsic i).isSome →
    WfK Val (Intrinsic.exec i [a, b] fty cfg) := by
  intro i h
  cases i <;> first | exact absurd h (by decide) | intr_wf_body
/-- The other two-argument cases that do more than one step (`llvm.load.relative`, the three-way
comparisons, `llvm.ptrmask`, the saturating and the minimum and maximum intrinsics), so that
`wfK_intrinsicExec_2` keeps the cheap ones. -/
theorem wfK_intrinsicExec_2b : ∀ i : Intrinsic, i ∈ [.loadRelative, .ucmp, .scmp, .ptrmask,
    .saddSat, .uaddSat, .ssubSat, .usubSat, .ushlSat, .sshlSat, .umin, .umax, .smin, .smax] →
    WfK Val (Intrinsic.exec i [a, b] fty cfg) := by
  intro i h
  cases i <;> first | exact absurd h (by decide) | intr_wf_body
theorem wfK_intrinsicExec_2 (i : Intrinsic) : WfK Val (Intrinsic.exec i [a, b] fty cfg) := by
  cases i <;> first
    | with_reducible exact wfK_intrinsicExec_fminmax
    | exact wfK_intrinsicExec_ovf _ rfl
    | exact wfK_intrinsicExec_2b _ (by decide)
    | intr_wf_body
theorem wfK_intrinsicExec_3 (i : Intrinsic) :
    WfK Val (Intrinsic.exec i [a, b, c] fty cfg) := by
  cases i <;> intr_wf_body
theorem wfK_intrinsicExec_memcpy : WfK Val (Intrinsic.exec .memcpy [a, b, c, d] fty cfg) := by
  intr_wf_copy
theorem wfK_intrinsicExec_memcpyInline :
    WfK Val (Intrinsic.exec .memcpyInline [a, b, c, d] fty cfg) := by
  intr_wf_copy
theorem wfK_intrinsicExec_memmove :
    WfK Val (Intrinsic.exec .memmove [a, b, c, d] fty cfg) := by
  intr_wf_copy
theorem wfK_intrinsicExec_memset : WfK Val (Intrinsic.exec .memset [a, b, c, d] fty cfg) := by
  intr_wf_body
theorem wfK_intrinsicExec_4 (i : Intrinsic) :
    WfK Val (Intrinsic.exec i [a, b, c, d] fty cfg) := by
  cases i <;> first
    | with_reducible exact wfK_intrinsicExec_memcpy
    | with_reducible exact wfK_intrinsicExec_memcpyInline
    | with_reducible exact wfK_intrinsicExec_memmove
    | with_reducible exact wfK_intrinsicExec_memset
    | intr_wf_body
theorem wfK_intrinsicExec_5 (i : Intrinsic) :
    WfK Val (Intrinsic.exec i (a :: b :: c :: d :: e :: rest) fty cfg) := by
  cases i <;> intr_wf_body

end Shapes

/-- **Every intrinsic keeps `Mem.Wf`** (`Intrinsic.exec`): a copy's mask and its source's post-read
poison land inside their blocks (`kt_copyWrite`), `lifetime`, `memset`, `stacksave` and `stackrestore`
keep it, as a system call's copies out do (`wfK_sysRaw`), every other intrinsic keeps the view. -/
theorem wfK_intrinsicExec (i : Intrinsic) (args : List Val) (fty : FnTy)
    (cfg : SemCfg) : WfK Val (Intrinsic.exec i args fty cfg) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
  · exact wfK_intrinsicExec_0 i
  · exact wfK_intrinsicExec_1 i
  · exact wfK_intrinsicExec_2 i
  · exact wfK_intrinsicExec_3 i
  · exact wfK_intrinsicExec_4 i
  · exact wfK_intrinsicExec_5 i
end

end LLVM2Lean.IR.CallKept
