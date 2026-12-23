import Equiv.Whole.UBFreeOracleIndepARoute

/-!
# `InvOwn4` across the frame steps

The invariant is `InvOwn4` (`UBFreeOracleIndepARoute.lean`); this file
defines no second form of it. It proves that `InvOwn4` survives the machine transitions that push,
pop or grow a memory frame, which are the frame cases of `invOwn4_stmt`'s `ReachL` induction:

| machine step | `LLVM2Lean` source | lemma |
|---|---|---|
| a call enters a definition (`initFn`: `pushFrameB` = `pushFrame` then `charge`) | `Sem/Frame.lean:1408`, `:1420` | `invOwn4_enterFn` |
| a call enters a declaration (an environment frame, no memory frame) | `Sem/Frame.lean:1455` | `invOwn4_enterEnv` |
| `alloca` (`allocaStep`: `charge` then `Mem.alloca`, not dead) | `Sem/Step.lean:962`, `Mem.lean:1497` | `invOwn4_alloca` |
| a frame suspends at a call (`fnStep`'s call branch; `tail`: `hideFrame`) | `Sem/Step.lean:1229-1240`, `:832` | `invOwn4_callOut` |
| `ret`/`resume` leaves the frame (`leave`: `popFrame`) | `Sem/Step.lean:1202`, `Mem.lean:1513` | `invOwn4_leave` |
| a result resumes the suspended caller (`fnResume`, `.ret`) | `Sem/Step.lean:1334` | `invOwn4_resume` |
| an unwind leaves a caller with no pad (`fnResume`, `.unwind`: `popFrame`) | `Sem/Step.lean:1347-1359` | `invOwn4_unwindPop` |

Every other memory change these steps make (the stack charge and its release, `setFrameHidden`
and the other flag updates of `hideFrame`, any change of `St` outside `mem`) keeps the frames, the
bytes and every non-dead block (`MemKeeps`), and `invOwn4_keeps` carries the invariant across it.

Each lemma takes the step's memory operation and the new frame's values as hypotheses, so the
assembly (`invOwn4_of_reach`) composes them along `machineT`'s run. What the
hypotheses ask of the values:

* a call's callee environment: owned at the caller's depth (`initFn` binds the call's arguments,
  checked at empty attributes in F4);
* a frame's result (`leave`): owned at the depth it returns to. That is (R): a defined F4 function's
  result is `tyL2` or `void` and holds no pointer leaf (`vOwned_of_noLeaf`);
* a resumed caller's new value: owned at the caller's depth whenever the callee's result is.

-/

namespace Equiv.Whole.UBFreeOracleIndepAFrame

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute

set_option autoImplicit false

/-! ## Blocks, frames and memory changes -/

/-- Block `b` of `mm` exists and is not dead: `VLive`'s condition on a pointer leaf. -/
def BlkLive (mm : Mem) (b : BlockId) : Prop := ∃ k, mm.meta? b = some k ∧ k.live ≠ .dead

/-- Memory frame `i` (from the bottom, `mm.frames.reverse`) owns block `b`: `VOwned`'s
ownership. -/
def FrameOwns (mm : Mem) (i : Nat) (b : BlockId) : Prop :=
  ∃ fr, mm.frames.reverse[i]? = some fr ∧ b ∈ fr.blks

/-- `InvOwn4`'s memory conjunct: every fragment byte points into a non-dead block that no memory
frame owns. -/
def MemFragOk (mm : Mem) : Prop :=
  ∀ b o q i as, mm.byteAt b o = .frag q i as →
    BLive mm (.frag q i as) ∧ ∀ fr ∈ mm.frames, q.blk ∉ fr.blks

/-- **A memory change that touches no frame, no byte, and kills no block**: the stack charge and
its release, `setFrameHidden`, `hideByval`, `markNoModRef`. -/
structure MemKeeps (mm mm' : Mem) : Prop where
  frames : mm'.frames = mm.frames
  live : ∀ b, BlkLive mm b → BlkLive mm' b
  bytes : ∀ b o, mm'.byteAt b o = mm.byteAt b o

/-! ## `MemKeeps` instances -/

theorem memKeeps_refl (mm : Mem) : MemKeeps mm mm :=
  ⟨rfl, fun _ h => h, fun _ _ => rfl⟩

theorem MemKeeps.trans {m1 m2 m3 : Mem} (h1 : MemKeeps m1 m2) (h2 : MemKeeps m2 m3) :
    MemKeeps m1 m3 :=
  ⟨h2.frames.trans h1.frames, fun b h => h2.live b (h1.live b h),
    fun b o => (h2.bytes b o).trans (h1.bytes b o)⟩

/-- A record update that keeps the lifecycle state (`hideOne`, `setHidden`, `setNoModRef`). -/
theorem memKeeps_modifyMeta (mm : Mem) (b : BlockId) (f : BlockMeta → BlockMeta)
    (hf : ∀ k, (f k).live = k.live) : MemKeeps mm (mm.modifyMeta b f) := by
  refine ⟨Mem.frames_modifyMeta mm b f, fun b' ⟨k, hk, hl⟩ => ?_, fun b' o => ?_⟩
  · by_cases hb : b = b'
    · subst hb; exact ⟨f k, by rw [Mem.meta?_modifyMeta]; simp [hk], by rw [hf]; exact hl⟩
    · exact ⟨k, by rw [Mem.meta?_modifyMeta]; simp [hb, hk], hl⟩
  · simp only [Mem.byteAt, Mem.contents_modifyMeta]

/-- `Mem.setFrameHidden` (the memory half of a `tail` call's `hideFrame`). -/
theorem memKeeps_setFrameHidden (mm : Mem) (h : Bool) : MemKeeps mm (mm.setFrameHidden h) := by
  rw [MemInst.setFrameHidden_eq]
  split
  · exact memKeeps_refl mm
  · rename_i fr _ _
    obtain ⟨hc, hfr, -, -⟩ := MemInst.hideAll_rest fr.blks h mm
    refine ⟨hfr, fun b ⟨k, hk, hl⟩ => ?_, fun b o => ?_⟩
    · refine ⟨if b ∈ fr.blks then MemInst.hideOne h k else k,
        by rw [MemInst.meta?_hideAll, hk]; rfl, ?_⟩
      split <;> exact hl
    · simp only [Mem.byteAt, hc]

/-- A stack charge that succeeds (`Mem.charge`, the second half of `pushFrameB`, and `alloca`'s). -/
theorem memKeeps_charge {B : Option Nat} {n : Nat} {mm mm' : Mem} (h : mm.charge B n = .ok mm') :
    MemKeeps mm mm' := by
  obtain rfl := MemInst.charge_ok h
  exact ⟨rfl, fun _ h => h, fun _ _ => rfl⟩

/-- Giving back stack bytes (`Mem.uncharge`, `releaseCopies`). -/
theorem memKeeps_uncharge {n : Nat} {mm mm' : Mem} (h : mm.uncharge n = .ok mm') :
    MemKeeps mm mm' := by
  cases h
  exact ⟨rfl, fun _ h => h, fun _ _ => rfl⟩

/-! ## Values -/

/-- `VOwned` is monotone in the depth. -/
theorem vOwned_mono {mm : Mem} {d d' : Nat} {v : Val} (hd : d ≤ d') (h : VOwned mm d v) :
    VOwned mm d' v :=
  ⟨h.1, fun q hq i fr h1 h2 => Nat.lt_of_lt_of_le (h.2 q hq i fr h1 h2) hd⟩

/-- A live value with no pointer leaf is owned at every depth: (R) for a `tyL2` or `void`
result. -/
theorem vOwned_of_noLeaf {mm : Mem} {d : Nat} {v : Val} (h : VLive mm v)
    (hn : ∀ q, ¬ VPtrLeaf q v) : VOwned mm d v :=
  ⟨h, fun q hq => absurd hq (hn q)⟩

/-- The block of a live value's pointer leaf is live. -/
theorem blkLive_of_leaf {mm : Mem} {v : Val} {q : Ptr} (h : VLive mm v) (hq : VPtrLeaf q v) :
    BlkLive mm q.blk := by
  induction hq with
  | ptr => cases h with | ptr _ hl => exact hl
  | byte bs i as hb => cases h with | byte _ hall => exact hall _ hb
  | vec vs v hv _ ih => cases h with | vec _ hall => exact ih (hall v hv)
  | agg vs v hv _ ih => cases h with | agg _ hall => exact ih (hall v hv)

/-! ## Transport of ownership across a memory change -/

/-- **Ownership transfer at depth `d`**: every non-dead block owned (if at all) below `d` in `mm`
stays non-dead and owned below `d` in `mm'`. -/
def Transfer (mm mm' : Mem) (d : Nat) : Prop :=
  ∀ b, BlkLive mm b → (∀ i, FrameOwns mm i b → i < d) →
    BlkLive mm' b ∧ ∀ i, FrameOwns mm' i b → i < d

theorem vLive_transfer {mm mm' : Mem} {P : BlockId → Prop}
    (hT : ∀ b, BlkLive mm b → P b → BlkLive mm' b) {v : Val} (h : VLive mm v)
    (hP : ∀ q, VPtrLeaf q v → P q.blk) : VLive mm' v := by
  induction h with
  | int w x => exact .int w x
  | ptr q hl => exact .ptr q (hT _ hl (hP q .ptr))
  | poison => exact .poison
  | byte bs hall =>
    refine .byte bs fun b hb => ?_
    cases b with
    | frag q i as => exact hT _ (hall _ hb) (hP q (.byte bs i as hb))
    | _ => trivial
  | vec vs _ ih => exact .vec vs fun v hv => ih v hv fun q hq => hP q (.vec vs v hv hq)
  | agg vs _ ih => exact .agg vs fun v hv => ih v hv fun q hq => hP q (.agg vs v hv hq)
  | unit => exact .unit

theorem vOwned_transfer {mm mm' : Mem} {d : Nat} {v : Val} (h : VOwned mm d v)
    (hT : Transfer mm mm' d) : VOwned mm' d v := by
  have hP : ∀ q, VPtrLeaf q v → BlkLive mm q.blk ∧ ∀ i, FrameOwns mm i q.blk → i < d :=
    fun q hq => ⟨blkLive_of_leaf h.1 hq, fun i ⟨fr, h1, h2⟩ => h.2 q hq i fr h1 h2⟩
  refine ⟨vLive_transfer (P := fun b => BlkLive mm b ∧ ∀ i, FrameOwns mm i b → i < d)
    (fun b hb hp => (hT b hb hp.2).1) h.1 hP, fun q hq i fr h1 h2 => ?_⟩
  exact (hT q.blk (hP q hq).1 (hP q hq).2).2 i ⟨fr, h1, h2⟩

theorem fOwned_transfer {mm mm' : Mem} {d : Nat} {f : CallFrame} (h : FOwned mm d f)
    (hT : Transfer mm mm' d) : FOwned mm' d f := by
  cases f with
  | fn fr => exact ⟨fun v hv => vOwned_transfer (h.1 v hv) hT,
      fun v hv => vOwned_transfer (h.2 v hv) hT⟩
  | env e => exact ⟨fun v hv => vOwned_transfer (h.1 v hv) hT,
      fun v hv => vOwned_transfer (h.2 v hv) hT⟩

theorem fnCount_le_cons (f : CallFrame) (st : List CallFrame) : fnCount st ≤ fnCount (f :: st) := by
  cases f <;> simp [fnCount]

theorem stOwned_transfer {mm mm' : Mem} {st : List CallFrame} (h : StOwned mm st)
    (hT : ∀ d, d ≤ fnCount st → Transfer mm mm' d) : StOwned mm' st := by
  induction st with
  | nil => trivial
  | cons f st ih =>
    exact ⟨fOwned_transfer h.1 (hT _ (Nat.le_refl _)),
      ih h.2 fun d hd => hT d (Nat.le_trans hd (fnCount_le_cons f st))⟩

/-! ## Frames counted from the bottom -/

theorem rev_cons_getElem? {f fr : Frame} {frs : List Frame} {i : Nat}
    (h : (f :: frs).reverse[i]? = some fr) :
    (i < frs.length ∧ frs.reverse[i]? = some fr) ∨ (i = frs.length ∧ fr = f) := by
  rw [List.reverse_cons] at h
  by_cases hi : i < frs.length
  · left
    rw [List.getElem?_append_left (by simpa using hi)] at h
    exact ⟨hi, h⟩
  · right
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_singleton] at h
    split at h
    · simp at h; exact ⟨by simp at *; omega, h.symm⟩
    · cases h

theorem rev_cons_getElem?_of_lt {f : Frame} {frs : List Frame} {i : Nat} (hi : i < frs.length) :
    (f :: frs).reverse[i]? = frs.reverse[i]? := by
  rw [List.reverse_cons, List.getElem?_append_left (by simpa using hi)]

theorem rev_cons_getElem?_length (f : Frame) (frs : List Frame) :
    (f :: frs).reverse[frs.length]? = some f := by
  rw [List.reverse_cons, List.getElem?_append_right (by simp)]
  simp

theorem lt_of_rev_getElem? {frs : List Frame} {i : Nat} {fr : Frame}
    (h : frs.reverse[i]? = some fr) : i < frs.length := by
  have := (List.getElem?_eq_some_iff.1 h).1
  simpa using this

theorem blkLive_lt {mm : Mem} {b : BlockId} (h : BlkLive mm b) : b < mm.blocks.size := by
  obtain ⟨k, hk, -⟩ := h
  simp only [Mem.meta?] at hk
  exact (Array.getElem?_eq_some_iff.1 hk).1

/-! ## The four memory changes -/

theorem transfer_keeps {mm mm' : Mem} (hk : MemKeeps mm mm') (d : Nat) : Transfer mm mm' d :=
  fun b hb ho => ⟨hk.live b hb, fun i ⟨fr, h1, h2⟩ => ho i ⟨fr, by rw [← hk.frames]; exact h1, h2⟩⟩

theorem transfer_pushFrame (mm : Mem) (d : Nat) : Transfer mm mm.pushFrame d := by
  intro b hb ho
  refine ⟨hb, fun i ⟨fr, h1, h2⟩ => ?_⟩
  rw [Mem.frames_pushFrame] at h1
  rcases rev_cons_getElem? h1 with ⟨_, h1⟩ | ⟨_, rfl⟩
  · exact ho i ⟨fr, h1, h2⟩
  · simp at h2

theorem transfer_alloca {mm mm' : Mem} {size al c : Nat} {sd : Bool} {p : Ptr}
    (ha : mm.alloca size al sd c = .ok (p, mm')) (d : Nat) : Transfer mm mm' d := by
  obtain ⟨fr0, frs, x, hf, -, -, rfl, rfl⟩ := Mem.alloca_eq_ok ha
  intro b hb ho
  have hne : b ≠ mm.blocks.size := Nat.ne_of_lt (blkLive_lt hb)
  refine ⟨?_, fun i ⟨fr, h1, h2⟩ => ?_⟩
  · obtain ⟨k, hk, hl⟩ := hb
    exact ⟨k, by simp only [Mem.meta?] at hk ⊢; rw [Array.getElem?_push]; simp [hne, hk], hl⟩
  · rcases rev_cons_getElem? h1 with ⟨hi, h1⟩ | ⟨rfl, rfl⟩
    · exact ho i ⟨fr, by rw [hf, rev_cons_getElem?_of_lt hi]; exact h1, h2⟩
    · simp only [List.mem_cons] at h2
      rcases h2 with h2 | h2
      · exact absurd h2 hne
      · exact ho frs.length ⟨fr0, by rw [hf]; exact rev_cons_getElem?_length _ _, h2⟩

theorem transfer_popFrame {mm mm' : Mem} (hp : mm.popFrame = .ok mm') {d : Nat}
    (hd : d + 1 ≤ mm.frames.length) : Transfer mm mm' d := by
  obtain ⟨top, frs, hf, hf', -⟩ := Mem.popFrame_eq_ok hp
  have hd' : d ≤ frs.length := by rw [hf] at hd; simp at hd; omega
  intro b hb ho
  have hnot : b ∉ top.blks := fun hm =>
    absurd (ho frs.length ⟨top, by rw [hf]; exact rev_cons_getElem?_length _ _, hm⟩) (by omega)
  refine ⟨?_, fun i ⟨fr, h1, h2⟩ => ?_⟩
  · obtain ⟨k, hk, hl⟩ := hb
    exact ⟨k, by rw [Mem.meta?_popFrame hf hp, hk]; simp [hnot], hl⟩
  · rw [hf'] at h1
    exact ho i ⟨fr, by rw [hf, rev_cons_getElem?_of_lt (lt_of_rev_getElem? h1)]; exact h1, h2⟩

/-! ## The memory conjunct -/

theorem memFragOk_keeps {mm mm' : Mem} (h : MemFragOk mm) (hk : MemKeeps mm mm') :
    MemFragOk mm' := by
  intro b o q i as hb
  rw [hk.bytes] at hb
  obtain ⟨h1, h2⟩ := h b o q i as hb
  exact ⟨hk.live _ h1, by rw [hk.frames]; exact h2⟩

theorem memFragOk_pushFrame {mm : Mem} (h : MemFragOk mm) : MemFragOk mm.pushFrame := by
  intro b o q i as hb
  obtain ⟨h1, h2⟩ := h b o q i as hb
  refine ⟨h1, fun fr hfr => ?_⟩
  rw [Mem.frames_pushFrame] at hfr
  rcases List.mem_cons.1 hfr with rfl | hfr
  · simp
  · exact h2 fr hfr

theorem memFragOk_alloca {mm mm' : Mem} {size al c : Nat} {sd : Bool} {p : Ptr}
    (h : MemFragOk mm) (ha : mm.alloca size al sd c = .ok (p, mm')) : MemFragOk mm' := by
  have hT := transfer_alloca ha 0
  obtain ⟨fr0, frs, x, hf, -, -, rfl, rfl⟩ := Mem.alloca_eq_ok ha
  intro b o q i as hb
  obtain ⟨h1, h2⟩ := h b o q i as hb
  have hne : q.blk ≠ mm.blocks.size := Nat.ne_of_lt (blkLive_lt h1)
  refine ⟨(hT q.blk h1 fun i ⟨fr, h1', h2'⟩ => absurd h2' (h2 fr (by
    have := List.mem_of_getElem? h1'; simpa using this))).1, fun fr hfr => ?_⟩
  rcases List.mem_cons.1 hfr with rfl | hfr
  · simp only [List.mem_cons, not_or]
    exact ⟨hne, h2 fr0 (by rw [hf]; exact List.mem_cons_self ..)⟩
  · exact h2 fr (by rw [hf]; exact List.mem_cons_of_mem _ hfr)

theorem memFragOk_popFrame {mm mm' : Mem} (h : MemFragOk mm) (hp : mm.popFrame = .ok mm') :
    MemFragOk mm' := by
  obtain ⟨top, frs, hf, hf', -, -, hc, -⟩ := Mem.popFrame_eq_ok hp
  intro b o q i as hb
  have hb' : mm.byteAt b o = .frag q i as := by simp only [Mem.byteAt, ← hc]; exact hb
  obtain ⟨⟨k, hk, hl⟩, h2⟩ := h b o q i as hb'
  have hnot : q.blk ∉ top.blks := h2 top (by rw [hf]; exact List.mem_cons_self ..)
  refine ⟨⟨k, by rw [Mem.meta?_popFrame hf hp, hk]; simp [hnot], hl⟩, fun fr hfr => ?_⟩
  rw [hf'] at hfr
  exact h2 fr (by rw [hf]; exact List.mem_cons_of_mem _ hfr)

/-! ## The machine transitions -/

theorem fOwned_mono {mm : Mem} {d d' : Nat} {f : CallFrame} (h : FOwned mm d f) (hd : d ≤ d') :
    FOwned mm d' f := by
  cases f with
  | fn fr => exact ⟨fun v hv => vOwned_mono hd (h.1 v hv), fun v hv => vOwned_mono hd (h.2 v hv)⟩
  | env e => exact ⟨fun v hv => vOwned_mono hd (h.1 v hv), fun v hv => vOwned_mono hd (h.2 v hv)⟩

theorem fnCount_fn (fr : FnFrame) (st : List CallFrame) : fnCount (.fn fr :: st) = fnCount st + 1 :=
  rfl

theorem fnCount_env (e : EnvFrame) (st : List CallFrame) : fnCount (.env e :: st) = fnCount st :=
  rfl

/-- **Any `MemKeeps` change** keeps the invariant at the same machine state. -/
theorem invOwn4_keeps {c : MState CallTarget CallFrame Ret} {s s' : St} (h : InvOwn4 (c, s))
    (hk : MemKeeps s.mem s'.mem) : InvOwn4 (c, s') := by
  have hM : MemFragOk s'.mem := memFragOk_keeps h.1 hk
  have hT := transfer_keeps hk
  refine ⟨hM, ?_⟩
  have h2 := h.2
  cases c with
  | call c st =>
    obtain ⟨hl, ha, hS⟩ := h2
    exact ⟨by rw [hk.frames]; exact hl, fun v hv => vOwned_transfer (ha v hv) (hT _),
      stOwned_transfer hS fun d _ => hT d⟩
  | exec fr st =>
    obtain ⟨hl, hS⟩ := h2
    exact ⟨by rw [hk.frames]; exact hl, stOwned_transfer hS fun d _ => hT d⟩
  | ret r st =>
    obtain ⟨hl, ha, hS⟩ := h2
    exact ⟨by rw [hk.frames]; exact hl, fun v hv => vOwned_transfer (ha v hv) (hT _),
      stOwned_transfer hS fun d _ => hT d⟩

/-- **A call enters a definition** (`initFn`): one empty memory frame is pushed (`Mem.pushFrame`;
its charge is `memKeeps_charge`), and the new frame's registers and pending arguments are owned at
the caller's depth. -/
theorem invOwn4_enterFn {c : CallTarget} {st : List CallFrame} {s s' : St} {fr' : FnFrame}
    (h : InvOwn4 (.call c st, s)) (hm : s'.mem = s.mem.pushFrame)
    (henv : ∀ v ∈ fr'.env.toList, VOwned s.mem (fnCount st) v)
    (hca : ∀ v ∈ fr'.callArgs, VOwned s.mem (fnCount st) v) :
    InvOwn4 (.exec (.fn fr') st, s') := by
  obtain ⟨hM, hl, -, hS⟩ := h
  have hT := transfer_pushFrame s.mem
  refine ⟨by rw [hm]; exact memFragOk_pushFrame hM, ?_, ⟨?_, ?_⟩, ?_⟩
  · show s'.mem.frames.length = fnCount st + 1
    rw [hm, Mem.frames_pushFrame, List.length_cons, hl]
  · show ∀ v ∈ fr'.env.toList, VOwned s'.mem (fnCount st + 1) v
    intro v hv; rw [hm]
    exact vOwned_transfer (vOwned_mono (Nat.le_succ _) (henv v hv)) (hT _)
  · show ∀ v ∈ fr'.callArgs, VOwned s'.mem (fnCount st + 1) v
    intro v hv; rw [hm]
    exact vOwned_transfer (vOwned_mono (Nat.le_succ _) (hca v hv)) (hT _)
  · rw [hm]; exact stOwned_transfer hS fun d _ => hT d

/-- **A call enters a declaration** (`init`'s `.decl` arm): an environment frame holding the
call's arguments, no memory change. -/
theorem invOwn4_enterEnv {c : CallTarget} {st : List CallFrame} {s : St} {e : EnvFrame}
    (h : InvOwn4 (.call c st, s)) (hargs : ∀ v ∈ e.args, v ∈ c.args) (hex : e.exit = none) :
    InvOwn4 (.exec (.env e) st, s) := by
  obtain ⟨hM, hl, ha, hS⟩ := h
  exact ⟨hM, hl, ⟨fun v hv => ha v (hargs v hv), fun v hv => by rw [hex] at hv; cases hv⟩, hS⟩

/-- **`alloca`** (`Mem.alloca`, not dead): a fresh alive block on the top memory frame; the frame
gains a register holding it. -/
theorem invOwn4_alloca {fr fr' : FnFrame} {st : List CallFrame} {s s' : St}
    {size al c : Nat} {p : Ptr}
    (h : InvOwn4 (.exec (.fn fr) st, s)) (ha : s.mem.alloca size al false c = .ok (p, s'.mem))
    (henv : ∀ v ∈ fr'.env.toList, v ∈ fr.env.toList ∨ v = .ptr (.val p))
    (hca : fr'.callArgs = fr.callArgs) :
    InvOwn4 (.exec (.fn fr') st, s') := by
  obtain ⟨hM, hl, ⟨he, hc⟩, hS⟩ := h
  have hT := transfer_alloca ha
  have hM' := memFragOk_alloca hM ha
  have hlen : s'.mem.frames.length = s.mem.frames.length := by
    obtain ⟨fr0, frs, x, hf, -, -, -, hm'⟩ := Mem.alloca_eq_ok ha
    rw [hm', hf]; rfl
  -- the new block: alive, owned (if at all) by a frame below the frame count
  have hp : VOwned s'.mem (fnCount (.fn fr :: st)) (.ptr (.val p)) := by
    obtain ⟨fr0, frs, x, hf, -, -, hpe, hm'⟩ := Mem.alloca_eq_ok ha
    have hk : ∃ k, s'.mem.meta? p.blk = some k ∧ k.live ≠ .dead := by
      rw [hm', hpe]; simp [Mem.meta?]
    refine ⟨.ptr p hk, fun q hq i fr1 h1 _ => ?_⟩
    · cases hq
      have := lt_of_rev_getElem? h1
      rw [hlen, hl] at this; exact this
  refine ⟨hM', by rw [hlen]; exact hl, ⟨fun v hv => ?_, fun v hv => ?_⟩, ?_⟩
  · rcases henv v hv with hv | rfl
    · exact vOwned_transfer (he v hv) (hT _)
    · exact hp
  · rw [hca] at hv; exact vOwned_transfer (hc v hv) (hT _)
  · exact stOwned_transfer hS fun d _ => hT d

/-- **A frame suspends at a call** (`fnStep`'s call branch): the call's arguments are owned at
the caller's depth, the suspended frame keeps its registers and holds the arguments as
`callArgs`; a `tail` call's `hideFrame` is a `MemKeeps`. -/
theorem invOwn4_callOut {fr fr' : FnFrame} {st : List CallFrame} {s s' : St} {tgt : CallTarget}
    (h : InvOwn4 (.exec (.fn fr) st, s)) (hk : MemKeeps s.mem s'.mem)
    (hargs : ∀ v ∈ tgt.args, VOwned s.mem (fnCount (.fn fr :: st)) v)
    (henv : ∀ v ∈ fr'.env.toList, v ∈ fr.env.toList) (hca : fr'.callArgs = tgt.args) :
    InvOwn4 (.call tgt (.fn fr' :: st), s') := by
  obtain ⟨hM, hl, ⟨he, -⟩, hS⟩ := h
  have hT := transfer_keeps hk
  refine ⟨memFragOk_keeps hM hk, by rw [hk.frames]; exact hl,
    fun v hv => vOwned_transfer (hargs v hv) (hT _),
    ⟨fun v hv => vOwned_transfer (he v (henv v hv)) (hT _),
      fun v hv => by rw [hca] at hv; exact vOwned_transfer (hargs v hv) (hT _)⟩,
    stOwned_transfer hS fun d _ => hT d⟩

/-- **A frame leaves** (`leave`: `popFrame`, `Mem.lean:1513`, the only killer): its result is
owned at the depth it returns to, and every block the pop kills is owned by the top memory
frame, which nothing below and no memory byte holds. -/
theorem invOwn4_leave {fr : FnFrame} {st : List CallFrame} {s s' : St} {r : Ret}
    (h : InvOwn4 (.exec (.fn fr) st, s)) (hp : s.mem.popFrame = .ok s'.mem)
    (hr : ∀ v, (r = .ret v ∨ r = .unwind v) → VOwned s.mem (fnCount st) v) :
    InvOwn4 (.ret r st, s') := by
  obtain ⟨hM, hl, -, hS⟩ := h
  have hT : ∀ d, d ≤ fnCount st → Transfer s.mem s'.mem d := fun d hd =>
    transfer_popFrame hp (by rw [hl, fnCount_fn]; omega)
  have hlen : s'.mem.frames.length = fnCount st := by
    obtain ⟨top, frs, hf, hf', -⟩ := Mem.popFrame_eq_ok hp
    rw [hf, fnCount_fn] at hl; rw [hf']; simpa using hl
  exact ⟨memFragOk_popFrame hM hp, hlen,
    fun v hv => vOwned_transfer (hr v hv) (hT _ (Nat.le_refl _)), stOwned_transfer hS hT⟩

/-- **A result resumes the suspended caller** (`fnResume`'s `.ret` arm): the caller gains one
register `w` (the call's checked result), owned at the caller's depth whenever the callee's result
is; its pending arguments are cleared. -/
theorem invOwn4_resume {fr fr' : FnFrame} {st : List CallFrame} {s s' : St} {v w : Val}
    (h : InvOwn4 (.ret (.ret v) (.fn fr :: st), s)) (hk : MemKeeps s.mem s'.mem)
    (hw : VOwned s.mem (fnCount (.fn fr :: st)) v → VOwned s.mem (fnCount (.fn fr :: st)) w)
    (henv : ∀ u ∈ fr'.env.toList, u ∈ fr.env.toList ∨ u = w) (hca : fr'.callArgs = []) :
    InvOwn4 (.exec (.fn fr') st, s') := by
  obtain ⟨hM, hl, hv, ⟨he, -⟩, hS⟩ := h
  have hT := transfer_keeps hk
  have hw' := hw (hv v (.inl rfl))
  refine ⟨memFragOk_keeps hM hk, by rw [hk.frames]; exact hl,
    ⟨fun u hu => ?_, fun u hu => by rw [hca] at hu; cases hu⟩,
    stOwned_transfer hS fun d _ => hT d⟩
  rcases henv u hu with hu | rfl
  · exact vOwned_transfer (he u hu) (hT _)
  · exact vOwned_transfer hw' (hT _)

/-- **An unwind passes a caller with no landing pad** (`fnResume`'s `.unwind` arm with no pad:
`popFrame`): the payload must be owned below the popped frame. Not reached in F4 (no `invoke`,
no unwinding built-in). -/
theorem invOwn4_unwindPop {fr : FnFrame} {st : List CallFrame} {s s' : St} {e : Val}
    (h : InvOwn4 (.ret (.unwind e) (.fn fr :: st), s)) (hp : s.mem.popFrame = .ok s'.mem)
    (he : VOwned s.mem (fnCount st) e) :
    InvOwn4 (.ret (.unwind e) st, s') := by
  obtain ⟨hM, hl, -, -, hS⟩ := h
  have hT : ∀ d, d ≤ fnCount st → Transfer s.mem s'.mem d := fun d hd =>
    transfer_popFrame hp (by rw [hl, fnCount_fn]; omega)
  have hlen : s'.mem.frames.length = fnCount st := by
    obtain ⟨top, frs, hf, hf', -⟩ := Mem.popFrame_eq_ok hp
    rw [hf, fnCount_fn] at hl; rw [hf']; simpa using hl
  refine ⟨memFragOk_popFrame hM hp, hlen, fun v hv => ?_, stOwned_transfer hS hT⟩
  rcases hv with hv | hv
  · cases hv
  · cases hv; exact vOwned_transfer he (hT _ (Nat.le_refl _))

end Equiv.Whole.UBFreeOracleIndepAFrame
