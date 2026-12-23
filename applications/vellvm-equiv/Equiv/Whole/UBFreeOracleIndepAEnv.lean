import Equiv.Whole.UBFreeOracleIndepAFrame

/-!
# `InvOwn4` across environment frames, and (b)

It is stated over `UBFreeOracleIndepARoute`'s `InvOwn4` and
`UBFreeOracleIndepAFrame`'s helpers (`MemKeeps`, `Transfer`), and defines no invariant of its own.

**(b)** `noDangling4_of_inv : InvOwn4 x → NoDangling4 x`: `VOwned`'s first half
is `VLive`, and `InvOwn4`'s memory conjunct makes every fragment byte `BLive`.

**Environment frames** (`envStep`, `Sem/Env.lean:105`; `EnvFrame.resume`, `Sem/Callback.lean:2199`)
push and pop no memory frame (`fnCount_env`), so every one of their steps is a `MemKeeps` memory
change plus a change of what the frame holds:
* memory: `memKeeps_malloc` (one block appended), `memKeeps_free` (a block becomes `.freed`, not
  dead), `memKeeps_escapeVal` (`resume`'s `escapeVal`), `memKeeps_setLive` / `memKeeps_escape`;
  output calls write no byte of `Mem` (the `MemKeeps` premise is then `memKeeps_refl`);
* results: `vOwned_malloc` (a fresh heap block, or null, owned by no frame: premises `hW` from
  `Mem.Wf.owned`, `frameBlk_lt_of_wf`, and null's `vOwned_null`), `vOwned_int`, `vOwned_unit`;
* steps, one lemma per machine transition of an environment frame, each of the form
  `InvOwn4 x → (memory MemKeeps, holdings shrink or are owned) → InvOwn4 x'`:
  `invOwn4_envRet` (a built-in returns `.ret v`), `invOwn4_exitRet` (exit processing ends with the
  entry function's held result), `invOwn4_envSelf` (`started`, `.hang`, `beginExit`),
  `invOwn4_envCall` (an exit handler is called; not reached in F4), `invOwn4_envResume`
  (`resume`'s `.ret` arm: the start frame holds the result, `exit := some (.ret v)`),
  `invOwn4_envUnwind` (an exception passes the start frame; not reached in F4).

Which built-in returns which value, and that its memory change is one of the above, is the
assembly's case split.
-/

namespace Equiv.Whole.UBFreeOracleIndepAEnv

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
  Equiv.Whole.UBFreeOracleIndepAFrame

set_option autoImplicit false

/-! ## (b) The invariant gives `NoDangling4` -/

theorem fLive_of_fOwned {mm : Mem} {d : Nat} {f : CallFrame} (h : FOwned mm d f) : FLive mm f := by
  cases f with
  | fn fr => exact ⟨fun v hv => (h.1 v hv).1, fun v hv => (h.2 v hv).1⟩
  | env e => exact ⟨fun v hv => (h.1 v hv).1, fun v hv => (h.2 v hv).1⟩

theorem fLive_of_stOwned {mm : Mem} {st : List CallFrame} (h : StOwned mm st) :
    ∀ fr ∈ st, FLive mm fr := by
  induction st with
  | nil => intro _ hf; cases hf
  | cons f st ih =>
    intro fr hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact fLive_of_fOwned h.1
    · exact ih h.2 fr hf

/-- **(b) `noDangling4_of_inv`**: the inductive invariant implies the
statement's `NoDangling4`. Every held value is `VOwned`, whose first half is `VLive`; every
fragment byte of memory is `BLive` by the memory conjunct, and every other byte is `BLive`
trivially. -/
theorem noDangling4_of_inv {x : MCfg} (h : InvOwn4 x) : NoDangling4 x := by
  obtain ⟨c, s⟩ := x
  obtain ⟨hM, h2⟩ := h
  refine ⟨?_, fun b o => ?_⟩
  · cases c with
    | call c st =>
      obtain ⟨-, ha, hS⟩ := h2
      exact ⟨fun v hv => (ha v hv).1, fLive_of_stOwned hS⟩
    | exec fr st =>
      obtain ⟨-, hS⟩ := h2
      exact ⟨fLive_of_fOwned hS.1, fLive_of_stOwned hS.2⟩
    | ret r st =>
      obtain ⟨-, hr, hS⟩ := h2
      refine ⟨?_, fLive_of_stOwned hS⟩
      cases r with
      | ret v => exact (hr v (.inl rfl)).1
      | unwind v => exact (hr v (.inr rfl)).1
  · show BLive s.mem (s.mem.byteAt b o)
    cases hb : s.mem.byteAt b o with
    | frag q i as => exact (hM b o q i as hb).1
    | _ => trivial

/-! ## The environment's memory changes -/

/-- `Mem.escape` (a record update keeping the lifecycle state). -/
theorem memKeeps_escape (mm : Mem) (b : BlockId) : MemKeeps mm (mm.escape b) := by
  unfold Mem.escape
  exact memKeeps_modifyMeta mm b _ fun _ => rfl

theorem memKeeps_foldl_escape (bs : List BlockId) :
    ∀ mm : Mem, MemKeeps mm (bs.foldl Mem.escape mm) := by
  induction bs with
  | nil => intro mm; exact memKeeps_refl mm
  | cons b bs ih => intro mm; exact (memKeeps_escape mm b).trans (ih _)

/-- `Mem.escapeVal` (`EnvFrame.resume`'s write of a callback's result into the environment). -/
theorem memKeeps_escapeVal (mm : Mem) (v : Val) : MemKeeps mm (mm.escapeVal v) :=
  memKeeps_foldl_escape _ mm

/-- Setting a block's lifecycle state to anything but `dead` (`free`'s `.freed`). -/
theorem memKeeps_setLive (mm : Mem) (b : BlockId) {l : Live} (hl : l ≠ .dead) :
    MemKeeps mm (mm.setLive b l) := by
  refine ⟨Mem.frames_modifyMeta _ _ _, fun b' ⟨k, hk, hk'⟩ => ?_, fun b' o => ?_⟩
  · by_cases hb : b = b'
    · subst hb
      exact ⟨{ k with live := l },
        by simp only [Mem.setLive]; rw [Mem.meta?_modifyMeta]; simp [hk], hl⟩
    · exact ⟨k, by simp only [Mem.setLive]; rw [Mem.meta?_modifyMeta]; simp [hb, hk], hk'⟩
  · simp only [Mem.setLive, Mem.byteAt, Mem.contents_modifyMeta]

/-- **`free`** (`Mem.free`): a no-op, or the block becomes `.freed`, which is not dead. -/
theorem memKeeps_free {mm mm' : Mem} {fam : Fam} {p : PPtr} (h : mm.free fam p = .ok mm') :
    MemKeeps mm mm' := by
  unfold Mem.free at h
  repeat' (split at h)
  all_goals first
    | (cases h; exact memKeeps_refl _)
    | (cases h; exact memKeeps_setLive _ _ (by decide))
    | cases h

/-- **`malloc`** (`Mem.malloc`): null and no change, or one block appended, with frames and bytes
unchanged. -/
theorem memKeeps_malloc {mm mm' : Mem} {fam : Fam} {size align c : Nat} {sc : Bool} {p : Ptr}
    (h : mm.malloc fam size align sc c = .ok (p, mm')) : MemKeeps mm mm' := by
  unfold Mem.malloc at h
  split at h
  · cases h; exact memKeeps_refl _
  · obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok h
    refine ⟨rfl, fun b hb => ?_, fun b o => rfl⟩
    have hne : b ≠ mm.blocks.size := Nat.ne_of_lt (blkLive_lt hb)
    obtain ⟨k, hk, hl⟩ := hb
    exact ⟨k, by simp only [Mem.meta?] at hk ⊢; rw [Array.getElem?_push]; simp [hne, hk], hl⟩

/-- **`malloc`'s result is owned at every depth**: a fresh heap block, which no memory frame owns
since every frame-owned block already exists (`hW`, from `Mem.Wf.owned`), or null, owned by no frame
(`h0`). -/
theorem vOwned_malloc {mm mm' : Mem} {fam : Fam} {size align c : Nat} {sc : Bool} {p : Ptr}
    (h : mm.malloc fam size align sc c = .ok (p, mm'))
    (hW : ∀ fr ∈ mm.frames, ∀ b ∈ fr.blks, b < mm.blocks.size)
    (h0 : VOwned mm 0 (.ptr (.val Ptr.null))) (d : Nat) : VOwned mm' d (.ptr (.val p)) := by
  by_cases hp : p = Ptr.null
  · subst hp
    exact vOwned_transfer (vOwned_mono (Nat.zero_le d) h0) (transfer_keeps (memKeeps_malloc h) d)
  · obtain ⟨rfl, -, ⟨a, ha⟩, -, hf, -⟩ := Mem.malloc_fresh h hp
    refine ⟨.ptr _ ⟨_, ha, by simp⟩, fun q hq i fr h1 h2 => ?_⟩
    cases hq
    rw [hf] at h1
    have := hW fr (List.mem_reverse.1 (List.mem_of_getElem? h1)) _ h2
    exact absurd this (Nat.lt_irrefl _)

/-- `vOwned_malloc`'s `hW` from the memory invariant (`Mem.Wf.owned`: a frame-owned block
exists). -/
theorem frameBlk_lt_of_wf {mm : Mem} (hW : mm.Wf) :
    ∀ fr ∈ mm.frames, ∀ b ∈ fr.blks, b < mm.blocks.size := fun fr hf b hb => by
  obtain ⟨k, hk, -⟩ := hW.owned fr hf b hb
  exact Mem.meta?_lt hk

/-- `vOwned_malloc`'s `h0` from the memory invariant: null's block 0 is not dead and not a stack
block, so no frame owns it (`Mem.Wf.owned`). -/
theorem vOwned_null {mm : Mem} (hW : mm.Wf) {k : BlockMeta} (hk : mm.meta? Ptr.null.blk = some k)
    (hl : k.live ≠ .dead) (hs : k.kind ≠ .stack) (d : Nat) :
    VOwned mm d (.ptr (.val Ptr.null)) := by
  refine ⟨.ptr _ ⟨k, hk, hl⟩, fun q hq i fr h1 h2 => ?_⟩
  cases hq
  obtain ⟨k', hk', hs', -⟩ := hW.owned fr (List.mem_reverse.1 (List.mem_of_getElem? h1)) _ h2
  rw [hk] at hk'; cases hk'
  exact absurd hs' hs

/-- A built-in's integer result (`puts`, `putchar`) is owned at every depth. -/
theorem vOwned_int (mm : Mem) (d w : Nat) (x : PVal w) : VOwned mm d (.int w x) :=
  vOwned_of_noLeaf (.int w x) fun q hq => by cases hq

/-- A `void` result (`free`) is owned at every depth. -/
theorem vOwned_unit (mm : Mem) (d : Nat) : VOwned mm d .unit :=
  vOwned_of_noLeaf .unit fun q hq => by cases hq

/-! ## The environment-frame steps of the machine -/

/-- **An environment frame returns** (`envStep`'s built-in `.ret v` arm, `.inr (.inl (.ret v))`;
`exitStep`'s `[], .ret v` arm): no memory frame is popped, the result is owned at the depth it
returns to. The memory change is any `MemKeeps` (`malloc`, `free`, an output call, `escapeVal`). -/
theorem invOwn4_envRet {e : EnvFrame} {st : List CallFrame} {s s' : St} {v : Val}
    (h : InvOwn4 (.exec (.env e) st, s)) (hk : MemKeeps s.mem s'.mem)
    (hv : VOwned s'.mem (fnCount st) v) : InvOwn4 (.ret (.ret v) st, s') := by
  obtain ⟨hM, hl, -, hS⟩ := h
  have hT := transfer_keeps hk
  refine ⟨memFragOk_keeps hM hk, by rw [hk.frames]; exact hl, fun w hw => ?_,
    stOwned_transfer hS fun d _ => hT d⟩
  rcases hw with hw | hw
  · cases hw; exact hv
  · cases hw

/-- **Exit processing returns the entry function's result** (`exitStep`, no handler left,
`how = .ret v`): the result was held by the frame. -/
theorem invOwn4_exitRet {e : EnvFrame} {st : List CallFrame} {s s' : St} {v : Val}
    (h : InvOwn4 (.exec (.env e) st, s)) (hk : MemKeeps s.mem s'.mem)
    (hx : e.exit = some (.ret v)) : InvOwn4 (.ret (.ret v) st, s') := by
  have hv : VOwned s.mem (fnCount st) v := h.2.2.1.2 v hx
  exact invOwn4_envRet h hk (vOwned_transfer hv (transfer_keeps hk _))

/-- **An environment frame steps to itself** (`started`; `.hang`'s `started := true`;
`beginExit`'s `exit := some how` with `how` not a `.ret`): it holds no new value. -/
theorem invOwn4_envSelf {e e' : EnvFrame} {st : List CallFrame} {s s' : St}
    (h : InvOwn4 (.exec (.env e) st, s)) (hk : MemKeeps s.mem s'.mem)
    (hargs : ∀ v ∈ e'.args, v ∈ e.args)
    (hex : ∀ v, e'.exit = some (.ret v) → e.exit = some (.ret v)) :
    InvOwn4 (.exec (.env e') st, s') := by
  obtain ⟨hM, hl, ⟨ha, hx⟩, hS⟩ := h
  have hT := transfer_keeps hk
  exact ⟨memFragOk_keeps hM hk, by rw [hk.frames]; exact hl,
    ⟨fun v hv => vOwned_transfer (ha v (hargs v hv)) (hT _),
      fun v hv => vOwned_transfer (hx v (hex v hv)) (hT _)⟩,
    stOwned_transfer hS fun d _ => hT d⟩

/-- **An environment frame calls out** (`exitStep`'s handler arm: `.call {code, args := [obj]}`
with the frame suspended): the call's arguments are owned at the frame's depth. Not reached in F4
(no exit handler). -/
theorem invOwn4_envCall {e e' : EnvFrame} {st : List CallFrame} {s s' : St} {c : CallTarget}
    (h : InvOwn4 (.exec (.env e) st, s)) (hk : MemKeeps s.mem s'.mem)
    (hca : ∀ v ∈ c.args, VOwned s.mem (fnCount st) v)
    (hargs : ∀ v ∈ e'.args, v ∈ e.args)
    (hex : ∀ v, e'.exit = some (.ret v) → e.exit = some (.ret v)) :
    InvOwn4 (.call c (.env e' :: st), s') := by
  obtain ⟨hM, hl, ⟨ha, hx⟩, hS⟩ := h
  have hT := transfer_keeps hk
  exact ⟨memFragOk_keeps hM hk, by rw [hk.frames]; exact hl,
    fun v hv => vOwned_transfer (hca v hv) (hT _),
    ⟨⟨fun v hv => vOwned_transfer (ha v (hargs v hv)) (hT _),
      fun v hv => vOwned_transfer (hx v (hex v hv)) (hT _)⟩,
      stOwned_transfer hS fun d _ => hT d⟩⟩

/-- **A result resumes an environment frame** (`EnvFrame.resume`'s `.ret v` arm): the start frame
(`exit = some .main`) now holds `v` (`exit := some (.ret v)`); a frame in exit processing is
unchanged; any other frame is unchanged after `escapeVal v` (`memKeeps_escapeVal`). -/
theorem invOwn4_envResume {e e' : EnvFrame} {st : List CallFrame} {s s' : St} {v : Val}
    (h : InvOwn4 (.ret (.ret v) (.env e :: st), s)) (hk : MemKeeps s.mem s'.mem)
    (hargs : ∀ u ∈ e'.args, u ∈ e.args)
    (hex : ∀ w, e'.exit = some (.ret w) → w = v ∨ e.exit = some (.ret w)) :
    InvOwn4 (.exec (.env e') st, s') := by
  obtain ⟨hM, hl, hv, ⟨ha, hx⟩, hS⟩ := h
  have hT := transfer_keeps hk
  refine ⟨memFragOk_keeps hM hk, by rw [hk.frames]; exact hl,
    ⟨fun u hu => vOwned_transfer (ha u (hargs u hu)) (hT _), fun w hw => ?_⟩,
    stOwned_transfer hS fun d _ => hT d⟩
  rcases hex w hw with rfl | hw'
  · exact vOwned_transfer (hv w (.inl rfl)) (hT _)
  · exact vOwned_transfer (hx w hw') (hT _)

/-- **An exception passes the start frame** (`EnvFrame.resume`'s `.unwind` arm at
`exit = some .main`: `.inr (.unwind p)`). Not reached in F4 (no unwinding). -/
theorem invOwn4_envUnwind {e : EnvFrame} {st : List CallFrame} {s : St} {p : Val}
    (h : InvOwn4 (.ret (.unwind p) (.env e :: st), s)) : InvOwn4 (.ret (.unwind p) st, s) := by
  obtain ⟨hM, hl, hv, -, hS⟩ := h
  exact ⟨hM, hl, hv, hS⟩


end Equiv.Whole.UBFreeOracleIndepAEnv
