import LLVM2Lean.FrameWrap.Jump

/-!
# The records layer: jumps through buffers, compiled to `JumpHooks`

Jumps through a buffer share one mechanism: a recording call writes bytes into a buffer, the
activation keeps a record keyed by the buffer's location, and a jump through the buffer walks from
the inner frames to the outer ones until a frame holds a record on that location. This layer states
the mechanism once and compiles it to the wrapper's hooks (`JumpHooks.ofRecs`); a language writes
only the record hooks (`RecHooks`): how a call classifies, what it writes and reads, and what a
landing checks.

What the definitions give:
* **The first return** of a recording call is `F.resume susp (first c)`, so the call site's own
  checks on a result run as for any call.
* **The landing frame** is the innermost frame that holds a record on the buffer's location. Among
  live frames that record is the newest on the buffer, since an outer frame does not step while an
  inner one is live.
* **A record stays valid only while its buffer holds its bytes at every step of its activation**
  (`RecSt.step`): `land` sees `valid` and the jump's bytes, and decides what a stale record does.
* **No global state.** Records die with their frame; a jump that no live frame holds passes every
  frame (`pass`) and leaves the outer call as a jump.
* **Transparency carries** (`callBig_withJump_ofRecs`): when `classify` names no call, the wrapped
  call is the plain one.
-/

namespace FrameWrap

open FVM Lean.Order

/-- A jump operation that a call requests: `L` a buffer's location, `V` a jump's value, `K` the
kind of the call (which entry point it names). -/
inductive Op (L V K : Type) where
  /-- Record the activation at the buffer `buf`. -/
  | set (buf : L) (k : K)
  /-- Jump through the buffer `buf` with the value `val`. -/
  | jump (buf : L) (val : V) (k : K)

/-- A record of an activation. -/
structure Rec (Fr L S W : Type) where
  /-- The buffer's location. -/
  buf : L
  /-- The bytes the recording call wrote there. -/
  snap : S
  /-- Whether the buffer has held `snap` at every step of the activation since. -/
  valid : Bool
  /-- The frame as suspended at the recording call. -/
  susp : Fr
  /-- What a landing needs, kept up to date at each step of the activation. -/
  watch : W

/-- An activation's records, newest first; they die with its frame. -/
structure RecSt (Fr L S W : Type) where
  /-- The records, newest first. -/
  recs : List (Rec Fr L S W) := []

/-- A jump in flight. -/
structure Jmp (L S V : Type) where
  /-- The buffer's location. -/
  buf : L
  /-- The bytes the buffer held when the jump began. -/
  bytes : S
  /-- The value the jump carries to the landing. -/
  val : V

/-- What a language supplies to the records layer, over the plain semantics' calls `C`, frames
`Fr` and results `R`: `L` locations, `S` the bytes of a buffer, `V` values, `K` kinds of calls, `W`
what a landing watches. -/
structure RecHooks (m : Type → Type) (C Fr R L S V K W : Type) where
  /-- The jump operation a call requests; `none` for an ordinary call. -/
  classify : C → Option (Op L V K)
  /-- Write the bytes of a new record into the buffer (an error where the call may not record). -/
  mark : Fr → L → K → m S
  /-- What a landing will need, taken at the recording call. -/
  watch0 : Fr → L → K → m W
  /-- The watch, brought up to date before each step of the recording activation. -/
  watchStep : Fr → W → m W
  /-- Whether the buffer still holds these bytes. -/
  intact : L → S → m Bool
  /-- The recording call's first result. -/
  first : C → R
  /-- The bytes at the buffer when a jump begins (an error where the call may not jump). -/
  read : Fr → L → K → m S
  /-- Land at a record: check it against the jump, restore, and give the frame that continues. -/
  land : Fr → Rec Fr L S W → Jmp L S V → m Fr
  /-- End a frame that the jump passes (an error where it may not). -/
  pass : Fr → Jmp L S V → m Unit

variable {m : Type → Type} [Monad m] {C Fr R L S V K W : Type}

/-- Before each step of the activation: bring every record's watch up to date, and drop the
validity of a record whose buffer no longer holds its bytes. -/
def RecSt.step (H : RecHooks m C Fr R L S V K W) (fr : Fr) (st : RecSt Fr L S W) :
    m (RecSt Fr L S W) := do
  let recs ← st.recs.mapM fun rc => do
    let ok ← if rc.valid then H.intact rc.buf rc.snap else pure false
    pure { rc with valid := ok, watch := ← H.watchStep fr rc.watch }
  pure { recs }

variable [BEq L]

/-- A new record replaces the activation's record on the same location: a jump lands at the most
recent recording call on its buffer. -/
def RecSt.record (rc : Rec Fr L S W) (st : RecSt Fr L S W) : RecSt Fr L S W :=
  { recs := rc :: st.recs.filter fun r => !(r.buf == rc.buf) }

/-- A jump reaches a frame: it lands if the frame holds a record on the buffer's location, else the
frame ends (`pass`) and the jump goes on. -/
def recv (H : RecHooks m C Fr R L S V K W) (fr : Fr) (st : RecSt Fr L S W) (j : Jmp L S V) :
    m ((Fr × RecSt Fr L S W) ⊕ Jmp L S V) :=
  match st.recs.find? (·.buf == j.buf) with
  | some rc => do return .inl (← H.land fr rc j, st)
  | none => do H.pass fr j; return .inr j

/-- **The records layer as the wrapper's hooks**: a recording call writes its bytes, records the
suspended frame and returns its first result there; a jump reads the buffer and goes through
`recv`, in the calling activation first. -/
def JumpHooks.ofRecs (F : FrameSem m C Fr R) (H : RecHooks m C Fr R L S V K W) :
    JumpHooks m C Fr R (Jmp L S V) (RecSt Fr L S W) where
  fresh := {}
  prim c := (H.classify c).map fun
    | .set b k => fun susp st => do
      let snap ← H.mark susp b k
      let w ← H.watch0 susp b k
      let st := st.record ⟨b, snap, true, susp, w⟩
      match ← F.resume susp (H.first c) with
      | .inl fr => return .inl (fr, st)
      | .inr r => return .inr (.inl r)
    | .jump b v k => fun susp st => do
      let bytes ← H.read susp b k
      match ← recv H susp st ⟨b, bytes, v⟩ with
      | .inl fa => return .inl fa
      | .inr j => return .inr (.inr j)
  arrive := recv H
  pre fr st := if st.recs.isEmpty then pure st else st.step H fr

section NoPrim

variable (F : FrameSem m C Fr R) (H : RecHooks m C Fr R L S V K W)

/-- A call that `classify` does not name is an ordinary call of the wrapper. -/
theorem ofRecs_prim_none {c : C} (h : H.classify c = none) :
    (JumpHooks.ofRecs F H).prim c = none := by
  simp [JumpHooks.ofRecs, h]

/-- `pre` keeps the fresh state: an activation without records has nothing to bring up to date. -/
theorem ofRecs_pre_fresh (fr : Fr) :
    (JumpHooks.ofRecs F H).pre fr (JumpHooks.ofRecs F H).fresh =
      pure (JumpHooks.ofRecs F H).fresh :=
  rfl

end NoPrim


/-- **Transparency for the records layer**: when `classify` names no call, the wrapped call is the
plain call, its result on the left. -/
theorem callBig_withJump_ofRecs [LawfulMonad m] [∀ α, CCPO (m α)] [MonoBind m] [BindAdm m]
    (F : FrameSem m C Fr R) (H : RecHooks m C Fr R L S V K W) (hc : ∀ c, H.classify c = none)
    (c : C) : callBig (withJump F (JumpHooks.ofRecs F H)) c = Sum.inl <$> callBig F c :=
  callBig_withJump_noPrim F _ (fun c => ofRecs_prim_none F H (hc c)) (ofRecs_pre_fresh F H) c

end FrameWrap
