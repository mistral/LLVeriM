import Equiv.Whole.LibOkExact
import Equiv.Whole.UBFreeOracleIndep

/-!
# The F4 no-dangling invariant

The target statement is `UBFreeOracleIndep.ubfreeL_of_zero_stmt`
(`UBFreeOracleIndep.lean:154`).

## The invariant that rules out the risk

`Mem.reused m k` (`IR/Memory/Mem.lean:528`) reads block addresses: a **dead** block is reused when
an alive block now overlaps its range. A read through a reused block is `.error reusedRead`
(`Mem.check`, `Mem.lean:979`), and through a dead block that is not reused it is poison. So a run
that reads through a dead block can be fine at `Orc.zero` and `unsupported` at another `LibOk`
oracle, or the other way round, and `UBFreeZ` then says nothing about the other oracles. A block becomes
dead only by `endAll` at a frame's pop (`Mem.popFrame`,
`Mem.lean:1513-1516`), by `lifetime.end` (`Mem.lifetime`, `Mem.lean:1608`), at a `byval` copy's end,
or when it is allocated dead (`startsDead`). F4 has neither `lifetime.*`, nor `byval`, nor
`startsDead` allocas, so in F4 a dead block is exactly a block of a popped frame.

`NoDangling4 x` says that no value the configuration `x` holds points into a dead block: no
register of any frame, no pending call argument (`FnFrame.callArgs`, `CallTarget.args`), no
environment frame argument or held result (`EnvFrame.exit = some (.ret v)`), no frame result
(`Ret`), and no byte of memory. Pointers without provenance (`PPtr.noprov`) are excluded outright,
as in `PAvoid`: resolving one reads the addresses.
`noDangling4_stmt` says that this holds at every configuration `ReachL` reaches from `runL`'s
set-up, in `UBFreeF4.Setting`, at every `LibOk` oracle.

Its use is `check_reused_false`: under it, the block of every pointer a step can use is not dead,
so `Mem.check` never takes the `reusedRead` branch, and (B)'s `check_ren`
(`UBFreeOracleIndepBMem.lean:48`), which today needs every block alive (`AllAlive`), extends to
memories with dead blocks no value points into.

The non-vacuity lemmas at the end are proved.
-/

namespace Equiv.Whole.UBFreeOracleIndepARoute

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole

set_option autoImplicit false

/-- A byte that is not a fragment of a pointer into a dead block of `mm`. -/
def BLive (mm : Mem) : Byte → Prop
  | .frag q _ _ => ∃ k, mm.meta? q.blk = some k ∧ k.live ≠ .dead
  | _ => True

/-- **A value with no pointer into a dead block of `mm`**: every `.val` pointer leaf points into a
block that exists and is not dead (alive, or a freed heap block), there is no pointer without
provenance, and every byte of a `.byte` value is `BLive`. Existence matters for the inductive form:
a pointer to a block id not yet allocated could later name a deeper frame's alloca. -/
inductive VLive (mm : Mem) : Val → Prop
  | int (w : Nat) (v : PVal w) : VLive mm (.int w v)
  | ptr (q : Ptr) : (∃ k, mm.meta? q.blk = some k ∧ k.live ≠ .dead) → VLive mm (.ptr (.val q))
  | poison : VLive mm (.ptr .poison)
  | byte (bs : List Byte) : (∀ b ∈ bs, BLive mm b) → VLive mm (.byte bs)
  | vec (vs : List Val) : (∀ v ∈ vs, VLive mm v) → VLive mm (.vec vs)
  | agg (vs : List Val) : (∀ v ∈ vs, VLive mm v) → VLive mm (.agg vs)
  | unit : VLive mm .unit

/-- A machine frame of which no held value points into a dead block: a defined function's
registers and pending call arguments; an environment frame's arguments and the entry function's
result it holds during exit processing. -/
def FLive (mm : Mem) : CallFrame → Prop
  | .fn fr => (∀ v ∈ fr.env.toList, VLive mm v) ∧ ∀ v ∈ fr.callArgs, VLive mm v
  | .env e => (∀ v ∈ e.args, VLive mm v) ∧ ∀ v, e.exit = some (.ret v) → VLive mm v

/-- A frame result with no pointer into a dead block. -/
def RLive (mm : Mem) : Ret → Prop
  | .ret v => VLive mm v
  | .unwind e => VLive mm e

/-- The machine part: the call about to start, the running frame or the result on its way back,
and every suspended frame. -/
def MLive (mm : Mem) : MState CallTarget CallFrame Ret → Prop
  | .call c st => (∀ v ∈ c.args, VLive mm v) ∧ ∀ fr ∈ st, FLive mm fr
  | .exec fr st => FLive mm fr ∧ ∀ fr' ∈ st, FLive mm fr'
  | .ret r st => RLive mm r ∧ ∀ fr ∈ st, FLive mm fr

/-- **No dangling pointer** in the configuration `x`: no value of its machine and no byte of its
memory points into a dead block. -/
def NoDangling4 (x : MCfg) : Prop :=
  MLive x.2.mem x.1 ∧ ∀ b o, BLive x.2.mem (x.2.mem.byteAt b o)

/-- **The invariant (statement)**: in the setting of `equiv_F4`, at every `LibOk` oracle, every
configuration of `runL`'s machine (`ReachL`, `LibOkExact.lean:57`) has no dangling pointer. -/
def noDangling4_stmt : Prop :=
  ∀ p m file, UBFreeF4.Setting p m file → ∀ f args, startL m file = some (f, args) →
    ∀ o, LibOk m file o → ∀ x, ReachL m f args o x → NoDangling4 x


/-- `q` is a `.val` pointer leaf of `v` (a fragment inside a `.byte` value included). -/
inductive VPtrLeaf (q : Ptr) : Val → Prop
  | ptr : VPtrLeaf q (.ptr (.val q))
  | byte (bs : List Byte) (i : Fin 8) (as : AddrSpace) : .frag q i as ∈ bs → VPtrLeaf q (.byte bs)
  | vec (vs : List Val) (v : Val) : v ∈ vs → VPtrLeaf q v → VPtrLeaf q (.vec vs)
  | agg (vs : List Val) (v : Val) : v ∈ vs → VPtrLeaf q v → VPtrLeaf q (.agg vs)

/-! ## The inductive form (statement only)

`NoDangling4` is not preserved step by step on its own: a pop makes the popped frame's blocks dead,
so the invariant must already know that no value outside the popped frame points into them. The
inductive form adds **ownership by depth**. Memory frames (`Mem.frames`, innermost first,
`Mem.lean:235`) match the machine's function frames one to one (`initFn` pushes one,
`IR/Sem/Frame.lean:1420`; `leave` pops one, `IR/Sem/Step.lean:1208/1216`; environment frames push
none). Counting from the bottom, a value held by a frame of depth `d` (the number of function frames
at or below it) may point only into stack blocks of memory frames `i < d`. A pop removes frame
`len - 1`, which no frame below holds, and the popped frame's result holds no pointer at all (F4:
`sigL3?`'s `tyL2` result, `FragmentF3.lean:771`). -/

/-- The number of function frames in a machine stack. -/
def fnCount : List CallFrame → Nat
  | [] => 0
  | .fn _ :: st => fnCount st + 1
  | .env _ :: st => fnCount st

/-- **Owned below depth `d`**: every pointer leaf is live (`VLive`) and its block, if a memory
frame owns it, is owned by a frame of bottom index `i < d`. -/
def VOwned (mm : Mem) (d : Nat) (v : Val) : Prop :=
  VLive mm v ∧ ∀ q, VPtrLeaf q v → ∀ i fr, mm.frames.reverse[i]? = some fr → q.blk ∈ fr.blks → i < d

/-- A frame's values owned at its depth: a function frame of depth `d` (itself included) and an
environment frame above `d` function frames. -/
def FOwned (mm : Mem) (d : Nat) : CallFrame → Prop
  | .fn fr => (∀ v ∈ fr.env.toList, VOwned mm d v) ∧ ∀ v ∈ fr.callArgs, VOwned mm d v
  | .env e => (∀ v ∈ e.args, VOwned mm d v) ∧ ∀ v, e.exit = some (.ret v) → VOwned mm d v

/-- Every frame of a machine stack owned at its depth. -/
def StOwned (mm : Mem) : List CallFrame → Prop
  | [] => True
  | fr :: st => FOwned mm (fnCount (fr :: st)) fr ∧ StOwned mm st

/-- **The inductive invariant**: no byte of memory is a fragment of a pointer into a dead block
or into a block any memory frame owns (F4 stores no pointer: the only fragments are `argv[0]`'s,
into a global block); one memory frame per function frame; every held value owned at its holder's
depth (a call's arguments at the caller's, a result at the depth it returns to). It implies
`NoDangling4` (`noDangling4_of_inv`).

It is (L) ∧ (M) ∧ (R). (L) is `StOwned`. (M)
is the first conjunct, which is weaker: a fragment may also point into a heap block. (R) is stated
as "owned at the caller's depth", not "no pointer", because `malloc`'s environment frame returns a
heap pointer. -/
def InvOwn4 (x : MCfg) : Prop :=
  (∀ b o q i as, x.2.mem.byteAt b o = .frag q i as →
    BLive x.2.mem (.frag q i as) ∧ ∀ fr ∈ x.2.mem.frames, q.blk ∉ fr.blks) ∧
  match x.1 with
  | .call c st => x.2.mem.frames.length = fnCount st ∧
      (∀ v ∈ c.args, VOwned x.2.mem (fnCount st) v) ∧ StOwned x.2.mem st
  | .exec fr st => x.2.mem.frames.length = fnCount (fr :: st) ∧ StOwned x.2.mem (fr :: st)
  | .ret r st => x.2.mem.frames.length = fnCount st ∧
      (∀ v, (r = .ret v ∨ r = .unwind v) → VOwned x.2.mem (fnCount st) v) ∧ StOwned x.2.mem st

/-- **The inductive invariant (statement)**: `InvOwn4` at every configuration `runL`'s machine
reaches, in the setting of `equiv_F4`, at every `LibOk` oracle. -/
def invOwn4_stmt : Prop :=
  ∀ p m file, UBFreeF4.Setting p m file → ∀ f args, startL m file = some (f, args) →
    ∀ o, LibOk m file o → ∀ x, ReachL m f args o x → InvOwn4 x

/-! ## What the invariant gives (proved) -/

/-- **A live pointer's block is never reused**, so `Mem.check` on it never answers `reusedRead`
(`Mem.lean:979`) and reads no address through `reused`. -/
theorem check_reused_false {mm : Mem} {q : Ptr} (h : VLive mm (.ptr (.val q))) {k : BlockMeta}
    (hk : mm.meta? q.blk = some k) : mm.reused k = false := by
  cases h with
  | ptr _ hl =>
    obtain ⟨k', hk', hl'⟩ := hl
    rw [hk] at hk'
    cases hk'
    exact Mem.reused_of_live_ne hl'

/-- The start frame (`rootStack`, `IR/Sem/Run.lean:120`) holds nothing. -/
theorem fLive_start (mm : Mem) : FLive mm (.env EnvFrame.start) :=
  ⟨fun _ h => by simp [EnvFrame.start] at h, fun _ h => by simp [EnvFrame.start] at h⟩

/-! ## Non-vacuity (proved) -/

/-- A pointer into a dead block is not live: the invariant excludes exactly R1's shape. -/
theorem not_vLive_dead {mm : Mem} {q : Ptr} {k : BlockMeta} (hk : mm.meta? q.blk = some k)
    (h : k.live = .dead) : ¬ VLive mm (.ptr (.val q)) := by
  intro hv
  cases hv with
  | ptr _ hl =>
    obtain ⟨k', hk', hl'⟩ := hl
    rw [hk] at hk'
    cases hk'
    exact hl' h

/-- A pointer without provenance is not live, at any address, with or without a resolution or a
stamp. -/
theorem not_vLive_noprov (mm : Mem) {a : BitVec 64} {r : Option Ptr} {sole : Bool}
    {st : Option I2PStamp} : ¬ VLive mm (.ptr (.noprov a r sole st)) := by
  intro hv
  cases hv

/-- A configuration whose suspended caller holds a pointer into a dead block fails the invariant,
whatever the rest. -/
theorem not_noDangling4_of_dead_reg {s : St} {r : Ret} {fr : FnFrame} {st : List CallFrame}
    {q : Ptr} {k : BlockMeta} (hq : .ptr (.val q) ∈ fr.env.toList) (hk : s.mem.meta? q.blk = some k)
    (hd : k.live = .dead) : ¬ NoDangling4 (.ret r (.fn fr :: st), s) := by
  intro h
  exact not_vLive_dead hk hd (h.1.2 (.fn fr) (List.mem_cons_self ..) |>.1 _ hq)

/-- A pointer into an alive block is live. -/
theorem vLive_of_alive {mm : Mem} {q : Ptr} {k : BlockMeta} (hk : mm.meta? q.blk = some k)
    (h : k.live = .alive) : VLive mm (.ptr (.val q)) :=
  .ptr q ⟨k, hk, by rw [h]; decide⟩

/-- **Ownership is strictly stronger than liveness**: while a callee runs
above its caller, a caller register that points into the callee's memory frame (bottom index
`fnCount st + 1`) breaks `InvOwn4`, though the block is alive, so the pointer is `VLive`
(`vLive_of_alive`) and `NoDangling4` does not see it. This is the configuration one step before
the failing pop of D-0001-b: there the callee's result carries the pointer back, and
`leave`'s pop then makes it dangle. -/
theorem not_invOwn4_callee_blk {callee caller : FnFrame} {st : List CallFrame} {s : St}
    {fr0 : Frame} {q : Ptr} (hfr : s.mem.frames.reverse[fnCount st + 1]? = some fr0)
    (hq : q.blk ∈ fr0.blks) (hv : Val.ptr (.val q) ∈ caller.env.toList) :
    ¬ InvOwn4 (.exec (.fn callee) (.fn caller :: st), s) := by
  intro h
  have hSt := h.2.2.2
  have := (hSt.1.1 _ hv).2 q .ptr _ _ hfr hq
  simp [fnCount] at this

end Equiv.Whole.UBFreeOracleIndepARoute
