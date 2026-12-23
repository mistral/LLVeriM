import LLVM2Lean.IR.Sjlj.Sem
import LLVM2Lean.IR.Sjlj.Capture

/-!
# Non-local jumps: the bodies of LLVM's record hooks

The bodies `Bodies H Watch` of `IR/Sjlj/Sem.lean`'s record hooks, for the C library's primitives
and TinyGo's pair:

* **`mark`**: a `setjmp` writes bytes the environment chooses over the buffer's register area,
  `[0, 96)` for C's kinds (the union of what glibc and musl write on x86-64), `[8, 16)` for
  TinyGo's template that stores its resume address and `[8, 24)` for v0.45.0's, which also stores
  `rbp`, through ordinary checked stores; the record keeps the bytes of `[0, 96)`, `[0, 16)` or
  `[0, 24)`, as TinyGo's jump also reads the stack pointer the program stored at 0. No token sits in
  memory: native code stores registers there, so a deterministic value would let a proof certify
  a branch on the buffer's bytes that a native run takes the other way.
* **`read`**: a jump reads its extent with an ordinary checked read: a dead or too short buffer is
  UB there. TinyGo's jump reads `[0, 16)`, the first template's, whichever template recorded, as it
  always has, and the 8 bytes more of v0.45.0's 24-byte area (`Prim.more`) through the same checked
  read, under the same limits, when the block holds them: a block too short for them cannot hold a
  record of that area. The landing compares the record's bytes with the prefix of the jump's of the
  same length (`readMatches`), so a module of the first template keeps its meaning. Poison or
  uninitialised bytes are not UB at the read; they compare unequal at the landing.
* **`intact`**: whether the buffer still holds a record's bytes, read without an access check (a
  dead block is not intact), so the watch itself never raises UB.

The primitives run as built-ins do: under the limits of their own attributes (`withLimits`), with
their accesses checked against every live activation's limits (`checkEffect`).
-/

namespace LLVM2Lean.IR.Sjlj

open LLVM2Lean FVM FrameWrap

/-! ## The register area -/

/-- The primitive is C's (its record compares `[0, 96)`), else TinyGo's (`[0, 16)` or `[0, 24)`). -/
def Prim.isC : Prim → Bool
  | .set _ c _ => c
  | .jump _ v _ => v

/-- The extent of the buffer a record keeps and a jump reads, from offset 0: the register area's
end, `off + size`. `[0, 96)` for C's kinds (glibc writes the registers at `[0, 64)`, the mask flag
at `[64, 68)`, a saved mask at `[72, 80)` and the shadow-stack pointer at `[88, 96)`; musl's
`sigsetjmp` uses `[64, 88)`). For TinyGo's, the stack pointer the program stored at 0 and the area
from offset 8: `[0, 16)` for the template that stores the resume address (8 bytes), `[0, 24)` for
v0.45.0's, which also stores `rbp` at 16. TinyGo's jump reads `[0, 16)` and, where its block holds
them, the 8 bytes more (`Prim.more`), so a record of either area is compared (`readMatches`). -/
def Prim.extent (p : Prim) : Nat :=
  match p with
  | .set off _ size | .jump off _ size => off + size

/-- The offsets of the 8-byte words a `setjmp` writes: the whole area, from its offset (`size / 8`
words): the extent for C's kinds, the resume address (and for v0.45.0's template the frame pointer)
for TinyGo's. -/
def Prim.words : Prim → List Nat
  | .set off _ size => (List.range (size / 8)).map (off + 8 * ·)
  | .jump .. => []

/-- The bytes a TinyGo jump reads on past `[0, 16)`, where its block holds them: the frame pointer
v0.45.0's template stores at 16 (`tinygoSetjmpRbp`). None for C's, whose jump reads the whole
area. -/
def Prim.more (p : Prim) : Nat := if p.isC then 0 else 8

/-- **The jump's bytes match a record's** (`snap`): C's equal it; for TinyGo's, whose jump reads the
first template's 16 bytes and `Prim.more` beyond them where its block holds them, the jump's bytes
begin with the record's, which then are no longer than the jump's (a record of the longer area
needs a block that holds it, so the jump read it all). Bytes past the record's area are not
compared. A record of one kind and a jump of the other differ in length, so they never match. -/
def readMatches (isC : Bool) (snap bytes : List Byte) : Bool :=
  if isC then bytes == snap
  else snap.length ≤ bytes.length && bytes.length ≤ tinygoJump.extent + tinygoJump.more &&
    bytes.take snap.length == snap

/-! ## The call -/

/-- The buffer argument and the limits of a primitive's call, read off the suspended caller's
pending call: its first argument, and the declaration's attributes met with the call site's, as
an environment frame of the call would have them (`Decl` and `FnAttrs.meet`). A call through a
pointer has only the site's. -/
def callOf (m : Module) : CallFrame → Option (PPtr × EnvFrame)
  | .fn f => do
    let .ptr p ← f.callArgs.head? | none
    let (d, attrs) := match f.site.callee with
      | .external d =>
        (d, (((m.decls[d]?).map fun dc : Decl => dc.attrs).getD {}).meet f.site.attrs)
      | _ => (0, ({} : FnAttrs).meet f.site.attrs)
    some (p, { decl := d, args := f.callArgs, attrs })
  | .env _ => none

/-- A primitive's call whose buffer is not a pointer argument of a function frame: `siteOK`
admits only function frames, and `classify` only a pointer buffer, so this is ill-formed. -/
def noBuffer {H : Type} [LHeap H] {α : Type} : MG H α :=
  throwIllFormed "a jump primitive's call without a pointer buffer"

/-- The pointer `o` bytes past `q`, with `q`'s roots. -/
def wordPtr (q : Ptr) (o : Nat) : PPtr := .val { q with off := q.off + BitVec.ofNat 64 o }

section
variable {H : Type} [LHeap H] [Who]

/-- The `n` bytes at `p`, read with the memory's record check (`Mem.byvalBytes`: UB on a dead block
or out of bounds), alignment 1. -/
def bytesAt (p : PPtr) (n : Nat) : MG H (List Byte) :=
  LHeap.access ‹Who› (.byvalBytes p n 1 [])

/-- **`setjmp`'s register area** (`mark`): environment-chosen bytes, integers without provenance
drawn as `freeze` draws them (`chooseInt`), stored by ordinary checked stores over the words of
`Prim.words`; the record keeps the bytes of the extent as they are then. A buffer too short or not
writable is UB here. A call with a `byval` argument is `unsupported`: the second return would
resume a frame whose copies the first one released. -/
def markBody (m : Module) (fr : CallFrame) (_ : Loc) (k : Prim) : MG H (List Byte) := do
  let some (p, e) := callOf m fr | noBuffer
  if let .fn f := fr then
    if f.site.args.any (·.attrs.byval.isSome) then
      unsupported "setjmp with a byval argument: its second return would resume a frame whose \
        copies are released"
  withLimits e do
    let .val q := p | unsupported "setjmp: a buffer without provenance"
    for o in k.words do
      let c ← chooseInt
      discard <| checkEffect (wordPtr q o) 8 true
      let v : Val := .int 64 (.val (BitVec.ofNat 64 c))
      LHeap.access ‹Who› (.store {} (.int 64) (wordPtr q o) v 1 none)
    bytesAt p k.extent

/-- **A jump's read of the register area** (`read`): the extent's bytes, by an ordinary checked
read under the call's limits; for TinyGo's, the `Prim.more` bytes after them too, by the same
checked read, where the block holds them. -/
def readBody (m : Module) (fr : CallFrame) (_ : Loc) (k : Prim) : MG H (List Byte) := do
  let some (p, e) := callOf m fr | noBuffer
  withLimits e do
    discard <| checkEffect p k.extent false
    let first ← bytesAt p k.extent
    let .val q := p | return first
    let some blk ← LHeap.access ‹Who› (.fixedOf q.blk) | return first
    if k.more == 0 || blk.size < q.off.toNat + k.extent + k.more then return first
    discard <| checkEffect (wordPtr q k.extent) k.more false
    return first ++ (← bytesAt (wordPtr q k.extent) k.more)

/-- The location as a pointer without roots. -/
def Loc.ptr (l : Loc) : PPtr := .val ⟨l.1, l.2, []⟩

/-- The block `b` is alive (`Mem.Live.alive`). -/
def isAlive (b : BlockId) : MG H Bool := do
  return (← LHeap.access ‹Who› (.liveOf b)).live == .alive

/-- **Whether the buffer still holds a record's bytes** (`intact`), with no access check: a dead
buffer is not intact, so the watch raises no UB. -/
def intactBody (l : Loc) (snap : List Byte) : MG H Bool := do
  if !(← isAlive l.1) then return false
  return (← tryCatch (bytesAt l.ptr snap.length) (fun _ => pure [])) == snap

end

/-! ## The watch

A record's watch (`Watch`) holds what the landing needs: the implicit stack save point, the local
objects in scope at the record with their bytes then, the offsets written since, and the blocks the
activation entered since. -/

/-- A local object the landing watches: its origin (`none` for an internal global only the recording
function uses, which LLVM may turn into one of its allocas), its block, its bytes at the record, the
offsets that differed from them at a step boundary since, and whether a call that may write it
marked it whole (a callee's writes are not observed one by one). -/
structure Obj where
  origin : Option Origin
  blk : BlockId
  snap : List Byte
  written : List Nat := []
  whole : Bool := false
  deriving Inhabited

/-- What a landing watches: the implicit save point (taken when an `alloca` may run after the
record), the objects, the blocks entered since the record (for the scope rule), whether the
record is of C's kind, and the extent of the buffer it keeps (`Prim.extent`). -/
structure Watch where
  save : Option PPtr := none
  objs : List Obj := []
  entered : List Label := []
  isC : Bool := true
  extent : Nat := 96
  deriving Inhabited

/-- The offsets where two byte lists differ, a byte present in only one of them included. -/
def diffOffs (snap cur : List Byte) : List Nat :=
  (List.range (max snap.length cur.length)).filter fun i => snap[i]? != cur[i]?

/-- `xs` with the elements of `ys` it lacks added. -/
def insertAll (xs ys : List Nat) : List Nat := xs ++ ys.filter (!xs.contains ·)

/-- Every value of `v`'s shape made poison: a level the scope rule drops. -/
def poisonVal : Val → Val
  | .int w _ => .int w .poison
  | .ptr _ => .ptr .poison
  | .byte bs => .byte (Byte.poisons bs.length)
  | .vec vs => .vec (vs.attach.map fun ⟨v, _⟩ => poisonVal v)
  | .agg vs => .agg (vs.attach.map fun ⟨v, _⟩ => poisonVal v)
  | .unit => .unit

/-- The frame is about to run a call: a `call` instruction at its position, or an `invoke`. -/
def callAt (b : Block) (pc : Nat) : Bool :=
  match b.insts[pc]? with
  | some (.call _) => true
  | some _ => false
  | none => b.term matches .invoke ..

/-- An origin that is an `alloca`. -/
def Origin.isAlloca : Origin → Bool
  | .alloca _ => true
  | _ => false

/-- **Hidden from the jump**: an object BasicAA may answer `NoModRef` for at the
jumping call `J`, or, for an `alloca`, at the recording call `S`: an `alloca` not captured before
`S` that no argument of `S` that counts may point into (BasicAA exempts allocas at a
`returns_twice` call from its capture test, not from its test of the call's arguments), any object
not captured before `J` that no argument of `J` that counts may point into, and an `alloca` when `J`
is a `tail` call. -/
def hidden (m : Module) (tbl : Array (List Nat)) (fn : Func) (o : Origin) (sPos jPos : Pos)
    (tail : Bool) : Bool :=
  (o.isAlloca && (tail || (!capturedBefore.capturedBeforeWith m tbl fn o sPos &&
      !argReaches.argReachesWith m tbl fn o sPos))) ||
    (!capturedBefore.capturedBeforeWith m tbl fn o jPos &&
      !argReaches.argReachesWith m tbl fn o jPos)

/-- **A C automatic object of the function** (the C check under `optnone`): an `alloca` (`optnone`
keeps each C local in one), or a `byval` or `sret` parameter's memory. -/
def cAuto (fn : Func) : Origin → Bool
  | .alloca _ => true
  | .param i => match fn.paramAttrs[i]? with
    | some a => a.byval.isSome || a.sret.isSome
    | none => false
  | .call _ | .phi .. => false

/-- The scope rule's environment: the levels of the record's scope defined in a block entered
since the record, and those computed from them through non-phi instructions, made poison. -/
def g2Env (fn : Func) (s : FnFrame) (entered : List Label) : Env :=
  let lv := g2Levels fn s.blk s.env.size entered
  s.env.mapIdx fun i v => if lv.contains i then poisonVal v else v

/-- **`setjmp`'s second return value**: the jump's value, 1 for a 0 (C17 7.13.2.1p4: "if val is 0,
the setjmp macro returns the value 1"), and the `i64` 1 for a jump that carries none (TinyGo's,
whose `setjmp` returns in `rax`, nonzero on the second return). -/
def secondRet (j : LongJmp) : Ret :=
  match j.val with
  | some (.int w (.val x)) => .ret (.int w (.val (if x == 0 then 1 else x)))
  | some v => .ret v
  | none => .ret (.int 64 (.val 1))

section
variable {H : Type} [LHeap H] [Who]

/-- The bytes of block `b`, `none` when it is dead or has no record; read without an access check
in the program's sense. -/
def blockBytes (b : BlockId) : MG H (Option (List Byte)) := do
  if !(← isAlive b) then return none
  let some k ← LHeap.access ‹Who› (.fixedOf b) | return none
  return some (← tryCatch (bytesAt (.val ⟨b, 0, []⟩) k.size) fun _ => pure [])

/-- **The objects a record watches**: the activation's local objects reached through
a level in scope at the record (`originIn`: its `alloca`s, its `byval`, `noalias` and `sret`
parameters' memory, the blocks returned by its calls that may return a fresh one, and the phis
that may point into one of those) and its own internal globals, each with its bytes then. One
entry per block. -/
def objectsAt (m : Module) (fn : Func) (f : FnFrame) : MG H (List Obj) := do
  let s ← get
  let defs := levelDefs fn f.blk
  let ph := objectDefs m fn
  let locals := (List.range f.env.size).filterMap fun lvl =>
    match (defs[lvl]?).bind (originIn m fn ph), (f.env[lvl]? : Option Val) with
    | some o, some (.ptr (.val q)) => some (some o, q.blk)
    | _, _ => none
  let globals := (ownGlobals m f.fn).filterMap fun g =>
    (s.addrs.globals[g]?).map fun q => ((none : Option Origin), q.blk)
  let pairs := (locals ++ globals).foldl (fun acc (o, b) =>
    if acc.any (·.2 == b) then acc else acc ++ [(o, b)]) []
  pairs.mapM fun (o, b) => do return { origin := o, blk := b, snap := (← blockBytes b).getD [] }

/-- **What a landing will need, taken at the record** (`watch0`): the implicit save point, through
the request `llvm.stacksave` makes, when an `alloca` or an `llvm.stackrestore` may run after the
recording call (`saveNeeded`: the landing then ends the blocks allocated since, as the native stack
pointer is restored, and a program `stackrestore` past the record makes the landing's restore
`unsupported`), and the objects. -/
def watch0Body (m : Module) (fr : CallFrame) (_ : Loc) (k : Prim) : MG H Watch := do
  let .fn f := fr | noBuffer
  let fn ← m.func? f.fn
  let save ← if saveNeeded fn (f.blk, f.pc) then do
      let c ← chooseInt
      pure (some (PPtr.val (← LHeap.access ‹Who› (.stacksave c))))
    else pure none
  return { save, objs := ← objectsAt m fn f, isC := k.isC, extent := k.extent }

/-- **The watch before a step of the recording activation** (`watchStep`): the block entered (a
frame about to step at `pc = 0`), each object's bytes compared with the record's, and the whole
object marked when the step makes a call that may write it. -/
def watchStepBody (m : Module) (fr : CallFrame) (w : Watch) : MG H Watch := do
  let .fn f := fr | return w
  let fn ← m.func? f.fn
  let call := callAt (← fn.block? f.blk) f.pc
  let entered := if f.pc == 0 && !w.entered.contains f.blk then f.blk :: w.entered else w.entered
  let objs ← w.objs.mapM fun ob => do
    let ob := if call && ob.origin.any (mayWrite m fn · (f.blk, f.pc)) then
        { ob with whole := true }
      else ob
    match ← blockBytes ob.blk with
    | some cur => pure { ob with written := insertAll ob.written (diffOffs ob.snap cur) }
    | none => pure ob
  return { w with entered, objs }

/-- **The pending call of a frame the jump leaves, ended as an unwind ends it** (LLVM's passes
treat a `longjmp` out of a call as an unwind): the call's copies' charge given back, a `tail`
call's hidden blocks revealed, its `dead_on_*` arguments poisoned (`unwindArgs`) and its `byval`
copies ended (`unwindCopies`), the steps of `fnResume`'s unwind branch before a landing pad. Leaving
a call that is both `nounwind` and `willreturn` is UB (LLVM counts such a call as guaranteed to
reach its successor), and so is leaving an `invoke` whose landing pad has a cleanup or a catch
clause (a deliberate over-report of C++'s rule on destructors, which a catch clause does not run).
-/
def endPending (m : Module) (f : FnFrame) : MG H Func := do
  releaseCopies f.copyCharge
  let fn ← m.func? f.fn
  if f.tail then hideFrame fn f.env false
  let callee : FnAttrs := match f.site.callee with
    | .external d => ((m.decls[d]?).map fun dc : Decl => dc.attrs).getD {}
    | .defined g => ((m.funcs[g]?).map fun g : Func => g.attrs).getD {}
    | _ => {}
  let a := callee.meet f.site.attrs
  if a.nounwind && a.willreturn then
    ub "longjmp out of a nounwind willreturn call: LLVM assumes the call returns"
  if let .invoke _ unwind := f.k then
    if let some lp := (← fn.block? unwind.target).landing then
      if lp.cleanup || !lp.catches.isEmpty then
        ub "longjmp past an invoke whose landing pad has a cleanup or a catch clause"
  unwindArgs f.site.args f.callArgs
  unwindCopies f.site.args f.callArgs
  return fn

/-- **Memory at the landing.** Outside `optnone`, LLVM's rule: every written byte of an object
hidden from the jump becomes poison, whether or not it holds its value from the record again, and
every byte of an `alloca` that is the destination of a call-slot copy that may run after the record;
an `alloca` whose every access is volatile and which is captured nowhere keeps its contents. Under `optnone`, for a record of C's
kind, C's rule (C17 7.13.2.1p3: the automatic objects "changed between the setjmp invocation and
longjmp call are indeterminate"): every written byte of an `alloca` or a `byval` or `sret`
parameter, except an `alloca` whose every access is volatile. A dead block is skipped. The record's
own register area is never poisoned: the landing has just checked that it holds the record's bytes,
which no step changed since (the watch compares them at every step), so every value LLVM may forward
for them is those bytes, and a later jump through the same buffer stays defined. -/
def landMemory (m : Module) (fn : Func) (f s : FnFrame) (buf : Loc) (w : Watch) : MG H Unit := do
  let cRule := fn.attrs.optnone && w.isC
  let tbl := paramCaps m
  for ob in w.objs do
    let some cur ← blockBytes ob.blk | continue
    let written := if ob.whole then List.range cur.length
      else insertAll ob.written (diffOffs ob.snap cur)
    let poisons : Bool := match ob.origin with
      | none => !cRule
      | some o =>
        if cRule then cAuto fn o && !volatileOnly m fn o false
        else !volatileOnly m fn o true && hidden m tbl fn o (s.blk, s.pc) (f.blk, f.pc) f.tail
    let slot := !cRule && ob.origin.any fun o => o.isAlloca && callSlotDest fn o (s.blk, s.pc)
    let offs := if slot then List.range cur.length else if poisons then written else []
    let offs := if ob.blk == buf.1 then
        offs.filter fun i => i < buf.2.toNat || buf.2.toNat + w.extent ≤ i
      else offs
    unless offs.isEmpty do LHeap.access ‹Who› (.poisonAt ob.blk cur.length offs)

/-- **The landing** (`land`), at the record `rc` of the activation `cur`, suspended at the call the
jump left it through: that call ended as an unwind ends it (`endPending`); the record checked (UB if
the buffer changed since the `setjmp`); the stack restored to the save point; memory and the scope
rule applied; and the recorded frame resumed with the second return value at the `setjmp`'s
`pc + 1`, the call site's result checks run again. A record is made only at a `call` (`siteOK`), so
`fnResume` continues the frame; it never ends it, and `land` returns a frame.

The check compares the jump's bytes with the record's (`readMatches`): for TinyGo's, the record's
bytes against the jump's first ones, so a jump of the 24 bytes `read` took over a block that holds
them matches a record of the first template's 16. -/
def landBody (m : Module) (cur : CallFrame) (rc : JmpRec Watch) (j : LongJmp) :
    MG H CallFrame := do
  let .fn f := cur | noBuffer
  let .fn s := rc.susp | noBuffer
  let fn ← endPending m f
  let same := rc.valid && readMatches rc.watch.isC rc.snap j.bytes
  if !same then
    ub "longjmp: the jmp_buf changed since its setjmp (C17 7.13.2.1p2)"
  if let some tok := rc.watch.save then LHeap.access ‹Who› (.stackrestore tok)
  landMemory m fn f s rc.buf rc.watch
  match ← fnResume m { s with env := g2Env fn s rc.watch.entered } (secondRet j) with
  | .inl fr => return fr
  | .inr _ => throwIllFormed "setjmp's second return ended its frame"

/-- **A frame the jump passes** (`pass`): a function frame ends as an unwind ends it, with no
landing pad: its pending call (`endPending`), its variable arguments, its parameters, its memory
frame. An environment frame stops the jump: the start frame, or one running exit handlers, makes it
UB (no live activation holds the record, C17 7.13.2.1p2; or the jump would end an exit handler's
call, C17 7.22.4.4p3); any other is a callback's caller, library code the walk cannot see past:
`unsupported`. -/
def passBody (m : Module) (fr : CallFrame) (_ : LongJmp) : MG H Unit := do
  match fr with
  | .fn f =>
    let fn ← endPending m f
    vaExit fn
    exitParams true true (f.env[·]?) fn.paramAttrs 0
    popFrame
  | .env e =>
    if e.exit.isSome then
      ub "longjmp: no live activation holds a record on this jmp_buf (it returned, never ran \
        setjmp, or the buffer is a copy), or the jump would end an exit handler's call \
        (C17 7.13.2.1p2, 7.22.4.4p3)"
    else unsupported "longjmp through a call the environment made (a callback's caller)"

/-- **The bodies of LLVM's record hooks.** -/
def bodies (m : Module) : Bodies H Watch where
  mark := markBody m
  watch0 := watch0Body m
  watchStep := watchStepBody m
  intact := intactBody
  read := readBody m
  land := landBody m
  pass := passBody m

/-- **LLVM's frame semantics with non-local jumps**, the bodies included. -/
def semJL (cfg : SemCfg) (m : Module) :
    FrameSem (MG H) CallTarget (CallFrame × JmpSt Watch) (Ret ⊕ LongJmp) :=
  semJ cfg m (bodies m)

end

end LLVM2Lean.IR.Sjlj
