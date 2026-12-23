import LLVM2Lean.IR.AliasMd.Judge
import FVM.Core.Trace.Exec

/-!
# The interpreter's alias verdicts: the fold, the last writes and the tiers

(docs: metadata, "The alias judgement"; limits, "What llubi does not check")

`llvm2lean-run`'s default run, the exact one, runs a module at `SemCfg.exact` and reads its alias
table along the run as the judgement does (`IR/AliasMd/Judge.lean`), then sorts what it finds into
the tiers of the verdict. This file is the interpreter's: no theorem of the semantics or of the
facade (`SafeCall`) reads it.

**The pairs, as the judgement folds them.** The interpreter folds each completed step's record
(`AARec.of`, the same function as the judgement's) with `seen` in a tree map (`AASeenM`,
`recordSeenM`): the same per-byte checks (`AATable.clash`, `addTag`), so the same violations in
the same order (`recordSeenM_rep`). It keeps their number only (`AAJ.violCount`), so a run with a
violation at every iteration of a loop costs no list append per step. The tap sees each
configuration before its step, and does not know yet whether the step completes; it folds a
step's record at the next configuration, once the step is known to have continued the run
(`AATap.push`, `AATap.settle`), and drops the record of the step that ends the run, whose outcome
is the base semantics' (an error step included). Hence the adequacy per oracle: on a finished
run, the interpreter counts no violation exactly when the judgement of that run holds
(`AATap.loopP_done`, `AAOkFrom`); on a run cut by its fuel, a violation it counts refutes the
judgement (`AATap.loopP_outOfFuel`). `Interp.lean` states both for `llvm2lean-run`'s run, with
`Exec.run_done`.

**The tiers.** The judgement excludes every pair of tagged accesses on a common byte whose tags
are not `alias`, and every trigger. The interpreter's verdict needs more: which of them are UB.
LangRef's rule: "If memory accesses alias even though they are noalias according to `!tbaa`
metadata, the behavior is undefined" (`LangRef c46feed:7598-7600`), read as every pair of memory
accesses on a common byte of one allocated object, loads included, the rule's step 1 (docs:
readings of LangRef, "TBAA"): two stores, two loads, a store and a later load of bytes another
write wrote since, a load of a dead `alloca` (it reads poison, and still accesses the object), and
accesses in two lifetimes of one `alloca`, which is one object (`LangRef c46feed:24661-24672`).
LLVM 23.1.6 acts on more than a read and the store it reads: GVN on that pair
(`corpus/llvm-readings/c11-tbaa-violated.ll`), and LICM hoists an `int` store past a `short` store
TBAA calls no alias (`LICM.cpp:1273-1283`, `TypeBasedAliasAnalysis.cpp:361-371`;
`c78-tbaa-two-stores.ll`: exit 1, then 9 at `-O2`, under `licm` and natively). So C++ storage
reuse that changes the type of the bytes (a placement `new` over a buffer of another type) is UB
too, as `c78` shows LICM already acting on it. For each step (`AACls.commit`):

* **UB** (`AATier.ub`), first: a tagged `load` (a load instruction, atomic or not; `AAAcc.call` false)
  reads a byte whose last write is, provably, a tagged `store` (likewise) whose tag is `noalias`
  with the load's. "Provably" means all of: the store's step and every step since are steps whose
  writes this layer sees (no epoch bump, `AAWrites.of`); the module's own writes since (a `store`,
  an `atomicrmw` or `cmpxchg`, a memory intrinsic, tagged or not) did not touch the byte, which
  each of them clears; the byte in memory before the load is the one the store wrote
  (`encode`), so that no environment step changed it; the load reads it (its block is alive, the
  byte outside the load's mask: `accessVerdict`, the dead and unwritten bytes it reads as
  poison), reported with the last write's position; then any other pair of the step whose tags
  are `noalias`, between two loads or stores (`AACls.ubPair`; not a call's access, `AAAcc.call`: a
  memory intrinsic, `atomicrmw` or `cmpxchg`, whose tag LangRef does not define, c46feed:7564), the
  first in the judgement's order. The UB pairs of a step, over all its bytes, come before its other
  violations.
* **terminal `unsupported`** (`AATier.terminal`): a `!tbaa.struct` copy with gaps
  (`AATrig.terminal`), whose gap bytes LangRef leaves unspecified. The base run copies them, which
  is one of the values every reading allows, so the run goes on as after a pending violation: a
  later UB, the base run's or a UB pair, is UB under every reading of the copy; a run that ends
  otherwise is `unsupported`. It is reported apart from the pending ones, as the kind that can
  change values.
* **pending `unsupported`** (`AATier.pending`): every other violation: a `noalias` pair with a
  call's access, a pair whose relation depends on a reading (`undecided`, an `unknown` tag
  included), and every other trigger (a kind not judged yet, the
  constant flag, a tag on a call, an access the record does not place). The run goes on: a later
  UB is UB under every reading.

**The epoch.** A step whose writes this layer does not see bumps the epoch (`AAWrites.of` is
`none`), so that no last write from before it is reported as the byte's (the pair stays UB as a
`noalias` pair, without a last write): a built-in library function or C++ runtime
function (`Decl.builtin?`, `Eh.Fn.ofDecl?`), exit processing, an intrinsic other than the memory
copies and those that write nothing (`Intrinsic.aaQuiet`), a call with a `writable` argument (its
store-back), a function exit that poisons a `dead_on_return`, `dead_on_unwind` or `initializes`
parameter's memory, a return to a call site with a `dead_on_*` argument, unwinding, a step the
record cannot read. An environment step does not bump it: a write of a byte's own value leaves
the byte's last write in place (an environment that does not write it is among those its
declaration allows, and safety quantifies over them), and the byte check catches a changed value.
A step that only allocates (`alloca`, a call's frame and `byval` copies) writes fresh blocks.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM Std

/-! ## The judgement's fold over a tree map -/

/-- **The tags each byte has seen**, as the interpreter keeps them: `AASeen` as a tree map. -/
abbrev AASeenM := ExtTreeMap (BlockId × Nat) (List TagRef) Mem.keyCmp

/-- The tags byte `i` of block `b` has seen. -/
def AASeenM.get (sm : AASeenM) (b : BlockId) (i : Nat) : List TagRef := sm.getD (b, i) []

/-- The tree map `sm` stands for `seen`. -/
def AASeenM.Rep (sm : AASeenM) (sn : AASeen) : Prop := ∀ b i, AASeenM.get sm b i = sn b i

/-- The empty map stands for the empty history. -/
theorem AASeenM.rep_empty : AASeenM.Rep ∅ fun _ _ => [] := fun _ _ => by
  simp [AASeenM.get]

theorem AASeenM.Rep.insert {sm : AASeenM} {sn : AASeen} (h : AASeenM.Rep sm sn) (b : BlockId) (i : Nat)
    (ts : List TagRef) : AASeenM.Rep (sm.insert (b, i) ts) (sn.set b i ts) := by
  intro b' j
  simp only [AASeenM.get, ExtTreeMap.getD_insert, LawfulEqCmp.compare_eq_iff_eq, Prod.mk.injEq,
    AASeen.set]
  rw [show sm.getD (b', j) [] = sn b' j from h b' j]
  by_cases hb : b = b' <;> by_cases hj : i = j
  · subst hb hj; simp
  · simp [hb, hj, Ne.symm hj]
  · simp [hb, Ne.symm hb]
  · simp [hb, Ne.symm hb]

/-- **One byte of an access** (`touchByte` over the tree map). -/
def touchByteM (T : AATable) (p : StmtPos) (b : BlockId) (t : TagRef) :
    AASeenM × List AAViol → Nat → AASeenM × List AAViol
  | (sm, vs), i =>
    let ts := AASeenM.get sm b i
    (sm.insert (b, i) (addTag t ts), vs ++ (T.clash ts t).map fun u => ⟨p, .pair b i u t (T.rel u t)⟩)

/-- **One access** (`touchAcc` over the tree map). -/
def touchAccM (T : AATable) (p : StmtPos) (acc : AASeenM × List AAViol) (a : AAAcc) :
    AASeenM × List AAViol :=
  a.loc.offs.foldl (touchByteM T p a.loc.blk a.tag) acc

/-- **One record** (`recordSeen` over the tree map): the new map and the record's violations. -/
def recordSeenM (T : AATable) (r : AARec) (sm : AASeenM) : AASeenM × List AAViol :=
  let (sm', vs) := r.accs.foldl (touchAccM T r.pos) (sm, [])
  (sm', vs ++ r.trigs.map fun tr => ⟨r.pos, .trig tr⟩)

theorem touchByteM_rep (T : AATable) (p : StmtPos) (b : BlockId) (t : TagRef) {sm : AASeenM}
    {sn : AASeen} (h : AASeenM.Rep sm sn) (vs : List AAViol) (i : Nat) :
    AASeenM.Rep (touchByteM T p b t (sm, vs) i).1 (touchByte T p b t (sn, vs) i).1 ∧
      (touchByteM T p b t (sm, vs) i).2 = (touchByte T p b t (sn, vs) i).2 := by
  have hb : AASeenM.get sm b i = sn b i := h b i
  refine ⟨?_, ?_⟩
  · simp only [touchByteM, touchByte, hb]; exact h.insert b i _
  · simp only [touchByteM, touchByte, hb]

theorem foldl_touchByteM_rep (T : AATable) (p : StmtPos) (b : BlockId) (t : TagRef) :
    ∀ (is : List Nat) {sm : AASeenM} {sn : AASeen} (vs : List AAViol), AASeenM.Rep sm sn →
      AASeenM.Rep (is.foldl (touchByteM T p b t) (sm, vs)).1 (is.foldl (touchByte T p b t) (sn, vs)).1 ∧
      (is.foldl (touchByteM T p b t) (sm, vs)).2 = (is.foldl (touchByte T p b t) (sn, vs)).2
  | [], _, _, _, h => ⟨h, rfl⟩
  | i :: is, sm, sn, vs, h => by
    obtain ⟨h1, h2⟩ := touchByteM_rep T p b t h vs i
    simp only [List.foldl_cons]
    have e1 : touchByteM T p b t (sm, vs) i =
        ((touchByteM T p b t (sm, vs) i).1, (touchByteM T p b t (sm, vs) i).2) := rfl
    have e2 : touchByte T p b t (sn, vs) i =
        ((touchByte T p b t (sn, vs) i).1, (touchByte T p b t (sn, vs) i).2) := rfl
    rw [e1, e2, h2]
    exact foldl_touchByteM_rep T p b t is _ h1

theorem foldl_touchAccM_rep (T : AATable) (p : StmtPos) :
    ∀ (as : List AAAcc) {sm : AASeenM} {sn : AASeen} (vs : List AAViol), AASeenM.Rep sm sn →
      AASeenM.Rep (as.foldl (touchAccM T p) (sm, vs)).1 (as.foldl (touchAcc T p) (sn, vs)).1 ∧
      (as.foldl (touchAccM T p) (sm, vs)).2 = (as.foldl (touchAcc T p) (sn, vs)).2
  | [], _, _, _, h => ⟨h, rfl⟩
  | a :: as, sm, sn, vs, h => by
    obtain ⟨h1, h2⟩ := foldl_touchByteM_rep T p a.loc.blk a.tag a.loc.offs vs h
    simp only [List.foldl_cons, touchAccM, touchAcc]
    have e1 : a.loc.offs.foldl (touchByteM T p a.loc.blk a.tag) (sm, vs) =
        ((a.loc.offs.foldl (touchByteM T p a.loc.blk a.tag) (sm, vs)).1,
         (a.loc.offs.foldl (touchByteM T p a.loc.blk a.tag) (sm, vs)).2) := rfl
    have e2 : a.loc.offs.foldl (touchByte T p a.loc.blk a.tag) (sn, vs) =
        ((a.loc.offs.foldl (touchByte T p a.loc.blk a.tag) (sn, vs)).1,
         (a.loc.offs.foldl (touchByte T p a.loc.blk a.tag) (sn, vs)).2) := rfl
    rw [e1, e2, h2]
    exact foldl_touchAccM_rep T p as _ h1

/-- **The tree-map fold is the judgement's**: the same new `seen`, the same violations. -/
theorem recordSeenM_rep (T : AATable) (r : AARec) {sm : AASeenM} {sn : AASeen}
    (h : AASeenM.Rep sm sn) :
    AASeenM.Rep (recordSeenM T r sm).1 (recordSeen T r sn).1 ∧
      (recordSeenM T r sm).2 = (recordSeen T r sn).2 := by
  obtain ⟨h1, h2⟩ := foldl_touchAccM_rep T r.pos r.accs [] h
  simp only [recordSeenM, recordSeen]
  have e1 : r.accs.foldl (touchAccM T r.pos) (sm, []) =
      ((r.accs.foldl (touchAccM T r.pos) (sm, [])).1,
       (r.accs.foldl (touchAccM T r.pos) (sm, [])).2) := rfl
  have e2 : r.accs.foldl (touchAcc T r.pos) (sn, []) =
      ((r.accs.foldl (touchAcc T r.pos) (sn, [])).1,
       (r.accs.foldl (touchAcc T r.pos) (sn, [])).2) := rfl
  rw [e1, e2, h2]
  exact ⟨h1, rfl⟩

/-- **The interpreter's judgement state**: `seen` as a tree map, and the number of violations. -/
structure AAJ where
  seen : AASeenM := ∅
  violCount : Nat := 0

/-- It stands for the judgement's state `h`: the same `seen`, as many violations. -/
def AAJ.Rep (j : AAJ) (h : AAState) : Prop := AASeenM.Rep j.seen h.seen ∧ j.violCount = h.viol.length

/-- **One step** (`AAState.step` over the tree map): the new state and the step's violations. -/
def AAJ.fold (T : AATable) (j : AAJ) : Option AARec → AAJ × List AAViol
  | none => (j, [])
  | some r =>
    let p := recordSeenM T r j.seen
    ({ seen := p.1, violCount := j.violCount + p.2.length }, p.2)

theorem AAJ.rep_empty : ({} : AAJ).Rep {} := ⟨AASeenM.rep_empty, rfl⟩

/-- **The interpreter's step is the judgement's step.** -/
theorem AAJ.Rep.fold {T : AATable} {j : AAJ} {h : AAState} (hr : j.Rep h) (r : Option AARec) :
    (j.fold T r).1.Rep (h.step T r) := by
  cases r with
  | none => exact hr
  | some r =>
    obtain ⟨h1, h2⟩ := recordSeenM_rep T r hr.1
    refine ⟨h1, ?_⟩
    simp only [AAJ.fold, AAState.step_some, List.length_append, hr.2, h2]

/-! ## What a step shows the tiers -/

/-- **How a tagged access sees memory**, read from its step's pre-state: a `store`'s bytes
(`encode` of its value), a `load`'s bytes as it reads them (`none` for a byte it reads as
poison: a block that is not alive, a byte of its mask), or nothing (an access of a call, or one
whose operand does not evaluate). -/
inductive AAObs where
  | store (bytes : List Byte)
  | load (bytes : List (Option Byte))
  | other
  deriving Inhabited

/-- **The offsets of block `q.blk` a read of `n` bytes through `q` reads as poison** in state `s`
for its activations (`checkEffect`'s result: the bytes the read finds unwritten, then the unmarked
`initializes` bytes); `none` when the check fails (the step then ends the run, or answers
`unsupported`). -/
def readMask (s : St) (q : Ptr) (n : Nat) : Option (List Nat) :=
  if s.accessFree then some [] else
  match accessVerdict s q n false true with
  | .ok none => some []
  | .ok (some (_, _, pz, ur)) => some (ur ++ pz)
  | .error _ => none

/-- **The bytes a read of `n` bytes through `q` reads** in state `s`, `none` for a byte it reads
as poison (`Mem.bytesOf`, `Mem.maskUnread`): all of them when the block is not alive or the effect
check fails. -/
def readSeen (s : St) (q : Ptr) (n : Nat) : List (Option Byte) :=
  match readMask s q n with
  | some mk =>
    if s.mem.liveOf q.blk = .alive then
      (List.range n).map fun i =>
        let x := q.off.toNat + i
        if mk.contains x then none else some (s.mem.byteAt q.blk x)
    else List.replicate n none
  | none => List.replicate n none

/-- **Intrinsics that write no byte of an existing block**: every one but the memory intrinsics
(whose writes are computed, `AAWrites.call`), `llvm.lifetime.*`, `llvm.stackrestore`, the
`va_list` intrinsics, the GPU ones and a system call (which may write the caller's buffers).
Listed without a wildcard, so that a new intrinsic is classified when it is added. -/
def Intrinsic.aaQuiet : Intrinsic → Bool
  | .lifetimeStart | .lifetimeEnd | .memcpy | .memmove | .memset | .memcpyInline | .stackrestore
  | .vaStart | .vaEnd | .vaCopy | .gpu _ | .syscall .. => false
  | .assume | .expect | .umin | .umax | .smin | .smax | .abs | .ctlz | .cttz | .ctpop | .bswap
  | .bitreverse | .fshl | .fshr | .saddWithOverflow | .uaddWithOverflow | .ssubWithOverflow
  | .usubWithOverflow | .smulWithOverflow | .umulWithOverflow | .saddSat | .uaddSat | .ssubSat
  | .usubSat | .ushlSat | .sshlSat | .trap | .sideeffect | .stacksave | .objectsize
  | .noaliasScopeDecl | .fabs | .copysign | .fma | .fmuladd | .sqrt | .fround _ | .fminmax _
  | .ucmp | .scmp | .assumeAlign | .assumeNonnull | .assumeKnown | .ehTypeidFor | .ptrmask
  | .loadRelative | .returnAddress => true

/-- A parameter whose memory a function's exit poisons (`exitParams`, `argAtExit`). -/
def ParamAttrs.poisonsAtExit (a : ParamAttrs) : Bool :=
  a.deadOnReturn || a.deadOnUnwind || !a.initializes.isEmpty

/-- **The bytes a call instruction writes** in the step that runs it, operands read by `ev`: a
memory intrinsic's destination; nothing for another intrinsic that writes nothing, or for a call
of a function or declaration (its frame, and the `byval` copies, are fresh blocks); `none` (not
seen) for another intrinsic, a `writable` argument's store-back, or an operand that does not
evaluate. -/
def AAWrites.call (ev : Opd → Option Val) (c : Call) : Option (List AALoc) :=
  match c.callee with
  | .intrinsic i =>
    if i.isMemBulk then
      match c.args with
      | d :: _ :: n :: _ =>
        match (ev d.val).bind Val.ptrVal?, (ev n.val).bind Val.natVal? with
        | some qd, some len => some [.ofLen qd len]
        | _, _ => none
      | _ => none
    else if i.aaQuiet then some [] else none
  | _ => if c.args.any (·.attrs.writable) then none else some []

/-- **The bytes an instruction writes**: a `store`'s, `atomicrmw`'s or `cmpxchg`'s footprint (a
`cmpxchg` that fails writes nothing, which only clears a last write), a call's (`AAWrites.call`),
nothing for the others (an `alloca` makes a fresh block). -/
def AAWrites.inst (ev : Opd → Option Val) : Inst → Option (List AALoc)
  | .store t _ p .. | .atomicrmw _ t p .. | .cmpxchg t p .. =>
    ((ev p).bind Val.ptrVal?).map fun q => [AALoc.of q t]
  | .call c => AAWrites.call ev c
  | _ => some []

/-- **The bytes a terminator writes**: an exit of `fn` poisons its `dead_on_*` and `initializes`
parameters' memory (`leave`, `exitParams`: not seen); an `invoke` writes as a call; the jumps
write nothing. -/
def AAWrites.term (fn : Func) (ev : Opd → Option Val) : Term → Option (List AALoc)
  | .ret _ | .resume _ => if fn.paramAttrs.any (·.poisonsAtExit) then none else some []
  | .invoke c .. => AAWrites.call ev c
  | _ => some []

/-- An environment frame of declaration `d` is the environment's own (`EnvFrame.step`): not exit
processing, not a built-in or C++ runtime function, and no parameter whose memory its exit
poisons. -/
def Module.envOwn (m : Module) (e : EnvFrame) : Bool :=
  e.exit.isNone &&
  match m.decls[e.decl]? with
  | some dc => dc.builtin?.isNone && (Eh.Fn.ofDecl? dc).isNone && !dc.paramAttrs.any (·.poisonsAtExit)
  | none => false

/-- **The table's statements by position**: `AATable.md?` reads a list, which a module with
tens of thousands of tagged statements makes the cost of every step; the interpreter reads this
hash map instead, the same entries (`AATable.index_get`). -/
def AATable.index (T : AATable) : HashMap StmtPos AAMd :=
  T.stmts.foldr (fun pm acc => acc.insert pm.1 pm.2) ∅

theorem index_get_aux : ∀ (l : List (StmtPos × AAMd)) (p : StmtPos),
    (l.foldr (fun pm acc => acc.insert pm.1 pm.2) (∅ : HashMap StmtPos AAMd))[p]? = l.lookup p
  | [], p => by simp
  | (q, md) :: l, p => by
    simp only [List.foldr_cons]
    rw [HashMap.getElem?_insert, index_get_aux l p, List.lookup_cons]
    by_cases h : q = p
    · subst h; simp
    · have h' : (p == q) = false := by simp [Ne.symm h]
      simp [h, h']

/-- **The index holds the table's entries.** -/
theorem AATable.index_get (T : AATable) (p : StmtPos) : T.index[p]? = T.md? p :=
  index_get_aux T.stmts p

section
variable [Who]

/-- **The bytes the step from `x` writes, if this layer sees them all** (module doc, *The
epoch*): `some locs` when every byte of an existing block it may write is in `locs`, or the step
is the environment's own (its writes are seen by their values); `none` when it may write bytes
this layer does not see. -/
def AAWrites.of (m : Module) (o : Orc) : MCfg → Option (List AALoc)
  | (.exec (.fn ff) _, s) =>
    match m.funcs[ff.fn]?, stmtAt? m ff with
    | some _, some (_, .inl i) => AAWrites.inst (opdVal? o s ff.env) i
    | some fn, some (_, .inr t) => AAWrites.term fn (opdVal? o s ff.env) t
    | _, _ => none
  | (.exec (.env e) _, _) => if m.envOwn e then some [] else none
  | (.call _ _, _) => some []
  | (.ret (.ret _) (.fn fr :: _), _) =>
    if fr.site.args.any fun a => a.attrs.deadOnReturn || a.attrs.deadOnUnwind then none
    else some []
  | (.ret _ _, _) => none

/-- **How the record's access `a` of statement `st` sees memory** at pre-state `s`, the frame's
environment `ρ` (`AAObs`). -/
def AAObs.of (o : Orc) (s : St) (ρ : Env) (st : Inst ⊕ Term) (a : AAAcc) : AAObs :=
  if a.call then .other else
  match st with
  | .inl (.store t v ..) =>
    match opdVal? o s ρ v with
    | some x => .store (encode t x)
    | none => .other
  | .inl (.load t p ..) =>
    match (opdVal? o s ρ p).bind Val.ptrVal? with
    | some q => .load (readSeen s q t.storeSize)
    | none => .other
  | _ => .other

/-- **`AARec.of` reading the table's entries from an index** `ix` (`AATable.index`). -/
def AARec.ofIx (ix : HashMap StmtPos AAMd) (m : Module) (o : Orc) : MCfg → Option AARec
  | (.exec (.fn ff) _, s) => do
    let (p, st) ← stmtAt? m ff
    let md ← ix[p]?
    let (accs, trigs) := stmtAccs (opdVal? o s ff.env) md st
    some { pos := p, accs, trigs }
  | _ => none

/-- **With the table's index it is the judgement's record.** -/
theorem AARec.ofIx_index (T : AATable) (m : Module) (o : Orc) (x : MCfg) :
    AARec.ofIx T.index m o x = AARec.of T m o x := by
  rcases x with ⟨_ | ⟨_ | _, _⟩ | _, s⟩ <;> simp only [AARec.ofIx, AARec.of]
  simp only [AATable.index_get]

/-- **What the tiers read of the step from `x`**: its record (`AARec.of`, the judgement's), how
each of the record's accesses sees memory, and the bytes the step writes (`AAWrites.of`). -/
structure AAStep where
  record : Option AARec := none
  /-- One per access of `record`, in order. -/
  obs : List AAObs := []
  writes : Option (List AALoc) := some []
  deriving Inhabited

/-- **The step from `x`, as the tiers read it**, at oracles `o`, the table read from its index
`ix` (`AATable.index`). The statement is looked up once (`stmtAt?`, which walks the block's list of
instructions), for the record (`AARec.ofIx`, `AAStep.of_record`), the observations and the writes
(`AAWrites.of`). -/
def AAStep.of (ix : HashMap StmtPos AAMd) (m : Module) (o : Orc) : MCfg → AAStep
  | (.exec (.fn ff) _, s) =>
    match m.funcs[ff.fn]?, stmtAt? m ff with
    | some fn, some (p, st) =>
      let ev := opdVal? o s ff.env
      let r : Option AARec := (ix[p]?).map fun md =>
        let (accs, trigs) := stmtAccs ev md st
        { pos := p, accs, trigs }
      { record := r,
        obs := match r with
          | some r => r.accs.map (AAObs.of o s ff.env st)
          | none => [],
        writes := match st with
          | .inl i => AAWrites.inst ev i
          | .inr t => AAWrites.term fn ev t }
    | _, _ => { record := none, writes := none }
  | x => { record := none, writes := AAWrites.of m o x }

/-- `AAStep.of`'s record is `AARec.ofIx`'s. -/
theorem AAStep.of_recordIx (ix : HashMap StmtPos AAMd) (m : Module) (o : Orc) (x : MCfg) :
    (AAStep.of ix m o x).record = AARec.ofIx ix m o x := by
  rcases x with ⟨_ | ⟨ff | _, _⟩ | _, s⟩ <;> try rfl
  simp only [AAStep.of, AARec.ofIx]
  cases hf : m.funcs[ff.fn]? with
  | none =>
    have : stmtAt? m ff = none := by simp [stmtAt?, hf]
    simp [this]
  | some fn =>
    cases stmtAt? m ff with
    | none => rfl
    | some ps =>
      obtain ⟨p, st⟩ := ps
      rcases h : ix[p]? with _ | md <;> simp [h, bind, Option.bind]

@[simp] theorem AAStep.of_record (T : AATable) (m : Module) (o : Orc) (x : MCfg) :
    (AAStep.of T.index m o x).record = AARec.of T m o x := by
  rw [AAStep.of_recordIx, AARec.ofIx_index]

end

/-! ## The tiers -/

/-- **The tier of a violation** (module doc). -/
inductive AATier where
  | ub
  | pending
  | terminal
  deriving DecidableEq, Repr, Inhabited

/-- A byte's last write, as the tiers keep it: a tagged `store`'s tag, the byte it wrote, the
epoch it wrote it in, and its position. -/
structure AALast where
  tag : TagRef
  byte : Byte
  epoch : Nat
  pos : StmtPos

/-- The last writes, by byte. -/
abbrev AALastM := ExtTreeMap (BlockId × Nat) AALast Mem.keyCmp

/-- **A violation as the verdict reports it**: its tier, the violation (for UB, the pair of the
last write's tag and the load's), the last write's position for UB, why it is not UB otherwise,
and how many events the run had emitted at the end of its step (the standard output of a UB). -/
structure AAFound where
  tier : AATier
  viol : AAViol
  lastAt : Option StmtPos := none
  why : String := ""
  nEv : Nat := 0
  deriving Inhabited

/-- Why a violation that is not UB is `unsupported`. -/
def AAWhat.why : AAWhat → String
  | .pair _ _ _ _ .noalias =>
    "two accesses with noalias tags on a common byte, one of them a call's (a memory intrinsic, \
      atomicrmw or cmpxchg), whose access tag LangRef does not define (LangRef c46feed:7564)"
  | .pair .. =>
    "two accesses on a common byte whose tags' relation depends on a reading LangRef leaves open \
      (a field among several at one offset, or a tag LangRef gives no meaning)"
  | .trig (.kind (.tbaaStruct true)) =>
    "a !tbaa.struct copy with gaps: the gap bytes are left unspecified (LangRef c46feed:7680-7708)"
  | .trig (.kind (.tbaaStruct false)) => "!tbaa.struct: not judged yet"
  | .trig (.kind .scoped) => "!alias.scope and !noalias: not judged yet"
  | .trig (.kind .accessGroup) => "an access group of a parallel loop: not judged yet"
  | .trig (.kind .constTag) => "an access tag with the constant flag: not judged yet"
  | .trig (.kind .callTag) =>
    "an access tag on a call, atomicrmw, cmpxchg or invoke (LangRef c46feed:7564 attaches them to \
      loads and stores)"
  | .trig .unresolved => "a tagged statement whose accessed bytes the interpreter does not compute"

/-- The tier of a violation that is not UB (`AACls.ubPair` decides the UB pairs). -/
def AAWhat.tier : AAWhat → AATier
  | .trig t => if t.terminal then .terminal else .pending
  | .pair .. => .pending

/-- **The first UB pair of a step** with record `r` and observations `obs`, read against the last
writes `last` at epoch `ep` (module doc, *The tiers*): the first byte, in the order of the
accesses and their bytes, that a tagged `load` reads and whose last write is a tagged `store`
of the same epoch, of the same byte, with a `noalias` tag. -/
def rreadsUB (T : AATable) (last : AALastM) (ep : Nat) (r : AARec) (obs : List AAObs) :
    Option AAFound :=
  (r.accs.zip obs).findSome? fun (a, ob) =>
    match ob with
    | .load bs =>
      if a.write then none else
      (List.range bs.length).findSome? fun j =>
        let x := a.loc.off + j
        match bs[j]?, last[(a.loc.blk, x)]? with
        | some (some v), some lw =>
          if lw.epoch == ep && lw.byte == v && T.rel lw.tag a.tag == .noalias then
            some { tier := .ub, viol := ⟨r.pos, .pair a.loc.blk x lw.tag a.tag .noalias⟩,
                   lastAt := some lw.pos }
          else none
        | _, _ => none
    | _ => none

/-- At most this many distinct pending violations are listed (`AACls.pending`). -/
def aaPendingCap : Nat := 8

/-- **The tiers' state**: the last writes, the epoch, the first UB, the first terminal
violation, the first violation of any tier, the pending ones (distinct by position and reason, at
most `aaPendingCap`), their number. Once a UB is found the verdict is decided, and nothing more is
classified; after a terminal violation, as after a pending one, the classification goes on. -/
structure AACls where
  last : AALastM := ∅
  /-- The tags of the loads and stores (not a call's access, `AAAcc.call`) each byte has seen: a
  `noalias` pair is UB between two of them (`ubPair`). -/
  plain : AASeenM := ∅
  epoch : Nat := 0
  ub? : Option AAFound := none
  term? : Option AAFound := none
  first? : Option AAFound := none
  pending : List AAFound := []
  pendCount : Nat := 0
  deriving Inhabited

/-- The verdict is decided: a UB was found. -/
def AACls.decided (c : AACls) : Bool := c.ub?.isSome

/-- **The step's writes** (`AAStep.writes`): a step this layer does not see bumps the epoch;
otherwise its writes clear the last writes of their bytes, then each tagged `store` of the record
sets them. -/
def AACls.writes (c : AACls) (r : Option AARec) (i : AAStep) : AACls :=
  match i.writes with
  | none => { c with epoch := c.epoch + 1 }
  | some locs =>
    let cleared := locs.foldl (fun lm l => l.offs.foldl (fun lm x => lm.erase (l.blk, x)) lm) c.last
    let last := match r with
      | none => cleared
      | some r => (r.accs.zip i.obs).foldl (fun lm (a, ob) =>
          match ob with
          | .store bs =>
            if a.write then
              (List.range a.loc.size).foldl (fun lm j =>
                match bs[j]? with
                | some v => lm.insert (a.loc.blk, a.loc.off + j) ⟨a.tag, v, c.epoch, r.pos⟩
                | none => lm) lm
            else lm
          | _ => lm) cleared
    { c with last }

/-- **A violation of a step that is a UB pair** (module doc, *The tiers*): a pair whose tags are
`noalias`, made by a load or store (`plainStep`: the step's record has no call's access) against a
tag a load or store left on the byte (`plain`). Every such pair of memory accesses is UB
(`LangRef c46feed:7598-7600`). -/
def AACls.ubPair (c : AACls) (plainStep : Bool) (v : AAViol) : Bool :=
  match v.what with
  | .pair b off u _ .noalias => plainStep && (AASeenM.get c.plain b off).contains u
  | _ => false

/-- **The tags the loads and stores of record `r` leave on their bytes** (`plain`). -/
def AACls.notePlain (c : AACls) (r : Option AARec) : AACls :=
  match r with
  | none => c
  | some r =>
    { c with plain := r.accs.foldl (fun sm a =>
        if a.call then sm else a.loc.offs.foldl (fun sm x =>
          sm.insert (a.loc.blk, x) (addTag a.tag (AASeenM.get sm a.loc.blk x))) sm) c.plain }

/-- **One step's classification**: its violations `vs` (the judgement's, in order), sorted into
the tiers, with `n` events emitted at the end of the step; then its writes and its loads' and
stores' tags. The step's UB is a read of a last write (`rreadsUB`, with that write's position),
else its first pair between loads and stores whose tags are `noalias` (`ubPair`). -/
def AACls.commit (T : AATable) (c : AACls) (i : AAStep) (vs : List AAViol) (n : Nat) : AACls :=
  if c.decided then c else
  let plainStep : Bool := match i.record with
    | some r => r.accs.all fun a => !a.call
    | none => false
  let rreads : Option AAFound := match i.record with
    | some r => if vs.isEmpty then none else rreadsUB T c.last c.epoch r i.obs
    | none => none
  let found : Option AAFound :=
    (rreads.orElse fun _ => (vs.find? (c.ubPair plainStep)).map fun v =>
      { tier := .ub, viol := v,
        why := "two accesses with noalias tags on a common byte of one object \
          (LangRef c46feed:7598-7600)" }).map fun f => { f with nEv := n }
  let c := match found with
    | some f => { c with ub? := some f, first? := c.first?.orElse fun _ => some f }
    | none =>
      let fs : List AAFound := vs.map fun (v : AAViol) =>
        { tier := v.what.tier, viol := v, why := v.what.why, nEv := n }
      match fs.find? (fun (f : AAFound) => f.tier == AATier.terminal) with
      | some f => { c with term? := c.term?.orElse fun _ => some f,
                           first? := c.first?.orElse fun _ => some f }
      | none =>
        let pending := fs.foldl (fun (ps : List AAFound) (f : AAFound) =>
          if ps.length < aaPendingCap &&
            !ps.any (fun (g : AAFound) => g.viol.pos == f.viol.pos && g.why == f.why)
          then ps ++ [f] else ps) c.pending
        { c with pending, pendCount := c.pendCount + fs.length,
                 first? := c.first?.orElse fun _ => fs.head? }
  (c.notePlain i.record).writes i.record i

/-- **The interpreter's alias state**: the judgement's and the tiers'. -/
structure AAInterp where
  judge : AAJ := {}
  cls : AACls := {}

/-- **Fold one completed step** whose summary is `i`, with `n` events emitted at its end: the
judgement's step (`AAJ.fold`), then the tiers' on its violations. -/
def AAInterp.commit (T : AATable) (a : AAInterp) (i : AAStep) (n : Nat) : AAInterp :=
  let p := a.judge.fold T i.record
  { judge := p.1, cls := a.cls.commit T i p.2 n }

/-! ## The tap -/

/-- **The tap of the exact run**: the state of the steps known to have completed (`cur`), the
summary of the last step seen (`pending`, not yet known to have completed), and the number of events
emitted so far. -/
structure AATap where
  cur : AAInterp := {}
  pending : Option AAStep := none
  nEv : Nat := 0

/-- The state once the pending step is known to have completed. -/
def AATap.settle (T : AATable) (a : AATap) : AAInterp :=
  match a.pending with
  | none => a.cur
  | some i => a.cur.commit T i a.nEv

/-- **The tap on a step** whose summary is `i` and that emitted `l`: the step before it completed
(it is being followed), so it is folded; this one waits. -/
def AATap.push (T : AATable) (a : AATap) (i : AAStep) (l : List Event) : AATap :=
  { cur := a.settle T, pending := some i, nEv := a.nEv + l.length }

theorem AATap.push_settle_judge (T : AATable) (a : AATap) (i : AAStep) (l : List Event) :
    ((a.push T i l).settle T).judge = ((a.settle T).judge.fold T i.record).1 := rfl

theorem AATap.push_cur (T : AATable) (a : AATap) (i : AAStep) (l : List Event) :
    (a.push T i l).cur = a.settle T := rfl

/-! ## Adequacy: the interpreter's count is the judgement of the run -/

section Run
variable [Who] {cfg : SemCfg} {m : Module} {T : AATable} {o : Orc} {x₀ : MCfg} {h₀ : AAState}
  {P O : Type} (f : MCfg → FVM.T Event (MCfg ⊕ MEnd))
  (hf : ∀ x, toTStep f x = SemM.machineStep (sem cfg m) o x)
  (π : MCfg → P) (proj : P → AAStep) (hπ : ∀ x, (proj (π x)).record = AARec.of T m o x)
  (tap : O → P → List Event → O) (get : O → AATap)
  (htap : ∀ a p l, get (tap a p l) = (get a).push T (proj p) l)
include hf hπ htap

/-- **A finished run**: its last configuration is reachable, its step ends the run, and the tap's
completed state stands for the judgement's state there. -/
theorem AATap.loopP_done_reach :
    ∀ (n : Nat) (acc : Array Event) (a : O) (x : MCfg) (h : AAState),
      AAReach cfg m T o x₀ h₀ x h → ((get a).settle T).judge.Rep h →
      ∀ out y a', Exec.loop f π tap n acc a x = (.done out y, a') →
      ∃ x' h', AAReach cfg m T o x₀ h₀ x' h' ∧
        (∃ es r, SemM.machineStep (sem cfg m) o x' = (es, .inr r)) ∧ (get a').cur.judge.Rep h'
  | 0, _, _, _, _, _, _, _, _, _, hl => by simp [Exec.loop] at hl
  | n + 1, acc, a, x, h, hr, hj, out, y, a', hl => by
    simp only [Exec.loop] at hl
    cases hfx : f x with
    | div => rw [hfx] at hl; simp at hl
    | ret l r =>
      rw [hfx] at hl
      have hst : SemM.machineStep (sem cfg m) o x = (l, r) := by
        rw [← hf x]; simp [toTStep, hfx]
      cases r with
      | inl x' =>
        refine AATap.loopP_done_reach n _ (tap a (π x) l) x' _ (hr.step hst) ?_ out y a' hl
        rw [htap, AATap.push_settle_judge, hπ]
        exact hj.fold _
      | inr y' =>
        simp only [Prod.mk.injEq] at hl
        obtain ⟨-, rfl⟩ := hl
        refine ⟨x, h, hr, ⟨l, y', hst⟩, ?_⟩
        rw [htap, AATap.push_cur]
        exact hj

/-- **The interpreter's adequacy on a finished run** (module doc): the tap counts no violation
exactly when the judgement of the run holds. -/
theorem AATap.loopP_done (n : Nat) (acc : Array Event) (a : O) (h0 : ((get a).settle T).judge.Rep h₀)
    {out : Array Event} {y : MEnd} {a' : O}
    (hl : Exec.loop f π tap n acc a x₀ = (.done out y, a')) :
    (get a').cur.judge.violCount = 0 ↔ AAOkFrom cfg m T o x₀ h₀ := by
  obtain ⟨x', h', hr, ⟨es, r, hs⟩, hj⟩ :=
    AATap.loopP_done_reach f hf π proj hπ tap get htap n acc a x₀ h₀ .start h0 out y a' hl
  rw [hj.2, List.length_eq_zero_iff]
  exact ⟨fun hv => AAOkFrom.of_halt hr hs hv, fun hok => hok x' h' hr⟩

/-- **A run cut by its fuel**: its last configuration is reachable and the tap's state, the
pending step folded, stands for the judgement's state there. -/
theorem AATap.loopP_outOfFuel_reach :
    ∀ (n : Nat) (acc : Array Event) (a : O) (x : MCfg) (h : AAState),
      AAReach cfg m T o x₀ h₀ x h → ((get a).settle T).judge.Rep h →
      ∀ out xe a', Exec.loop f π tap n acc a x = (.outOfFuel out xe, a') →
      ∃ h', AAReach cfg m T o x₀ h₀ xe h' ∧ ((get a').settle T).judge.Rep h'
  | 0, _, a, x, h, hr, hj, out, xe, a', hl => by
    simp only [Exec.loop, Prod.mk.injEq, Exec.Halt.outOfFuel.injEq] at hl
    obtain ⟨⟨-, rfl⟩, rfl⟩ := hl
    exact ⟨h, hr, hj⟩
  | n + 1, acc, a, x, h, hr, hj, out, xe, a', hl => by
    simp only [Exec.loop] at hl
    cases hfx : f x with
    | div => rw [hfx] at hl; simp at hl
    | ret l r =>
      rw [hfx] at hl
      have hst : SemM.machineStep (sem cfg m) o x = (l, r) := by
        rw [← hf x]; simp [toTStep, hfx]
      cases r with
      | inl x' =>
        refine AATap.loopP_outOfFuel_reach n _ (tap a (π x) l) x' _ (hr.step hst) ?_ out xe a' hl
        rw [htap, AATap.push_settle_judge, hπ]
        exact hj.fold _
      | inr y' => simp at hl

/-- **A violation counted on a run cut by its fuel refutes the judgement of the run.** -/
theorem AATap.loopP_outOfFuel (n : Nat) (acc : Array Event) (a : O)
    (h0 : ((get a).settle T).judge.Rep h₀) {out : Array Event} {xe : MCfg} {a' : O}
    (hl : Exec.loop f π tap n acc a x₀ = (.outOfFuel out xe, a'))
    (hv : ((get a').settle T).judge.violCount ≠ 0) : ¬ AAOkFrom cfg m T o x₀ h₀ := by
  obtain ⟨h', hr, hj⟩ :=
    AATap.loopP_outOfFuel_reach f hf π proj hπ tap get htap n acc a x₀ h₀ .start h0 out xe a' hl
  refine not_aaOkFrom_of_reach hr fun he => hv ?_
  rw [hj.2, he]; rfl

end Run

end LLVM2Lean.IR
