import LLVM2Lean.Tests.IR.Concurrency.Bind.Live
import LLVM2Lean.Tests.IR.Concurrency.Thread
import LLVM2Lean.Tests.IR.Concurrency.xthread.Pinned
import LLVM2Lean.IR.Concurrency.Bind.Guess

/-!
# Tests of `Bind/XThread.lean`: a parameter's clauses across threads, on small logs and on runs

**Small logs**, judged as in `Bind/Live.lean`'s tests (LLVM's default with the decidable
happens-before `syncHb`: program order, or a write read by another thread). The main thread enters
the window of activation `9`, whose parameter `0` points into block `pB` and carries one clause;
another thread acts on `pB`, ordered or not with the window by a write of `y` the other reads.
* **`noalias`**: another thread's store not based on the parameter, to a byte the call stored
  through it, is a violation during the call (`naDuring`), also when the call never exits
  (`naNoExit`) and when it is logged before the entry but unordered with it (`naLoggedBefore`, the
  registry's loss); not after the exit (`naAfter`) nor before the entry (`naBefore`), not when the
  other store is based on the parameter too (`naBased`), not when nothing writes the byte
  (`naReads`), not when the call never accesses it through the parameter (`naOnlyWorker`), and not
  for a triple of the call's own thread, which its step judges (`naOwn`). A free of `pB` not
  through the parameter while the call accesses it through the parameter is a violation
  (`naFree false`); through the parameter (`naFree true`), or with no access through it
  (`naFreeNoAccess`), it is not.
* **`nofreeobj`**: another thread's free of the object during the call (`noDuring`, also unordered
  with the exit), not after the exit (`noAfter`).
* **a parameter's `nofree`**: a free based on the parameter that happens before the exit and not
  before the entry, of another thread (`pnSync`) or of the call's own (`pnOwnBased`); not when
  unordered with the exit (`pnNoSync`, defined by LangRef), nor before the entry (`pnBefore`); a free
  through a pointer not based on the parameter is allowed, on the call's thread (`pnOwnOther`) or
  another (`pnOtherSync`).
* **`captures`**: an access through a root keeping nothing not ordered before the exit
  (`capAfter`, `capUnordered`), not one ordered before it (`capBefore`); under `read_provenance`
  a load after the exit is defined (`capReadLoad`) and a store is not (`capReadStore`).

**Runs**: the cross-thread programs (`LLVM2Lean/Tests/IR/Concurrency/xthread`, T1–T4b) run over the guessing
heap under the sequentially consistent pick (`pickSC`), worker first for 40 pool steps then round
robin, so the handshakes end. Each log is projected to the events the clauses read (`slim`) and
judged with `syncHb`, its reads-from pairs computed once (`xviolFast`, which decides as `xviolB` on
every small log above). The guessing heap logs the marks (`Bind/Guess.lean`): T1 and T2 one
`noalias` parameter mark, `@g` written by the setup, by the call through its parameter (based) and
by the worker (not based); T4 and T4b one `nofreeobj` mark and the worker's free. The graph gives
LangRef's verdicts: T1 (a store during a `noalias` call) and T4 (a free during a `nofreeobj` call)
violate, T2 and T4b (the same after the call) do not. In T3 and T3b (a store through a
`captures(none)` argument, during the call and after it) the worker's step counts the call, which
it does not see, live (`HeapReg.unseenActs`) and logs the store with its root mark: T3's graph
orders it before the call's exit, T3b's does not (`CapturesViol`).
The `-O2` runs of `results`, `retval` and `static_init` log `nofree` parameter marks and root marks
keeping nothing, and their graphs violate no clause.

**The step's own checks over the guessing heap**: a `nofree` free of a block the worker made and a
`memory(none)` read of the worker's `alloca` are `unsupported` (`HeapReg.othersBlock`: the ids do
not order another thread's block against the mark); a free under an exact `noalias` parameter after
a read through it is UB at the free (`Act.forbidsFree`), and not without the read, through the
parameter, or at the default configuration (`xthread/Pinned.lean`'s programs).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.XThread

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races FVM.Memory
open LLVM2Lean.Tests.IR.Concurrency.Bind.Live
open LLVM2Lean.Tests.IR.Concurrency.Thread (porc)

/-- A parameter's clauses across threads on every graph, decided (`decLlvmXViol`). -/
def xviolB (L : List (Ev Event BAcc)) : Bool :=
  @decide (llvmXViol tsm (llvmRaceRule RC11.rs20) tobs L)
    (decLlvmXViol tsm (llvmRaceRule RC11.rs20) tobs (fun G a c => decSyncHb G a c) L)

/-! ## Marks and accesses -/

/-- The argument's object: a stack block of 8 bytes. -/
def pB : BlockId := stk 8 12288

/-- Thread `t` enters the window of activation `a`. -/
def winIn (t : Tid) (g a : Nat) : Ev Event BAcc :=
  (t, .mem (.fence (bm .na g (winEntryLoc a), none, none)))

/-- Thread `t` exits the window of activation `a`. -/
def winOut (t : Tid) (g a : Nat) : Ev Event BAcc :=
  (t, .mem (.fence (bm .na g (winExitLoc a), none, none)))

/-- Thread `t` marks parameter `0` of activation `9`, its object `pB`, with clauses `x`. -/
def par (t : Tid) (g : Nat) (x : XAttrs) : Ev Event BAcc :=
  (t, .mem (.fence (bm .na g (parLoc pB 9 0 x), none, none)))

/-- Thread `t` marks group `ga` as based on parameter `0` of activation `9`, through a root keeping
`k`. -/
def root (t : Tid) (g ga : Nat) (k : Keep := .all) : Ev Event BAcc :=
  (t, .mem (.fence (bm .na g (rootLoc 9 0 k ga), none, none)))

/-- Thread `t` stores to `pB`'s first byte in group `g`, at key `k`. -/
def wrB (t : Tid) (g k : Nat) : Ev Event BAcc :=
  (t, .mem (.write (pB, 0) (Byte.ofBits 1) (bm .na g { blk := pB, off := 0, size := 1 }, none, some k)))

/-- Thread `t` loads `pB`'s first byte in group `g`, from the write of key `k`. -/
def rdB (t : Tid) (g k : Nat) : Ev Event BAcc :=
  (t, .mem (.read (pB, 0) (Byte.ofBits 1) (bm .na g { blk := pB, off := 0, size := 1 }, some k, none)))

/-- The groups: one thread's, then the other's, apart (`grpOf_inj` gives distinct groups to
distinct accesses; any distinct numbers do here). -/
def mg (n : Nat) : Nat := 2 * n
def og (n : Nat) : Nat := 2 * n + 1

/-! ## `noalias` -/

/-- Exact `noalias`. -/
def na : XAttrs := { noalias := true }

/-- The main thread enters, stores through the parameter (group `mg 2`, marked), then writes `y`
and waits for the worker's `y` before it exits. The worker stores to `pB` not through it, after
reading the main thread's `y`: during the call. -/
def naDuring : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, par [] (mg 1) na, wrB [] (mg 2) 0, root [] (mg 3) (mg 2), wrY [] (mg 4) 1,
    rdY [0] (og 0) 1, wrB [0] (og 1) 2, wrY [0] (og 2) 3, rdY [] (mg 5) 3, winOut [] (mg 6) 9]

/-- The same, the call never exiting. -/
def naNoExit : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, par [] (mg 1) na, wrB [] (mg 2) 0, root [] (mg 3) (mg 2), wrB [0] (og 0) 1]

/-- The worker's store logged before the entry, unordered with it. -/
def naLoggedBefore : List (Ev Event BAcc) :=
  [wrB [0] (og 0) 0, winIn [] (mg 0) 9, par [] (mg 1) na, wrB [] (mg 2) 1, root [] (mg 3) (mg 2),
    winOut [] (mg 4) 9]

/-- The worker's store after the exit, which it reads `y` after. -/
def naAfter : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, par [] (mg 1) na, wrB [] (mg 2) 0, root [] (mg 3) (mg 2), winOut [] (mg 4) 9,
    wrY [] (mg 5) 1, rdY [0] (og 0) 1, wrB [0] (og 1) 2]

/-- The worker's store before the entry, which the main thread reads `y` after. -/
def naBefore : List (Ev Event BAcc) :=
  [wrB [0] (og 0) 0, wrY [0] (og 1) 1, rdY [] (mg 0) 1, winIn [] (mg 1) 9, par [] (mg 2) na,
    wrB [] (mg 3) 2, root [] (mg 4) (mg 3), winOut [] (mg 5) 9]

/-- The worker's store based on the parameter too (a root mark for its group). -/
def naBased : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, par [] (mg 1) na, wrB [] (mg 2) 0, root [] (mg 3) (mg 2), wrB [0] (og 0) 1,
    root [0] (og 1) (og 0)]

/-- Only loads, through the parameter and not. -/
def naReads : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, par [] (mg 1) na, rdB [] (mg 2) 0, root [] (mg 3) (mg 2), rdB [0] (og 0) 0]

/-- Only the worker writes `pB` during the call, not through the parameter; the call never
accesses it through the parameter. -/
def naOnlyWorker : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, par [] (mg 1) na, wrB [0] (og 0) 0, winOut [] (mg 2) 9]

/-- The call's own thread stores through the parameter and then not through it: a triple of the
activation's own thread, which its step's shadow judges, not the graph. -/
def naOwn : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, par [] (mg 1) na, wrB [] (mg 2) 0, root [] (mg 3) (mg 2), wrB [] (mg 4) 1,
    winOut [] (mg 5) 9]

/-- The call stores through the parameter; the worker frees `pB` during the call, not through it
(based: when `based`). -/
def naFree (based : Bool) : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, par [] (mg 1) na, wrB [] (mg 2) 0, root [] (mg 3) (mg 2)] ++
    [endW [0] (og 0) pB 1] ++ (if based then [root [0] (og 1) (og 0)] else []) ++
    [winOut [] (mg 4) 9]

/-- The worker frees `pB` during the call, which never accesses it through the parameter. -/
def naFreeNoAccess : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, par [] (mg 1) na, endW [0] (og 0) pB 0, winOut [] (mg 2) 9]

#guard xviolB naDuring
#guard xviolB naNoExit
#guard xviolB naLoggedBefore
#guard !xviolB naAfter
#guard !xviolB naBefore
#guard !xviolB naBased
#guard !xviolB naReads
#guard !xviolB naOnlyWorker
#guard !xviolB naOwn
#guard xviolB (naFree false)
#guard !xviolB (naFree true)
#guard !xviolB naFreeNoAccess
-- Without the parameter mark nothing is judged (`not_xviol_of_noMarks`'s case).
#guard !xviolB (naDuring.filter fun e => e != par [] (mg 1) na)

/-! ## `nofreeobj` -/

/-- `nofreeobj`. -/
def nfo : XAttrs := { nofreeobj := true }

/-- The worker frees `pB` during the call, unordered with the exit. -/
def noDuring : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, par [] (mg 1) nfo, endW [0] (og 0) pB 0, winOut [] (mg 2) 9]

/-- The worker frees `pB` after the exit, which it reads `y` after. -/
def noAfter : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, par [] (mg 1) nfo, winOut [] (mg 2) 9, wrY [] (mg 3) 0, rdY [0] (og 0) 0,
    endW [0] (og 1) pB 1]

#guard xviolB noDuring
#guard !xviolB noAfter

/-! ## A parameter's `nofree` -/

/-- `nofree`. -/
def pnf : XAttrs := { nofree := true }

/-- The worker frees `pB` through a pointer based on the parameter, then writes `y`; the main
thread reads it before the exit, so the free happens before the return. -/
def pnSync : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, par [] (mg 1) pnf, endW [0] (og 0) pB 0, root [0] (og 1) (og 0),
    wrY [0] (og 2) 1, rdY [] (mg 2) 1, winOut [] (mg 3) 9]

/-- The same, the main thread not reading `y`: the free is unordered with the return. -/
def pnNoSync : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, par [] (mg 1) pnf, endW [0] (og 0) pB 0, root [0] (og 1) (og 0),
    wrY [0] (og 2) 1, winOut [] (mg 2) 9]

/-- The main thread frees `pB` during its call through a pointer not based on the parameter. -/
def pnOwnOther : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, par [] (mg 1) pnf, endW [] (mg 2) pB 0, winOut [] (mg 3) 9]

/-- The worker frees `pB` through a pointer not based on the parameter, synchronised before the
exit: allowed ("it is still possible to free the underlying object through a pointer that is not
based on the argument"). -/
def pnOtherSync : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, par [] (mg 1) pnf, endW [0] (og 0) pB 0, wrY [0] (og 1) 1, rdY [] (mg 2) 1,
    winOut [] (mg 3) 9]

/-- The main thread frees `pB` during its own call through a pointer based on the parameter. -/
def pnOwnBased : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, par [] (mg 1) pnf, endW [] (mg 2) pB 0, root [] (mg 3) (mg 2),
    winOut [] (mg 4) 9]

/-- The worker frees `pB` through a pointer based on the parameter, then writes `y`, which the main
thread reads before it enters the call: the free happens before the entry. -/
def pnBefore : List (Ev Event BAcc) :=
  [endW [0] (og 0) pB 0, root [0] (og 1) (og 0), wrY [0] (og 2) 1, rdY [] (mg 0) 1,
    winIn [] (mg 1) 9, par [] (mg 2) pnf, winOut [] (mg 3) 9]

#guard xviolB pnSync
#guard !xviolB pnNoSync
#guard !xviolB pnOwnOther
#guard !xviolB pnOtherSync
#guard xviolB pnOwnBased
#guard !xviolB pnBefore

/-! ## `captures` -/

/-- The main thread's call exits, then writes `y`; the worker reads `y`, then accesses `pB`
through the root (keep `k`), loading or storing. -/
def capAfter (k : Keep) (store : Bool) : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, winOut [] (mg 1) 9, wrY [] (mg 2) 0, rdY [0] (og 0) 0,
    if store then wrB [0] (og 1) 1 else rdB [0] (og 1) 0, root [0] (og 2) (og 1) k]

/-- The worker loads through the root, unordered with the exit. -/
def capUnordered : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, rdB [0] (og 0) 0, root [0] (og 1) (og 0) .none, winOut [] (mg 1) 9]

/-- The worker loads through the root, then writes `y`, which the main thread reads before the
exit. -/
def capBefore : List (Ev Event BAcc) :=
  [winIn [] (mg 0) 9, rdB [0] (og 0) 0, root [0] (og 1) (og 0) .none, wrY [0] (og 2) 1,
    rdY [] (mg 1) 1, winOut [] (mg 2) 9]

#guard xviolB (capAfter .none false)
#guard xviolB capUnordered
#guard !xviolB capBefore
#guard !xviolB (capAfter .read false)
#guard xviolB (capAfter .read true)
#guard !xviolB (capAfter .all true)

/-! ## Runs of the cross-thread programs over the guessing heap -/

/-- Worker first for 40 pool steps, then round robin. -/
def wsched (n : Nat) : Nat := if n < 40 then 1 else n

/-- The parameters' objects a log marks (`parLoc`). -/
def parBlocks (L : List (Ev Event BAcc)) : List BlockId := L.filterMap fun
  | (_, .mem (.fence (md, _, _))) => (parOfLoc md.md md.acc).map (·.1)
  | _ => none

/-- The groups that root marks keeping less than `all` name (`captures`'s accesses). -/
def capGroups (L : List (Ev Event BAcc)) : List Nat := L.filterMap fun
  | (_, .mem (.fence (md, _, _))) =>
    (rootOfLoc md.md md.acc).bind fun (_, _, k, g) => if k != .all then some g else none
  | _ => none

/-- **The events of a run's log the clauses read**, so that the deciders run quickly: the marks
(fences at offsets from `4`), the accesses to a block a parameter mark names (its contents, and
the writes of its end byte: the frees), the accesses a root mark keeping less than `all` names
(`captures`'s), the atomic writes and updates, and of the atomic reads
that read a write the first of each thread at each byte from each write (a spin's later reads of
the same write add no edge that the first does not give through program order). The graph of
the rest is the graph of the whole log restricted to these events: their program order and the
reads-from between them are kept, and `syncHb` reads no other edge. Of each access only the
event of its first byte is kept: the programs' accesses here are of whole words, so each byte's
judgement is its first byte's. -/
def slim (L : List (Ev Event BAcc)) : List (Ev Event BAcc) :=
  let bs := parBlocks L
  let cg := capGroups L
  let keepAcc (seen : List (Tid × ByteLoc × Nat)) (e : Ev Event BAcc) :
      List (Tid × ByteLoc × Nat) × Bool :=
    match e with
    | (t, .mem (.read c _ (md, src, _))) =>
      if (bs.contains c.1 || cg.contains md.grp) && decide (c.2 < recBase) then (seen, true)
      else match src with
        | some k => if md.md != .na && !seen.contains (t, c, k) then ((t, c, k) :: seen, true)
          else (seen, false)
        | none => (seen, false)
    | (_, .mem (.write c _ (md, _, _))) | (_, .mem (.update c _ _ (md, _, _))) =>
      (seen, bs.contains c.1 || cg.contains md.grp || md.md != .na)
    | _ => (seen, false)
  let keep (seen : List (Tid × ByteLoc × Nat)) (e : Ev Event BAcc) :
      List (Tid × ByteLoc × Nat) × Bool :=
    match e with
    | (_, .mem (.fence (md, _, _))) => (seen, decide (4 ≤ md.acc.off))
    | (_, .mem (.read _ _ (md, _, _))) | (_, .mem (.write _ _ (md, _, _)))
    | (_, .mem (.update _ _ _ (md, _, _))) =>
      if md.idx ≠ 0 then (seen, false) else keepAcc seen e
    | _ => (seen, false)
  (L.foldl (fun (acc : List (Tid × ByteLoc × Nat) × List (Ev Event BAcc)) e =>
    let r := keep acc.1 e
    (r.1, if r.2 then e :: acc.2 else acc.2)) ([], [])).2.reverse

/-! The compiler specialises the thread step at `GMem pickSC` once, and charges it to the first
definition that runs there, against that definition's heartbeats. The definitions below take
it a part each (they only stage the compilation), so that each definition here stays well
within the limit. -/

/-- The machine step at `GMem pickSC`, as the main thread (compilation staged). -/
def scMachMain (cfg : SemCfg) (m : Module) (s : MState CallTarget CallFrame Ret) :
    MG (GMem pickSC) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.main; mstep (sem cfg m) s

/-- The sequential step at `GMem pickSC` (compilation staged). -/
def scSeqStep (cfg : SemCfg) (m : Module) (c : TCtlG (GMem pickSC)) :
    MG (GMem pickSC) (TCtlG (GMem pickSC) ⊕ Ret) :=
  haveI : Who := Who.main; sstep cfg m c

/-- Thread `t`'s machine step at `GMem pickSC` (compilation staged). -/
def scMachThread (cfg : SemCfg) (m : Module) (t : Tid)
    (s : MState CallTarget CallFrame Ret) :
    MG (GMem pickSC) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.ofTid t; machStep cfg m t s

/-- Run `main` of `src` under configuration `cfg` over the guessing heap with `pickSC`, at most
`fuel` pool steps: how it ends, and the events the clauses read (`slim`). -/
def runSlim (cfg : SemCfg) (src : String) (fuel : Nat := 4000) : String × List (Ev Event BAcc) :=
  match elaborateText src with
  | .error e => (s!"error: {e}", [])
  | .ok m =>
    let f := (m.funcs.findIdx? (·.name == "main")).getD 0
    match runExec (tprogG (H := GMem pickSC) cfg m) (porc wsched) fuel
        (gThreadsInit pickSC (entrySetup m f []) m.spawns) with
    | .done evs (.error (i, .err (.ub w)), _) => (s!"ub in {i.enc}: {w}", slim evs.toList)
    | .done evs (.error (_, .err (.exit c)), _) => (s!"exit {c.toNat}", slim evs.toList)
    | .done evs (.error (i, .err (.unsupported w)), _) =>
      (s!"unsupported in {i.enc}: {w}", slim evs.toList)
    | .done evs (.ok (), _) => ("stop", slim evs.toList)
    | .done evs _ => ("another fault", slim evs.toList)
    | .outOfFuel evs _ => ("fuel", slim evs.toList)
    | .stuck evs => ("diverges", slim evs.toList)

/-- **The reads-from pairs of a graph** between its events: write, then the read that reads it. -/
def rfPairs (G : Graph ByteMode ByteLoc Byte Empty) : List (Eid × Eid) :=
  let ev := G.events
  ev.filterMap fun r => (G.rf r).bind fun w => if ev.contains w then some (w, r) else none

/-- **`syncHb` from the reads-from pairs `rfs`**: program order, or a pair's write and read, with
program order before the write and after the read. With `rfPairs G`, on the events of `G`, it is
`syncHb G` (`G.sb`'s membership of its target holds of them). -/
def hbWith (rfs : List (Eid × Eid)) (a c : Eid) : Bool :=
  let sbB (x y : Eid) : Bool := x.tid == y.tid && decide (x.idx < y.idx)
  sbB a c || rfs.any fun (w, r) => (w == a || sbB a w) && (r == c || sbB r c)

/-- **A parameter's clauses across threads on the graph of `L`, decided with `hbWith`**, the
reads-from pairs computed once (the deciders of `XViol` ask happens-before many times over a run's
log). -/
def xviolFast (L : List (Ev Event BAcc)) : Bool :=
  let G := (llvmBinding tsm (llvmRaceRule RC11.rs20) tobs).graph L
  let rfs := rfPairs G
  @decide (XViol G fun a c => hbWith rfs a c = true) (decXViol G fun _ _ => inferInstance)

-- On the small logs, `xviolFast` decides as `xviolB` does.
#guard [naDuring, naNoExit, naLoggedBefore, naAfter, naBefore, naBased, naReads, naOnlyWorker,
  naOwn, naFree false, naFree true, naFreeNoAccess, noDuring, noAfter, pnSync, pnNoSync,
  pnOwnOther, pnOtherSync, pnOwnBased, pnBefore, capAfter .none false, capUnordered, capBefore,
  capAfter .read false, capAfter .read true, capAfter .all true].all fun L =>
  xviolFast L == xviolB L

/-- How the run of `src` ends, and whether its graph violates a parameter's clause across threads
(`xviolFast` on `runSlim`'s events). -/
def xviolRun (cfg : SemCfg) (src : String) : String × Bool :=
  let r := runSlim cfg src
  (r.1, xviolFast r.2)

/-- The configuration with the exact `noalias` check. -/
def exact : SemCfg := { noaliasExact := true }

/-- **What `NoaliasViol` reads of a run**: the blocks of its `noalias` parameter marks, and each
content write to one of them, by its thread, with whether a root mark names its group (based on the
parameter). -/
def naSummary (L : List (Ev Event BAcc)) : List BlockId × List (Tid × Bool) :=
  let fences := L.filterMap fun
    | (_, .mem (.fence (md, _, _))) => some md
    | _ => none
  let nas := fences.filterMap fun md =>
    (parOfLoc md.md md.acc).bind fun (b, _, _, x) => if x.noalias then some b else none
  let roots := fences.filterMap fun md => (rootOfLoc md.md md.acc).map (·.2.2.2)
  (nas, L.filterMap fun
    | (t, .mem (.write c _ (md, _, _))) =>
      if nas.contains c.1 && decide (c.2 < recBase) then some (t, roots.contains md.grp) else none
    | _ => none)

/-- **What `NofreeobjViol` reads of a run**: the blocks of its `nofreeobj` parameter marks, and each
free of one of them (its end byte written gone, `freedOf`), by its thread. -/
def nfoSummary (L : List (Ev Event BAcc)) : List BlockId × List Tid :=
  let nfos := L.filterMap fun
    | (_, .mem (.fence (md, _, _))) =>
      (parOfLoc md.md md.acc).bind fun (b, _, _, x) => if x.nofreeobj then some b else none
    | _ => none
  (nfos, L.filterMap fun
    | (t, .mem (.write c v _)) =>
      if nfos.contains c.1 && c.2 == recBase + 1 && endFrees v then some t else none
    | _ => none)

-- What the clauses read: T1 and T2 log one `noalias` parameter mark; `@g` is written by the
-- setup, by the call through its parameter (based) and by the worker through `@g` (not based).
#guard [runSlim exact (include_str "../xthread/t1_noalias_during.ll"),
    runSlim exact (include_str "../xthread/t2_noalias_after.ll")].all fun r =>
  r.1 == "exit 2" && (naSummary r.2).1.length == 1 &&
    (naSummary r.2).2 == [([], false), ([], true), ([0], false)]
-- T4 and T4b log one `nofreeobj` parameter mark, and the worker frees its object.
#guard [runSlim {} (include_str "../xthread/t4_nofreeobj_during.ll"),
    runSlim {} (include_str "../xthread/t4b_nofreeobj_after.ll")].all fun r =>
  r.1 == "exit 0" && (nfoSummary r.2).1.length == 1 && (nfoSummary r.2).2 == [[0]]
-- The verdicts on the graph: during the call, violated; after it, not.
#guard xviolRun exact (include_str "../xthread/t1_noalias_during.ll") == ("exit 2", true)
#guard xviolRun exact (include_str "../xthread/t2_noalias_after.ll") == ("exit 2", false)
#guard xviolRun {} (include_str "../xthread/t4_nofreeobj_during.ll") == ("exit 0", true)
#guard xviolRun {} (include_str "../xthread/t4b_nofreeobj_after.ll") == ("exit 0", false)
-- T3: the worker's store through the captured argument while the call runs is defined: the
-- worker's step counts the call, which it does not see, live (`HeapReg.unseenActs`), and the graph
-- orders the store before the call's exit.
#guard xviolRun {} (include_str "../xthread/t3_captures_during.ll") == ("exit 3", false)
-- T3b: the same store after the call: the step lets it through as well, and the graph finds it
-- after the exit (`CapturesViol`).
#guard xviolRun {} (include_str "../xthread/t3b_captures_after.ll") == ("exit 3", true)

/-- The marks of a run's log: its parameter marks' clauses, and its root marks' keeps. -/
def markSummary (L : List (Ev Event BAcc)) : List XAttrs × List Keep :=
  let fences := L.filterMap fun
    | (_, .mem (.fence (md, _, _))) => some md
    | _ => none
  (fences.filterMap fun md => (parOfLoc md.md md.acc).map (·.2.2.2),
    fences.filterMap fun md => (rootOfLoc md.md md.acc).map (·.2.2.1))

-- Runs that judge a parameter's `nofree` and `captures`: at `-O2` the workers of `results`,
-- `retval` and `static_init` take a `nofree readnone captures(none)` parameter; their runs log a
-- `nofree` parameter mark per call and a root mark keeping nothing per access through it, and
-- their graphs violate neither clause.
#guard [(include_str "../threads/ll/results.O2.ll", 4, 8),
    (include_str "../threads/ll/retval.O2.ll", 1, 2),
    (include_str "../threads/ll/static_init.O2.ll", 2, 4)].all fun (src, np, nr) =>
  let r := runSlim {} src
  let ms := markSummary r.2
  ms.1.length == np && ms.1.all (·.nofree) && ms.2.length == nr && ms.2.all (· == .none) &&
    !xviolFast r.2

/-! ## The step's own checks -/

open LLVM2Lean.Tests.IR.Concurrency.Xthread (nofreeOthers exemptOthers naFreeSeq naFreeSeqNoAccess
  naFreeSeqBased nofreeOthersWhy exemptOthersWhy naFreeSeqDeref nofreeObjOthers nofreeGlobal
  exemptOthersWrite exemptOthersOob roundTrip nofreeViaCall noaliasViaCall naFreeOther
  nofreeDoubleOthers nofreeOthersInner nofreeOthersDelete exemptOthersMisaligned exemptOthersFreed)

-- Another thread's block: `unsupported`, for a function's `nofree` (a valid free that only it
-- forbids, UB by LLVM's reading where the heap places the block, but whether another thread's block
-- existed before the call it cannot tell: `StG.freeAgeUnknown`, noted for the step's end) and for
-- `memory(...)`, a read under `memory(write)` included; an exact
-- rule decides first (a `nofreeobj` parameter, an access past the block), and a global's free is
-- the free's own UB (`Mem.free`).
#guard (runSlim {} nofreeOthers).1 == s!"unsupported in 0: {nofreeOthersWhy}"
#guard (runSlim {} exemptOthers).1 == s!"unsupported in 0: {exemptOthersWhy}"
#guard (runSlim {} exemptOthersWrite).1 == s!"unsupported in 0: {exemptOthersWhy}"
#guard (runSlim {} nofreeObjOthers).1 ==
  "ub in 0: nofreeobj: a free of a nofreeobj parameter's object during the call"
#guard (runSlim {} nofreeGlobal).1 == "ub in 1: free of memory not allocated by this allocator family"
-- A double free after another thread's free, an inner pointer, under a function's `nofree`: the
-- free request's own UB first (its log check), then only the `unsupported`. `operator delete` of
-- `malloc`'s block is UB (another family: `operator delete`'s precondition, C++
-- [new.delete.single]), before the function's `nofree`.
#guard (runSlim {} nofreeDoubleOthers).1 == "ub in 0: double free"
#guard ((runSlim {} nofreeOthersInner).1.take 8) == "ub in 0:"
#guard ((runSlim {} nofreeOthersDelete).1.take 8) == "ub in 0:"
#guard ((runSlim {} exemptOthersOob).1.take 8) == "ub in 0:"
-- The exemption's refusal comes at the step's end: another thread's stack block read misaligned
-- is UB by the access's own check (it was `unsupported`, the refusal first). After the block's
-- frame was popped the block is dead, not freed: its read is no UB, and over the guessing heap it
-- is `unsupported` at once (`deadReadMsg`: a step cannot tell whether an alive block took its
-- addresses), before the exemption's refusal.
#guard (runSlim {} exemptOthersMisaligned).1 == "ub in 0: misaligned access"
#guard (runSlim {} exemptOthersFreed).1 == s!"unsupported in 0: {deadReadMsg}"
-- A free not based on an exact `noalias` parameter after a read through it, or with its
-- `dereferenceable` implied read; not without the access, through the parameter, or at the
-- relaxed configuration (`SemCfg.relaxed`).
#guard [naFreeSeq, naFreeSeqDeref].all fun src => (runSlim exact src).1 ==
  "ub in 0: noalias: a free, not through the parameter, of an object the call accessed through it"
#guard [(exact, naFreeSeqNoAccess), (exact, naFreeSeqBased), (SemCfg.relaxed, naFreeSeq),
    (SemCfg.relaxed, naFreeSeqDeref)].all
  fun (c, src) => (runSlim c src).1 == "stop"

/-! ## The hook's `bindRoots` half: other threads' roots kept through a rooted call -/

-- The worker frees `main`'s `nofree` argument through a callee whose parameter gets a root: the
-- free stays based on `%p`, a violation the graph finds (`ParamNofreeViol`); a store through
-- `main`'s exact `noalias` argument in such a callee stays based on it, no violation; a round trip
-- through the worker's rooted call back to `main`'s free is UB at the free.
#guard xviolRun {} nofreeViaCall == ("exit 0", true)
#guard xviolRun exact noaliasViaCall == ("exit 2", false)
#guard (runSlim {} roundTrip).1 ==
  "ub in 0: nofree: a free through a pointer based on a nofree parameter during the call"
-- Another thread's free of a `noalias` call's object the call read through its parameter: the
-- worker's step does not see the call, the graph does (`NaFree`).
#guard xviolRun exact naFreeOther == ("exit 0", true)
#guard xviolRun SemCfg.relaxed naFreeOther == ("exit 0", false)

/-! ## An external call over the guessing heap: the boundary checks before the refusal

The guessing heap does not give the environment the whole memory, so an external call is
`unsupported` (`envWholeMemRefusal`); the first step's boundary checks come first (`EnvModel.step`,
`EnvFrame.step`): a poison argument of a `noundef` parameter is UB there too. -/

/-- `main` calls an external function with a `noundef` parameter on `arg`. -/
def extNoundef (arg : String) : String := s!"
declare void @ext(i32 noundef)
define i32 @main() \{
  call void @ext(i32 {arg})
  ret i32 0
}"

#guard (runSlim {} (extNoundef "poison")).1 == "ub in 0: argument 0 violates noundef"
#guard (runSlim {} (extNoundef "1")).1 ==
  "unsupported in 0: call to external @ext: the heap is not the whole memory"

end LLVM2Lean.Tests.IR.Concurrency.Bind.XThread
