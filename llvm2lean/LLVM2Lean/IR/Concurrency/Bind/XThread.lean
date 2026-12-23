import LLVM2Lean.IR.Concurrency.Bind.Nofree

/-!
# A parameter's clauses across threads, judged on the graph

(docs: threads and GPU launches, "Activations bounded by happens-before")

LangRef judges four clauses of a parameter on every thread's accesses and frees, not on the
activation's own thread alone:
* **`noalias`** (`LangRef c46feed:1510-1527`): a location modified during the call is not accessed
  both through pointers based on the argument and through pointers not based on it; "this also
  applies to accesses from other threads, unless they happen-before function entry, or function
  exit happens-before them";
* **`nofreeobj`** (`:1592-1606`): "any free of the underlying object must happen-before function
  entry or function exit must happen-before the free";
* **`nofree`** (`:1578-1590`): the object cannot be freed through a pointer based on the argument
  until the function returns, "frees of the pointer on other threads" included "if the free
  happens-before the function return";
* **`captures`** (`:1542-1545`): an access through a pointer based on the argument "after the
  function returns" is UB when the provenance is not captured (a store, under `read_provenance`).

A thread's step sees its own activations only, so over the guessing heap (`Bind/Guess.lean`) the
step judges each clause on the activation's own thread, and the other threads' accesses and frees
are judged here, on the graph of the whole run. A violation completes at an event concurrent with
the call, and a call that never returns has the UB too, so no verdict drawn at one event of the
activation could judge it (the `nofree` verdict of `Bind/Nofree.lean` can, its condition being in
the exit's past). The clauses are **UB of the graph**, as a data race is under a binding whose
races are UB (`Binding.Behaves.race`): no event draws a verdict, and LLVM's safety judgement asks
that no consistent run's graph violates one (`NoXViol`, `Bind/Judge.lean`).

**The marks** (`Bind/Guess.lean` logs them): no-op fences at mode `.na` with a location of size
zero, as the allocation marker and the `nofree` entry and exit are (`Bind/Live.lean`,
`Bind/Nofree.lean`, offsets `0` to `3`): they order nothing and never race. They take offsets from
`4` on, so no other decoder reads them:
* **the window's entry and exit** of a rooted activation (one whose parameters `bindRoots` rooted):
  its id at offset `4` and `5` (`winEntryLoc`, `winExitLoc`); activation ids are unique across
  threads (`threadActBase`), so an id names one activation of the run;
* **a parameter mark** per parameter with a cross-thread clause (`XAttrs`: exact `noalias`,
  `nofree`, `nofreeobj`, and the implied read of an exact `noalias` parameter's `dereferenceable`),
  after the entry: the argument's block, and at an offset `≡ 0 (mod 4)`
  from `8` the clauses, the parameter's index and the activation (`parLoc`);
* **a root mark** per `arg a i k` root of the pointer of an access or a free, for each group the
  request took: the group in the block field, and at an offset `≡ 1 (mod 4)` from `9` the keep `k`,
  the parameter's index and the activation `a` (`rootLoc`). The index and the activation are one
  number (`pow2Odd`), decoded in as many halvings as the index. A request's accesses share no
  group with another request's, of any thread (`grpOf_inj`), so the group names them: an event is
  **based on** parameter `i` of activation `a` when a root mark names `(a, i)` and its group
  (`Based`). The heap's own writes, the poison the semantics writes over `initializes` and
  `dead_on_*` bytes, take a root mark of activation `0`, which no activation has (`Policy`);
* **the window's entry and exit of every activation of a defined function**, rooted or not, which
  the check of GlobalOpt's localization reads (`Bind/LocViol.lean`): the window's id, counted per
  thread, in the block field, the function at an offset `≡ 2 (mod 4)` from `6` for the entry
  (`fnWinEntryLoc`), offset `7` for the exit (`fnWinExitLoc`);
* **the kept mark** of a global the localization refusal exempts (`Module.locKept`), after its
  allocation's marker: the global's block, at offset `15` (`keptLoc`), which the same check reads.

**The window** (`During`): an event happens during activation `a` when `a`'s entry is in the
graph, the event does not happen before the entry and the exit, if in the graph, does not happen
before the event: on `a`'s thread the events between the two in program order, on another LangRef's
"unless they happen-before function entry, or function exit happens-before them".

**The violations** (an access is to a content byte, below `recBase`; `noalias`'s to the argument's
block, which every pointer based on the argument has):
* `NoaliasViol`: three accesses during the call to one byte, one based on the parameter, one not,
  one a write, not all of the activation's own thread (one event may play two parts, as the step's
  shadow `naAccess` lets it; the activation's own triples are its step's), neither the unbased one
  nor the write one of the heap's own writes, which the step's shadow does not count either; or a
  free of the block not based on the parameter during the call while the call accesses it through
  the parameter, a logged access or the implied read of `dereferenceable` (LangRef
  `c46feed:1608-1616`), on any thread (the step's shadow judges its own thread's,
  `Act.paramForbidsFree`);
* `NofreeobjViol`: a free of the block during the call, of any kind (`freedOf`: `free`, the end of
  a thread's stack at `pthread_exit`; a frame's pop, `llvm.stackrestore` and a `byval` copy's end
  leave their blocks dead and free nothing);
* `ParamNofreeViol`: a free of the block based on the parameter that happens before the exit and
  not before the entry;
* `CapturesViol`: an access based on the parameter whose root keeps less than `all` that does not
  happen before the exit, a write if it keeps `read`.

**What the clauses need of the step.** `Based` reads the root marks, so each clause but
`nofreeobj` is exact only when every pointer based on the argument carries its root. Over the
guessing heap a thread's step sees its own activations only; the ones it does not see, which a
pointer's roots name, it counts live (`HeapReg.unseenActs`, `StG.liveActsFor`, at the thread part
the ids outside the thread's own space, `GThread.ownAct`): it keeps their roots on a pointer it
passes to a rooted call (`Ptr.pruneRoots`) and reports no access through their `captures` roots
(`rootsForbid`), which this judgement judges. So a pointer that makes a round trip through another
thread's rooted call comes back based on the parameter, and the step judges the rooting attributes
of its own thread's activations (`readonly`, `writeonly`, `readnone`, `initializes`, `memory(...)`'s
`argmem`) as on one thread. Under `SemCfg.noaliasExact` the step drops no root at all, its own
ended calls' included (`HeapReg.unseenActs` with `all`), so a pointer another thread may use
unordered with a call's exit stays based on the call's parameter for `NoaliasViol`; at
`SemCfg.relaxed` `noalias` is not judged, and a free through a pointer derived after a call's exit
cannot happen before that exit but through a `po ∪ rf` cycle, so dropping an ended call's root
changes no other clause's verdict. Not yet read: a `dereferenceable` parameter's implied read (LangRef's
example of an access through a `noalias` pointer), which no step logs, on one thread as on
several.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

/-! ## The marks -/

/-- **The code of a root's keep** in a root mark. -/
def Keep.code : Keep → Nat
  | .none => 0
  | .read => 1
  | .all => 2

/-- The keep of a code (`Keep.ofCode_code`). -/
def Keep.ofCode : Nat → Keep
  | 0 => .none
  | 1 => .read
  | _ => .all

@[simp] theorem Keep.ofCode_code (k : Keep) : Keep.ofCode k.code = k := by cases k <;> rfl

/-- **A parameter's clauses across threads**, which its parameter mark names: exact `noalias` (the
shadow the step keeps under `SemCfg.noaliasExact`), `nofree`, `nofreeobj`; `derefRead`: the exact
`noalias` parameter is `dereferenceable`, so the call accesses the object through it from its entry
(`ParamShadow.derefRead`, the attribute's implied read, `LangRef c46feed:1613-1616`). -/
structure XAttrs where
  noalias : Bool := false
  nofree : Bool := false
  nofreeobj : Bool := false
  derefRead : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The code of a parameter's clauses: one bit each. -/
def XAttrs.code (x : XAttrs) : Nat :=
  x.noalias.toNat + 2 * x.nofree.toNat + 4 * x.nofreeobj.toNat + 8 * x.derefRead.toNat

/-- The clauses of a code (`XAttrs.ofCode_code`). -/
def XAttrs.ofCode (n : Nat) : XAttrs :=
  ⟨n % 2 == 1, n / 2 % 2 == 1, n / 4 % 2 == 1, n / 8 % 2 == 1⟩

@[simp] theorem XAttrs.ofCode_code (x : XAttrs) : XAttrs.ofCode x.code = x := by
  obtain ⟨a, b, c, d⟩ := x
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Whether a parameter has a clause judged across threads. -/
def XAttrs.any (x : XAttrs) : Bool := x.noalias || x.nofree || x.nofreeobj

/-- **The location of the window's entry of activation `a`**: its id at offset `4`. -/
def winEntryLoc (a : Nat) : AccLoc := { blk := a, off := 4, size := 0 }

/-- **The location of the window's exit of activation `a`**: its id at offset `5`. -/
def winExitLoc (a : Nat) : AccLoc := { blk := a, off := 5, size := 0 }

/-- **The location of the entry of window `w` of the defined function `f`**: the window's id in the
block field, the function at an offset `≡ 2 (mod 4)` from `6`. Every activation of a defined
function logs one at its frame's push (`gPush`), whether or not it is rooted; window ids count per
thread from `1` (`GThread.nwin`), so a window is named by its thread and its id
(`Bind/LocViol.lean`). -/
def fnWinEntryLoc (w : Nat) (f : FnId) : AccLoc := { blk := w, off := 6 + 4 * f, size := 0 }

/-- **The location of the exit of window `w`** of a defined function: its id at offset `7`, logged
at the activation's exit (`gExit`). -/
def fnWinExitLoc (w : Nat) : AccLoc := { blk := w, off := 7, size := 0 }

/-- **The location of block `b`'s kept mark**, logged after the allocation of a global the
localization refusal exempts (`Module.locKept`, `gKeptMark`): the block at offset `15`. -/
def keptLoc (b : BlockId) : AccLoc := { blk := b, off := 15, size := 0 }

/-- **A pair of naturals as one**, `2 ^ i * (2 * a + 1)`, decoded by its trailing zeros
(`unPow2`) in `i + 1` halvings, whatever the size of `a`: the group numbers a root mark carries are
large, and Cantor's decoder (`Tid.unpair`) walks the diagonals up to them. -/
def pow2Odd (i a : Nat) : Nat := 2 ^ i * (2 * a + 1)

/-- The decoder of `pow2Odd` from `n` halvings (at most `f` of them), `i` counted so far. -/
def unPow2Aux : Nat → Nat → Nat → Nat × Nat
  | 0, _, i => (i, 0)
  | f + 1, n, i => if n % 2 = 0 ∧ n ≠ 0 then unPow2Aux f (n / 2) (i + 1) else (i, n / 2)

/-- **The pair `pow2Odd` codes** (`unPow2_pow2Odd`): its trailing zeros, and the half of its odd
part. -/
def unPow2 (n : Nat) : Nat × Nat := unPow2Aux n n 0

theorem unPow2Aux_pow2Odd (a : Nat) :
    ∀ i f j, i < f → unPow2Aux f (pow2Odd i a) j = (j + i, a)
  | 0, f + 1, j, _ => by
    have h1 : (2 ^ 0 * (2 * a + 1)) % 2 = 1 := by simp <;> omega
    simp only [unPow2Aux, pow2Odd, h1]
    simp <;> omega
  | i + 1, f + 1, j, h => by
    have he : 2 ^ (i + 1) * (2 * a + 1) = 2 * (2 ^ i * (2 * a + 1)) := by
      rw [Nat.pow_succ]; ac_rfl
    have hp : 0 < 2 ^ i * (2 * a + 1) := Nat.mul_pos (Nat.two_pow_pos i) (by omega)
    have h1 : (2 ^ (i + 1) * (2 * a + 1)) % 2 = 0 := by rw [he]; simp
    have h2 : 2 ^ (i + 1) * (2 * a + 1) ≠ 0 := by rw [he]; omega
    have h3 : 2 ^ (i + 1) * (2 * a + 1) / 2 = pow2Odd i a := by rw [he]; simp [pow2Odd]
    have ih := unPow2Aux_pow2Odd a i f (j + 1) (by omega)
    simp only [pow2Odd] at ih h3
    simp only [unPow2Aux, pow2Odd, h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, h3, ih]
    simp <;> omega

theorem lt_pow2Odd (i a : Nat) : i < pow2Odd i a := by
  have h1 : i < 2 ^ i := Nat.lt_two_pow_self
  have h2 : 2 ^ i ≤ 2 ^ i * (2 * a + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold pow2Odd; omega

@[simp] theorem unPow2_pow2Odd (i a : Nat) : unPow2 (pow2Odd i a) = (i, a) := by
  have := unPow2Aux_pow2Odd a i (pow2Odd i a) 0 (lt_pow2Odd i a)
  simpa [unPow2] using this

theorem XAttrs.code_lt (x : XAttrs) : x.code < 16 := by
  obtain ⟨a, b, c, d⟩ := x
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem Keep.code_lt (k : Keep) : k.code < 3 := by cases k <;> decide

/-- **The location of the mark of parameter `i` of activation `a`**, whose argument's block is `b`
and whose clauses are `x`. -/
def parLoc (b : BlockId) (a i : Nat) (x : XAttrs) : AccLoc :=
  { blk := b, off := 8 + 4 * (x.code + 16 * pow2Odd i a), size := 0 }

/-- **The location of a root mark**: the request's accesses in group `g` are based on parameter `i`
of activation `a`, through a root that keeps `k`. -/
def rootLoc (a i : Nat) (k : Keep) (g : Nat) : AccLoc :=
  { blk := g, off := 9 + 4 * (k.code + 3 * pow2Odd i a), size := 0 }

/-- The activation whose window a fence enters, if any. -/
def winEntryOfLoc (m : AccMode) (x : AccLoc) : Option Nat :=
  if m = .na ∧ x.size = 0 ∧ x.off = 4 then some x.blk else none

/-- The activation whose window a fence exits, if any. -/
def winExitOfLoc (m : AccMode) (x : AccLoc) : Option Nat :=
  if m = .na ∧ x.size = 0 ∧ x.off = 5 then some x.blk else none

/-- The window of a defined function whose entry a fence marks, if any: its id and the function. -/
def fnWinEntryOfLoc (m : AccMode) (x : AccLoc) : Option (Nat × FnId) :=
  if m = .na ∧ x.size = 0 ∧ 6 ≤ x.off ∧ x.off % 4 = 2 then some (x.blk, (x.off - 6) / 4) else none

/-- The window of a defined function whose exit a fence marks, if any. -/
def fnWinExitOfLoc (m : AccMode) (x : AccLoc) : Option Nat :=
  if m = .na ∧ x.size = 0 ∧ x.off = 7 then some x.blk else none

/-- The block whose kept mark a fence is, if any. -/
def keptOfLoc (m : AccMode) (x : AccLoc) : Option BlockId :=
  if m = .na ∧ x.size = 0 ∧ x.off = 15 then some x.blk else none

/-- The parameter a fence marks, if any: the argument's block, the activation, the index, the
clauses. -/
def parOfLoc (m : AccMode) (x : AccLoc) : Option (BlockId × Nat × Nat × XAttrs) :=
  if m = .na ∧ x.size = 0 ∧ 8 ≤ x.off ∧ x.off % 4 = 0 then
    let q := (x.off - 8) / 4
    let p := unPow2 (q / 16)
    some (x.blk, p.2, p.1, XAttrs.ofCode (q % 16))
  else none

/-- The root a fence marks, if any: the activation, the parameter's index, the keep, the group. -/
def rootOfLoc (m : AccMode) (x : AccLoc) : Option (Nat × Nat × Keep × Nat) :=
  if m = .na ∧ x.size = 0 ∧ 8 ≤ x.off ∧ x.off % 4 = 1 then
    let q := (x.off - 9) / 4
    let p := unPow2 (q / 3)
    some (p.2, p.1, Keep.ofCode (q % 3), x.blk)
  else none

@[simp] theorem winEntryOfLoc_winEntryLoc (a : Nat) : winEntryOfLoc .na (winEntryLoc a) = some a := by
  simp [winEntryOfLoc, winEntryLoc]

@[simp] theorem winExitOfLoc_winExitLoc (a : Nat) : winExitOfLoc .na (winExitLoc a) = some a := by
  simp [winExitOfLoc, winExitLoc]

@[simp] theorem fnWinEntryOfLoc_fnWinEntryLoc (w : Nat) (f : FnId) :
    fnWinEntryOfLoc .na (fnWinEntryLoc w f) = some (w, f) := by
  simp only [fnWinEntryOfLoc, fnWinEntryLoc]; simp <;> omega

@[simp] theorem fnWinExitOfLoc_fnWinExitLoc (w : Nat) :
    fnWinExitOfLoc .na (fnWinExitLoc w) = some w := by
  simp [fnWinExitOfLoc, fnWinExitLoc]

@[simp] theorem keptOfLoc_keptLoc (b : BlockId) : keptOfLoc .na (keptLoc b) = some b := by
  simp [keptOfLoc, keptLoc]

/-- **The windows' marks of defined functions name no other mark**: no rooted window (offsets `4`,
`5`), parameter (`≡ 0 (mod 4)`) or root (`≡ 1 (mod 4)`); and no allocation, `nofree` entry or exit
(`markOfLoc_of_four_le`, `entryOfLoc_of_four_le`, `exitOfLoc_of_four_le`). -/
theorem fnWinEntryLoc_others (w : Nat) (f : FnId) :
    winEntryOfLoc .na (fnWinEntryLoc w f) = none ∧ winExitOfLoc .na (fnWinEntryLoc w f) = none ∧
      parOfLoc .na (fnWinEntryLoc w f) = none ∧ rootOfLoc .na (fnWinEntryLoc w f) = none ∧
      fnWinExitOfLoc .na (fnWinEntryLoc w f) = none := by
  simp only [winEntryOfLoc, winExitOfLoc, parOfLoc, rootOfLoc, fnWinExitOfLoc, fnWinEntryLoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [ite_eq_right_iff]; intro h; simp only [true_and] at h; omega)

theorem fnWinExitLoc_others (w : Nat) :
    winEntryOfLoc .na (fnWinExitLoc w) = none ∧ winExitOfLoc .na (fnWinExitLoc w) = none ∧
      parOfLoc .na (fnWinExitLoc w) = none ∧ rootOfLoc .na (fnWinExitLoc w) = none ∧
      fnWinEntryOfLoc .na (fnWinExitLoc w) = none := by
  simp only [winEntryOfLoc, winExitOfLoc, parOfLoc, rootOfLoc, fnWinEntryOfLoc, fnWinExitLoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [ite_eq_right_iff]; intro h; simp only [true_and] at h; omega)

@[simp] theorem parOfLoc_parLoc (b : BlockId) (a i : Nat) (x : XAttrs) :
    parOfLoc .na (parLoc b a i x) = some (b, a, i, x) := by
  have hc := x.code_lt
  have h1 : (8 + 4 * (x.code + 16 * pow2Odd i a) - 8) / 4 = x.code + 16 * pow2Odd i a := by omega
  have h2 : (x.code + 16 * pow2Odd i a) / 16 = pow2Odd i a := by omega
  have h3 : (x.code + 16 * pow2Odd i a) % 16 = x.code := by omega
  simp only [parOfLoc, parLoc, h1, h2, h3, unPow2_pow2Odd, XAttrs.ofCode_code]
  simp <;> omega

@[simp] theorem rootOfLoc_rootLoc (a i : Nat) (k : Keep) (g : Nat) :
    rootOfLoc .na (rootLoc a i k g) = some (a, i, k, g) := by
  have hc := k.code_lt
  have h1 : (9 + 4 * (k.code + 3 * pow2Odd i a) - 9) / 4 = k.code + 3 * pow2Odd i a := by omega
  have h2 : (k.code + 3 * pow2Odd i a) / 3 = pow2Odd i a := by omega
  have h3 : (k.code + 3 * pow2Odd i a) % 3 = k.code := by omega
  simp only [rootOfLoc, rootLoc, h1, h2, h3, unPow2_pow2Odd, Keep.ofCode_code]
  simp <;> omega

/-- **The marks name no allocation, no `nofree` entry and no `nofree` exit**: the decoders of
`Bind/Live.lean` and `Bind/Nofree.lean` read offsets `0` to `3` only. -/
theorem markOfLoc_of_four_le {m : AccMode} {x : AccLoc} (h : 4 ≤ x.off) : markOfLoc m x = none := by
  simp only [markOfLoc]; split
  · rename_i hc; obtain ⟨-, h1, -⟩ := hc; omega
  · rfl

theorem entryOfLoc_of_four_le {m : AccMode} {x : AccLoc} (h : 4 ≤ x.off) :
    entryOfLoc m x = none := by
  simp only [entryOfLoc]; split
  · rename_i hc; obtain ⟨-, h1, -⟩ := hc; omega
  · rfl

theorem exitOfLoc_of_four_le {m : AccMode} {x : AccLoc} (h : 4 ≤ x.off) : exitOfLoc m x = none := by
  simp only [exitOfLoc]; split
  · rename_i hc; obtain ⟨-, -, h1⟩ := hc; omega
  · rfl

/-! ## The marks on a graph -/

variable {O : Type} (G : Graph ByteMode ByteLoc Byte O)

/-- The mode and location of fence `e`, if it is one. -/
def fenceAt (e : Eid) : Option (AccMode × AccLoc) :=
  match G.lab e with
  | some (.fence md) => some (md.md, md.acc)
  | _ => none

/-- **The activation whose window event `e` enters.** -/
def winEntryOf (e : Eid) : Option Nat := (fenceAt G e).bind fun p => winEntryOfLoc p.1 p.2

/-- **The activation whose window event `e` exits.** -/
def winExitOf (e : Eid) : Option Nat := (fenceAt G e).bind fun p => winExitOfLoc p.1 p.2

/-- **The window of a defined function whose entry event `e` marks**: its id and the function. -/
def fnWinEntryOf (e : Eid) : Option (Nat × FnId) :=
  (fenceAt G e).bind fun p => fnWinEntryOfLoc p.1 p.2

/-- **The window of a defined function whose exit event `e` marks.** -/
def fnWinExitOf (e : Eid) : Option Nat := (fenceAt G e).bind fun p => fnWinExitOfLoc p.1 p.2

/-- **The block whose kept mark event `e` is** (`keptLoc`). -/
def keptOf (e : Eid) : Option BlockId := (fenceAt G e).bind fun p => keptOfLoc p.1 p.2

/-- **The parameter event `e` marks**: the argument's block, the activation, the index, the
clauses. -/
def parOf (e : Eid) : Option (BlockId × Nat × Nat × XAttrs) :=
  (fenceAt G e).bind fun p => parOfLoc p.1 p.2

/-- **The root event `e` marks**: the activation, the parameter's index, the keep, the group. -/
def rootOf (e : Eid) : Option (Nat × Nat × Keep × Nat) :=
  (fenceAt G e).bind fun p => rootOfLoc p.1 p.2

/-- **The group of an access or a fence.** -/
def grpOfEv (e : Eid) : Option Nat :=
  match G.lab e with
  | some (.rd md _ _) | some (.wr md _ _) | some (.upd md _ _ _) | some (.fence md) => some md.grp
  | _ => none

/-- **An access to a content byte** (below the liveness bytes, `recBase`): the byte and whether the
access writes. -/
def contentAcc (e : Eid) : Option (ByteLoc × Bool) :=
  match G.lab e with
  | some (.rd _ c _) => if c.2 < recBase then some (c, false) else none
  | some (.wr _ c _) | some (.upd _ c _ _) => if c.2 < recBase then some (c, true) else none
  | _ => none

/-- Root mark `m` names parameter `i` of activation `a` and the group of `e`. -/
def RootNames (a i : Nat) (e m : Eid) : Prop :=
  match rootOf G m, grpOfEv G e with
  | some (a', i', _, g), some g' => a' = a ∧ i' = i ∧ g = g'
  | _, _ => False

/-- **Event `e` is based on parameter `i` of activation `a`**: a root mark names them and `e`'s
group. -/
def Based (a i : Nat) (e : Eid) : Prop := ∃ m ∈ G.events, RootNames G a i e m

/-- **Event `e` is one of the heap's own writes**, the poison the semantics writes over
`initializes` and `dead_on_*` bytes: a root mark of activation `0`, which no activation has, names
its group (`CReq.rootMarks`). No clause counts it as an access of the program, as the step's
shadow does not (`naAccess`). -/
def Policy (e : Eid) : Prop := Based G 0 0 e

/-- **Event `e` happens during activation `a`** under `hb`: `a`'s window entry `n` is in the graph,
`e` does not happen before `n`, and no window exit of `a` happens before `e`. -/
def During (hb : Rel) (a : Nat) (e : Eid) : Prop :=
  (∃ n ∈ G.events, winEntryOf G n = some a ∧ ¬ hb e n) ∧
    ∀ x ∈ G.events, winExitOf G x = some a → ¬ hb x e

/-! ## The violations -/

/-- Accesses `e₁ e₂ e₃` to one content byte of block `b` during activation `a`, not all three of
thread `t` (the activation's own, whose triples its step's shadow judges, `naAccess`): `e₁` based
on parameter `i`, `e₂` not, `e₃` a write, neither `e₂` nor `e₃` one of the heap's own writes
(`Policy`). -/
def NaTriple (hb : Rel) (t : Nat) (b : BlockId) (a i : Nat) (e₁ e₂ e₃ : Eid) : Prop :=
  match contentAcc G e₁, contentAcc G e₂, contentAcc G e₃ with
  | some (c₁, _), some (c₂, _), some (c₃, w₃) =>
    c₁.1 = b ∧ c₂ = c₁ ∧ c₃ = c₁ ∧ w₃ = true ∧ ¬ (e₁.tid = t ∧ e₂.tid = t ∧ e₃.tid = t) ∧
      During G hb a e₁ ∧ During G hb a e₂ ∧ During G hb a e₃ ∧ Based G a i e₁ ∧ ¬ Based G a i e₂ ∧
      ¬ Policy G e₂ ∧ ¬ Policy G e₃
  | _, _, _ => False

/-- A free `f` of block `b` during activation `a`, not based on parameter `i`, and an access `e`
based on it to a content byte of `b` during `a`. -/
def NaFree (hb : Rel) (b : BlockId) (a i : Nat) (f e : Eid) : Prop :=
  match contentAcc G e with
  | some (c, _) =>
    c.1 = b ∧ freedOf G f = some b ∧ During G hb a f ∧ ¬ Based G a i f ∧ During G hb a e ∧
      Based G a i e
  | none => False

/-- A free `f` of block `b` during activation `a`, not based on parameter `i`: with the parameter's
implied read (`XAttrs.derefRead`), the call accesses the object through it from its entry. -/
def NaFreeImplied (hb : Rel) (b : BlockId) (a i : Nat) (f : Eid) : Prop :=
  freedOf G f = some b ∧ During G hb a f ∧ ¬ Based G a i f

/-- The parameter that `p` marks is exactly `noalias` and three accesses violate it, or a free not
based on it while the call accesses the object through it (a logged access, or the implied read of
`dereferenceable`). -/
def NoaliasAt (hb : Rel) (p : Eid) : Prop :=
  match parOf G p with
  | some (b, a, i, x) => x.noalias = true ∧
      ((∃ e₁ ∈ G.events, ∃ e₂ ∈ G.events, ∃ e₃ ∈ G.events, NaTriple G hb p.tid b a i e₁ e₂ e₃) ∨
        (∃ f ∈ G.events, ∃ e ∈ G.events, NaFree G hb b a i f e) ∨
        x.derefRead = true ∧ ∃ f ∈ G.events, NaFreeImplied G hb b a i f)
  | none => False

/-- **`noalias` violated across threads** (exact mode): three accesses during the call to one byte
of the argument's block, one based on the parameter, one not, one a write, not all of the
activation's own thread; or a free of the block not based on the parameter during the call, which
accesses the object through the parameter, by a logged access or by the implied read of
`dereferenceable` (LangRef `c46feed:1608-1616`: `nofree` and `noalias` do not imply `nofreeobj`
"as long as the object is never accessed through the `noalias` pointer", and do "if such an access
exists, for example in the form of the implied read of a `dereferenceable` attribute"). The
implied read counts for the free only, where LangRef names it; a triple needs logged accesses. -/
def NoaliasViol (hb : Rel) : Prop := ∃ p ∈ G.events, NoaliasAt G hb p

/-- The parameter that `p` marks is `nofreeobj` and a free of its block happens during the call. -/
def NofreeobjAt (hb : Rel) (p : Eid) : Prop :=
  match parOf G p with
  | some (b, a, _, x) => x.nofreeobj = true ∧ ∃ f ∈ G.events, freedOf G f = some b ∧ During G hb a f
  | none => False

/-- **`nofreeobj` violated**: a free of the argument's object, of any kind, during the call. -/
def NofreeobjViol (hb : Rel) : Prop := ∃ p ∈ G.events, NofreeobjAt G hb p

/-- Free `f`, of the object of parameter `i` of activation `a` entered at `n` and exited at `x`,
counts for the parameter's `nofree`: based on the parameter, happening before the exit and not
before the entry. -/
def NofreeFree (hb : Rel) (a i : Nat) (f n x : Eid) : Prop :=
  winEntryOf G n = some a ∧ winExitOf G x = some a ∧ Based G a i f ∧ hb f x ∧ ¬ hb f n

/-- The parameter that `p` marks is `nofree` and a free of its object counts against it. -/
def ParamNofreeAt (hb : Rel) (p : Eid) : Prop :=
  match parOf G p with
  | some (b, a, i, x) => x.nofree = true ∧
      ∃ f ∈ G.events, freedOf G f = some b ∧ ∃ n ∈ G.events, ∃ x ∈ G.events, NofreeFree G hb a i f n x
  | none => False

/-- **A parameter's `nofree` violated across threads**: a free of the argument's object, based on
the parameter, that happens before the return and not before the entry. -/
def ParamNofreeViol (hb : Rel) : Prop := ∃ p ∈ G.events, ParamNofreeAt G hb p

/-- Access `e` through the root that `m` marks, keeping less than `all`, does not happen before the
exit `x` of the root's activation (a write, when it keeps `read`). -/
def CapturesAt (hb : Rel) (m e x : Eid) : Prop :=
  match rootOf G m, grpOfEv G e, contentAcc G e with
  | some (a, _, k, g), some g', some (_, w) =>
    k ≠ .all ∧ g = g' ∧ (k = .none ∨ w = true) ∧ winExitOf G x = some a ∧ ¬ hb e x
  | _, _, _ => False

/-- **`captures` violated**: an access based on the parameter, through a root keeping less than
`all`, that does not happen before the return (a store, under `read_provenance`). An access that
does not happen before the return is after it in some interleaving (docs: threads and GPU launches,
"Activations bounded by happens-before"). -/
def CapturesViol (hb : Rel) : Prop := ∃ m ∈ G.events, ∃ e ∈ G.events, ∃ x ∈ G.events, CapturesAt G hb m e x

/-- **Some parameter's clause is violated across threads** on graph `G` under `hb`. -/
def XViol (hb : Rel) : Prop :=
  NoaliasViol G hb ∨ NofreeobjViol G hb ∨ ParamNofreeViol G hb ∨ CapturesViol G hb

/-! ## Decidability -/

section Dec

variable {hb : Rel} (hhb : ∀ a c, Decidable (hb a c))

/-- `Based` is decidable. -/
def decBased (a i : Nat) (e : Eid) : Decidable (Based G a i e) := by
  have : ∀ m, Decidable (RootNames G a i e m) := fun m => by
    unfold RootNames; split <;> infer_instance
  unfold Based; infer_instance

/-- `During` is decidable when `hb` is. -/
def decDuring (a : Nat) (e : Eid) : Decidable (During G hb a e) := by
  unfold During; infer_instance

/-- **`XViol` is decidable** when `hb` is. -/
def decXViol : Decidable (XViol G hb) := by
  have := fun a i e => decBased G a i e
  have := fun a e => decDuring G hhb a e
  have : ∀ e, Decidable (Policy G e) := fun e => decBased G 0 0 e
  have : ∀ t b a i e₁ e₂ e₃, Decidable (NaTriple G hb t b a i e₁ e₂ e₃) := fun _ _ _ _ _ _ _ => by
    unfold NaTriple; split <;> infer_instance
  have : ∀ b a i f e, Decidable (NaFree G hb b a i f e) := fun _ _ _ _ _ => by
    unfold NaFree; split <;> infer_instance
  have : ∀ b a i f, Decidable (NaFreeImplied G hb b a i f) := fun _ _ _ _ => by
    unfold NaFreeImplied; infer_instance
  have : ∀ p, Decidable (NoaliasAt G hb p) := fun _ => by
    unfold NoaliasAt; split <;> infer_instance
  have : ∀ p, Decidable (NofreeobjAt G hb p) := fun _ => by
    unfold NofreeobjAt; split <;> infer_instance
  have : ∀ a i f n x, Decidable (NofreeFree G hb a i f n x) := fun _ _ _ _ _ => by
    unfold NofreeFree; infer_instance
  have : ∀ p, Decidable (ParamNofreeAt G hb p) := fun _ => by
    unfold ParamNofreeAt; split <;> infer_instance
  have : ∀ m e x, Decidable (CapturesAt G hb m e x) := fun _ _ _ => by
    unfold CapturesAt; split <;> infer_instance
  unfold XViol NoaliasViol NofreeobjViol ParamNofreeViol CapturesViol; infer_instance

end Dec

/-! ## A graph with no marks -/

/-- **A graph with no parameter mark and no window exit has no violation**: `noalias`, `nofreeobj`
and a parameter's `nofree` name a parameter mark, `captures` a window exit. -/
theorem not_xviol_of_noMarks {hb : Rel} (hp : ∀ p ∈ G.events, parOf G p = none)
    (hx : ∀ x ∈ G.events, winExitOf G x = none) : ¬ XViol G hb := by
  unfold XViol NoaliasViol NofreeobjViol ParamNofreeViol CapturesViol
  rintro (⟨p, hp', h⟩ | ⟨p, hp', h⟩ | ⟨p, hp', h⟩ | ⟨m, hm, e, he, x, hx', h⟩)
  · unfold NoaliasAt at h; rw [hp p hp'] at h; exact h
  · unfold NofreeobjAt at h; rw [hp p hp'] at h; exact h
  · unfold ParamNofreeAt at h; rw [hp p hp'] at h; exact h
  · unfold CapturesAt at h
    split at h
    · exact absurd (h.2.2.2.1.symm.trans (hx x hx')) (by simp)
    · exact h

/-! ## On a binding's runs -/

variable {E : Type}

/-- **The graph of a log of an LLVM binding violates a parameter's clause across threads**, under
the model's happens-before. -/
def llvmXViol (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) (L : List (Ev E BAcc)) : Prop :=
  XViol ((llvmBinding sm race obs).graph L)
    ((llvmBinding sm race obs).model.hb ((llvmBinding sm race obs).graph L))

/-- **It is decidable** when the model's happens-before is. -/
def decLlvmXViol (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) (hhb : ∀ G a c, Decidable (sm.hb G a c)) (L : List (Ev E BAcc)) :
    Decidable (llvmXViol sm race obs L) :=
  decXViol _ (fun _ _ => hhb _ _ _)

end LLVM2Lean.IR
