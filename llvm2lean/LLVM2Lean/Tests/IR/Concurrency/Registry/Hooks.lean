import LLVM2Lean.IR.Concurrency.WithReg
import LLVM2Lean.IR.Sem.Step
import LLVM2Lean.IR.Sem.Callback
import LLVM2Lean.IR.Concurrency.ThreadLib

/-!
# Tests of the registry's hooks in the checks

(`LLVM2Lean/IR/Concurrency/WithReg.lean`, docs: threads and GPU launches, "Activations across
threads")

Thread `B`'s steps over the heap with the registry (`WithReg Nat Mem`), against a call of thread
`A` that the registry holds live:

* `noalias` (exact shadows, `SemCfg.noaliasExact`): `B`'s store to bytes `f` stored through its
  `noalias` parameter is UB (`checkEffect`, `checkEnvAccess`), through a pointer based on the
  parameter or to other bytes defined, and the bits of `B`'s access are written back into `A`'s
  entry;
* `nofreeobj`: `B`'s `free` of the object, and the end of `B`'s stack at `pthread_exit`
  (`freeThreadStack`), are UB while the call runs, defined once it ended; the pop of `B`'s frame
  that owns it ends its lifetime without freeing it, defined either way; the same for an exact
  `noalias` parameter that read the object; a parameter's `nofree` makes no free UB at once: under
  the clocks a free through a pointer based on the argument is kept for the call's return
  (`Reg.noteFree`), the pop of a frame (through no pointer) is not;
* `captures(none)`: `B`'s access through a root of `A`'s live call is defined (UB with `A`'s call
  ended, as on one thread), and `B`'s environment does not count it revoked;
* the bridges: on a registry without another thread's entry the hooks are the base heap's and the
  checks today's (`WithReg.checkForeign_own`, `WithReg.checkStackFree_own`, …), instantiated here.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Registry.Hooks

open LLVM2Lean FVM LLVM2Lean.IR
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- Thread `A`, which runs the calls. -/
abbrev tA : Nat := 0

/-- Thread `B`, which accesses and frees during them. -/
abbrev tB : Nat := 1

/-- A global of 16 bytes, `@g` (block 1). -/
def gMeta : BlockMeta := { size := 16, align := 8, addr := 0x1000, kind := .global, live := .alive }

/-- A stack object of 16 bytes of `B`'s frame (block 2). -/
def oMeta : BlockMeta := { size := 16, align := 8, addr := 0x2000, kind := .stack, live := .alive }

/-- `@g`'s block. -/
abbrev g : BlockId := 1

/-- `B`'s stack object's block. -/
abbrev o : BlockId := 2

/-- `B`'s memory: the null block, `@g`, and its stack object in its one frame. -/
def mB : Mem :=
  let m := ((Mem.empty.newBlock gMeta).2.newBlock oMeta).2
  { m with frames := [{ blks := [o], usedAt := 0 }] }

/-- A pointer to byte `off` of block `b` carrying the roots `tags`. -/
def ptr (b : BlockId) (off : BitVec 64) (tags : List Root := []) : Ptr := ⟨b, off, tags⟩

/-! ## `A`'s calls, as the registry holds them -/

/-- `f(ptr noalias %p)` (id `2`), `%p` into `@g`, after its store of 4 bytes at offset 0 through
`%p` (exact `noalias` shadow: modified, through the parameter). -/
def actF : Act :=
  { id := 2, params := [{ idx := 0, blk := g, noalias := true,
                          na := (List.range 4).map fun y => (y, ⟨true, false, true⟩) }] }

/-- `k(ptr nofreeobj %q)` (id `3`), `%q` to `B`'s stack object. -/
def actK : Act := { id := 3, params := [{ idx := 0, blk := o, nofreeobj := true }] }

/-- `h(ptr nofree %q)` (id `5`), `%q` to `B`'s stack object. -/
def actH : Act := { id := 5, params := [{ idx := 0, blk := o, nofree := true }] }

/-- `n(ptr noalias %q)` (id `6`), `%q` to `B`'s stack object, after its read of byte 0 through `%q`
(exact `noalias` shadow). -/
def actN : Act :=
  { id := 6,
    params := [{ idx := 0, blk := o, noalias := true, na := [(0, ⟨true, false, false⟩)] }] }

/-- `c(ptr captures(none) %r)` (id `4`), `%r` into `@g`: a root whose shadow restricts nothing, as
`bindRoots` makes it (every rooted parameter gets a shadow, `rootArgs`). -/
def actC : Act := { id := 4, params := [{ idx := 0, blk := g }] }

/-- The registry once `A` published its live calls `acts`. -/
def regOf (acts : List Act) : Reg Nat := (∅ : Reg Nat).publish tA acts

/-- `B`'s state over the heap with registry `r`; `tagged`: a root exists in the run (`B` got a
pointer with one), so `B`'s accesses take the checked path. The mark test of `memory(...)` is the
whole memory's (`ownFrames` off), which no check here reads. -/
def sB (r : Reg Nat) (tagged : Bool := true) : StG (WithReg Nat Mem) :=
  { mem := { base := mB, reg := r, self := tB, ownFrames := false }, tagged }

/-- The final state and result of a run at the zero oracle, if it terminates. -/
def runW {α : Type} (x : MG (WithReg Nat Mem) α) (s : StG (WithReg Nat Mem)) :
    Option (Except Outcome α × StG (WithReg Nat Mem)) :=
  match x.run Orc.zero s with
  | .ret _ r => some r
  | .div _ => none

def isUB {α β : Type} : Option (Except Outcome α × β) → Bool
  | some (.error (.ub _), _) => true
  | _ => false

def isOk {α β : Type} : Option (Except Outcome α × β) → Bool
  | some (.ok _, _) => true
  | _ => false

/-- `B`'s access of `n` bytes through `q` (a write when `w`), in state `s`. -/
def access (s : StG (WithReg Nat Mem)) (q : Ptr) (n : Nat) (w : Bool) :=
  runW (checkEffect (.val q) n w) s

/-! ## `noalias` across threads -/

-- `B` stores to `@g`'s first bytes, through `@g`, while `f` runs after its store through `%p`: UB
-- (LangRef `noalias`, "also applies to accesses from other threads").
#guard isUB (access (sB (regOf [actF])) (ptr g 0) 4 true)
-- The same with `B` untagged: the registry turns the fast path off (`HeapReg.quiet`).
#guard isUB (access (sB (regOf [actF]) false) (ptr g 0) 4 true)
-- `B` reads them: UB as well, the bytes being modified.
#guard isUB (access (sB (regOf [actF])) (ptr g 0) 4 false)
-- `B` stores through a pointer based on `%p`: defined.
#guard isOk (access (sB (regOf [actF])) (ptr g 0 [.arg 2 0 .all]) 4 true)
-- `B` stores to other bytes of `@g`: defined, and `f`'s entry records it (not based, modified).
#guard match access (sB (regOf [actF])) (ptr g 8) 4 true with
  | some (.ok _, s) =>
    s.mem.reg.entries.any fun e => e.act.params.any fun pr =>
      pr.na.any fun (y, b) => y == 8 && b.viaO && b.mod
  | _ => false
-- The same store with `f` ended (`A` published no call): defined, nothing recorded.
#guard match access (sB (regOf [])) (ptr g 0) 4 true with
  | some (.ok [], s) => s.mem.reg == regOf []
  | _ => false
-- `B`'s environment writes `@g`'s first bytes through a pointer it holds (no root): UB.
#guard isUB (runW (checkEnvAccess g [(0, 4)] [[]] true [[]]) (sB (regOf [actF])))
-- … and other bytes: defined.
#guard isOk (runW (checkEnvAccess g [(8, 4)] [[]] true [[]]) (sB (regOf [actF])))

/-! ## `nofreeobj` and a parameter's `nofree` across threads -/

-- `B` frees its stack object (as a `free` would check it) while `k(nofreeobj)` holds it: UB.
#guard isUB (runW (checkFree o (some (ptr o 0))) (sB (regOf [actK])))
-- … once `k` ended: defined.
#guard isOk (runW (checkFree o (some (ptr o 0))) (sB (regOf [])))
-- `B` pops the frame owning it while `k` runs: defined, a pop ends the block's lifetime without
-- freeing it (LangRef marks it dead, `LangRef c46feed:24666-24668`); the block is dead.
#guard match runW popFrame (sB (regOf [actK])) with
  | some (.ok (), s) => s.view.liveOf o == .dead
  | _ => false
-- … and once `k` ended.
#guard match runW popFrame (sB (regOf [])) with
  | some (.ok (), s) => s.view.liveOf o == .dead
  | _ => false
-- `B`'s `pthread_exit` frees its stack (POSIX) while `k` runs: UB (`freeThreadStack`,
-- `checkStackFree`).
#guard isUB (runW freeThreadStack (sB (regOf [actK])))
#guard match runW freeThreadStack (sB (regOf [actK])) with
  | some (.error (.ub why), _) =>
    why == "nofreeobj: a stack object freed while another thread's call holds it"
  | _ => false
-- … once `k` ended: defined, the block freed and no reason left for a `nofree` function.
#guard match runW freeThreadStack (sB (regOf [])) with
  | some (.ok none, s) => s.view.liveOf o == .freed
  | _ => false
-- An exact `noalias` parameter that read the object: the pop is defined, `pthread_exit` is UB.
#guard isOk (runW popFrame (sB (regOf [actN])))
#guard match runW freeThreadStack (sB (regOf [actN])) with
  | some (.error (.ub why), _) =>
    why == "noalias: a stack object freed while another thread's call accessed it through an \
      exact noalias parameter"
  | _ => false
-- `h(nofree %q)`: `B`'s free through a pointer based on `%q` is not UB at once (it is if it happens
-- before `h`'s return, which the return judges); under the clocks it is kept on `h`'s entry. Through
-- `@o` itself nothing is kept (LangRef: "it is still possible to free the underlying object through
-- a pointer that is not based on the argument").
#guard isOk (runW (checkFree o (some (ptr o 0 [.arg 5 0 .all]))) (sB (regOf [actH])))
#guard match runW (checkFree o (some (ptr o 0 [.arg 5 0 .all])))
    (sB { regOf [actH] with hb := true }) with
  | some (.ok (), s) => s.mem.reg.entries.any (·.pend.length == 1)
  | _ => false
#guard isOk (runW (checkFree o (some (ptr o 0))) (sB (regOf [actH])))
#guard match runW (checkFree o (some (ptr o 0))) (sB { regOf [actH] with hb := true }) with
  | some (.ok (), s) => s.mem.reg.entries.all (·.pend.isEmpty)
  | _ => false
-- … and the pop of `B`'s frame, through no pointer: defined.
#guard isOk (runW popFrame (sB (regOf [actH])))
/-- `A`'s heap after it published its calls `acts`: the same memory, its own entries. -/
def heapA (acts : List Act) : WithReg Nat Mem :=
  { base := mB, reg := regOf acts, self := tA, ownFrames := false }

-- `A`'s own calls are not the registry's to judge (`A`'s `acts` do): `A`'s pop with `k` its own.
#guard isOk (runW popFrame { sB (regOf [actK]) with mem := heapA [actK] })

/-! ## `captures(none)` roots of another thread's live call -/

-- `B` reads `@g` through a pointer carrying `c`'s `captures(none)` root while `c` runs on `A`:
-- defined (LangRef `captures`: only accesses after the function returns are UB).
#guard isOk (access (sB (regOf [actC])) (ptr g 0 [.arg 4 0 .none]) 4 false)
-- … after `c` returned: UB, as on one thread.
#guard isUB (access (sB (regOf [])) (ptr g 0 [.arg 4 0 .none]) 4 false)
-- `B`'s environment does not count the pointer revoked while `c` runs, and does after.
#guard !(sB (regOf [actC])).revokedIn [[.arg 4 0 .none]]
#guard (sB (regOf [])).revokedIn [[.arg 4 0 .none]]
-- The environment's fast path is off while another thread's call has a parameter shadow
-- (`StG.envFree`, `Reg.quiet`), a `captures(none)` one included: a reachable registry is quiet for
-- `B` only with no other thread's rooted call.
#guard !(sB (regOf [actF])).envFree []
#guard !(sB (regOf [actC])).envFree []
#guard !(regOf [actC]).quiet tB
#guard (sB (regOf [])).envFree []

/-! ## The bridges, instantiated -/

/-- `B`'s heap with an empty registry holds no other thread's entry. -/
theorem own_empty : WithReg.OwnOnly (sB ∅).mem := WithReg.ownOnly_empty mB tB

/-- `A`'s heap after it published its own calls holds no other thread's entry. -/
theorem own_A : WithReg.OwnOnly (heapA [actF, actK]) := ⟨Reg.publish_empty_own tA _, rfl, rfl⟩

example : (checkForeign (sB ∅) g 0 [[]] 4 true).run Orc.zero (sB ∅) =
    .ret [] (.ok (), sB ∅) :=
  WithReg.checkForeign_own own_empty g 0 [[]] 4 true Orc.zero

example (s : StG (WithReg Nat Mem)) (hs : s.mem = heapA [actF, actK]) :
    (checkStackFree (H := WithReg Nat Mem) fun m => (m.frames.head?.map (·.blks)).getD []).run
      Orc.zero s = .ret [] (.ok (), s) :=
  WithReg.checkStackFree_own (hs ▸ own_A) _ Orc.zero

example : (sB ∅).freeForbidden o [none] = (WithReg.StG.base (sB ∅)).freeForbidden o [none] :=
  WithReg.freeForbidden_own own_empty o [none]

example : (sB ∅).accessFree = (WithReg.StG.base (sB ∅)).accessFree :=
  WithReg.accessFree_own own_empty

example : (sB ∅).liveActs = (sB ∅).acts := WithReg.liveActs_own_mem own_empty

-- The checks as over the whole memory, on `A`'s heap holding its own calls only: the effect
-- check of a store to `@g`, the free check of `B`'s stack object, the frame pop.
example (s : StG (WithReg Nat Mem)) (hs : s.mem = heapA [actF, actK]) (orc : Orc) :
    (checkEffect (.val (ptr g 0)) 4 true).run orc s =
      (fun r => (r.1, WithReg.StG.lift s r.2)) <$>
        (checkEffect (.val (ptr g 0)) 4 true : M (List Nat)).run orc (WithReg.StG.base s) :=
  WithReg.checkEffect_own (hs ▸ own_A) _ _ _ orc

example (s : StG (WithReg Nat Mem)) (hs : s.mem = heapA [actF, actK]) (orc : Orc) :
    (checkFree o (some (ptr o 0))).run orc s =
      (fun r => (r.1, WithReg.StG.lift s r.2)) <$>
        (checkFree o (some (ptr o 0)) : M Unit).run orc (WithReg.StG.base s) :=
  WithReg.checkFree_own (hs ▸ own_A) _ _ orc

example (s : StG (WithReg Nat Mem)) (hs : s.mem = heapA [actF, actK]) (orc : Orc) :
    (popFrame).run orc s =
      (fun r => (r.1, WithReg.StG.lift s r.2)) <$> (popFrame : M Unit).run orc (WithReg.StG.base s) :=
  WithReg.popFrame_own (hs ▸ own_A) orc

-- A registry holding `B`'s own call only is quiet for `B`: `A`'s view of it is not.
example : ((∅ : Reg Nat).publish tB [actC]).foreignAccess tB g 0 [[]] 4 true =
    .ok ((∅ : Reg Nat).publish tB [actC]) :=
  Reg.foreignAccess_of_quiet (by decide) ..

example : ((∅ : Reg Nat).publish tB [actC]).foreignFree tB o [none] = false :=
  Reg.foreignFree_of_quiet (by decide) ..

#guard !((∅ : Reg Nat).publish tB [actC]).quiet tA

end LLVM2Lean.Tests.IR.Concurrency.Registry.Hooks
