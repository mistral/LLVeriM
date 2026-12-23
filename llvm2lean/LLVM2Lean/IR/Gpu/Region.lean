import LLVM2Lean.IR.Sem.HeapClass
import LLVM2Lean.IR.Sem.Havoc
import LLVM2Lean.IR.Memory.Space

/-!
# The regions of a launch's memory

(docs: threads and GPU launches, "The regions of a launch's memory")

In a GPU launch a block may belong to one group or one thread (`Region`, `Fixed.region`): the
per-group blocks of the shared (space 3) globals and of the dynamic shared memory, and each thread's
own blocks. An access to a block whose region does not admit the accessing thread is UB, through any
space, the generic one included: PTX's generic address of another group's shared variable, or of
another thread's local one, names a location in this thread's own window, so LLVM gives the access
no meaning.

**Where the rule runs.** The thread is known to its step (`Who.place`, its place as the regions see
it `GpuCtx.place`), not to the memory, and every access to the bytes of memory is a content request (`CReq`,
`IR/Sem/Access.lean`): a load, a store, a read-modify-write, a copy, a `memset`, a C string read,
a `byval` copy's read, and the poison writes of the access policy. So the rule runs on every content
request of the launch's heap, after the launch's guard (below): `Regioned H` is the heap `H` whose
content requests check the region of each block they touch (`CReq.blocks`, `regionCheckReq`)
before running. A launched
thread's local memory is recognised two ways: its `alloca`s from the stacks, since each thread
holds its own frames (`Mem.foreignStack`), and its `byval` copies, which no frame owns, by the
region `thread t` the launch's heap gives each copy when the thread makes it (`claimCopy`).

**Dead `alloca`s outside the thread's frames.** A stack end leaves its blocks dead and owned by no
frame (`Mem.endAll`), so a dead `alloca` outside the running thread's frames is its own popped one,
whose load reads poison, or another thread's, whose access is UB, and the memory does not tell
which (`Mem.endedStack`). The region check lets such a block pass, so that the request's own
checks decide first (a store to it is UB either way, a stack object outside its lifetime; out of
bounds, misaligned); a request they let pass is then `unsupported` (`Mem.endedRead`,
`endedCheckReq`). An alive `alloca` outside the frames is another thread's: UB.
Address-space checks (`Mem.spaceCheck`; `rmwVia` for a read-modify-write) see only the access and
no thread, which is why the rule is not there.

**Nothing changes outside a launch.** A sequential run, and a pool run that launches nothing, runs
over `Mem` (or the heap `H` itself), whose requests are unchanged; and over `Regioned H` with every
block of region `all` (`Mem.unscoped`, every memory a launch has not touched) each request is the
inner heap's (`Regioned.access_run_unscoped`). Address spaces and the x86-64 collapse
(`Mem.x86_loadVia`, `Mem.x86_storeVia`) are untouched.

**What is not checked.** The environment's accesses (an external call's step, `printf`'s format)
read the whole memory outside the requests: `Regioned H` is not a whole-memory heap
(`LHeap.wholeL` is `none`), so in a launch they are `unsupported`, not unchecked.

**The launch's guard.** No registry of live activations runs for launched threads, so the
launch's heap also answers `unsupported`, before the region check, to what that registry would
judge across them (`launchGuard`): a launched thread's request that frees a block
(`CReq.freesBlock`, its stack's at `pthread_exit` included), and, under `SemCfg.noaliasExact`, a
launched thread's request inside an activation with an exact `noalias` shadow
(`StG.exactNoalias`), the first of which is the activation's frame push. A thread outside a launch
is never guarded.
-/

namespace LLVM2Lean.IR
open FVM

/-- **The thread's place as the regions see it**: its group's row-major index over the grid and its
own row-major index over the launch (its group's threads before the next group's). -/
def GpuCtx.place (c : GpuCtx) : Place :=
  let g := c.nctaid.linear c.ctaid
  { group := g, thread := g * c.ntid.prod + c.ntid.linear c.tid }

/-- The region of one group of a launch, as a thread at place `w` belongs to it. -/
@[simp] theorem Region.admits_group (w : Place) :
    (Region.group w.group).admits (some w) = true := by
  simp [Region.admits]

/-- The region of one thread, as the thread at place `w` is it. -/
@[simp] theorem Region.admits_thread (w : Place) :
    (Region.thread w.thread).admits (some w) = true := by
  simp [Region.admits]

/-- The block a pointer value points into, if it has one (poison and provenance-less pointers
have none: their accesses fail before `Mem.check`, UB for poison and `unsupported` for an address
without provenance, `Mem.noprovAccess`). -/
def PPtr.blk? : PPtr → List BlockId
  | .val q => [q.blk]
  | _ => []

/-- **The blocks a content request touches**: the block of each pointer it reads or writes
through, and the block it poisons. A request of no bytes (a zero-length copy or `memset`, a `byval`
copy of no bytes) touches none: LangRef makes it a no-op. A fresh allocation (`calloc`,
`allocCopy`) and a fence touch none. -/
def CReq.blocks {β : Type} : CReq β → List BlockId
  | .load _ _ p _ _ _ _ _ => p.blk?
  | .store _ _ p _ _ _ _ => p.blk?
  | .rmw _ p _ _ _ _ _ => p.blk?
  | .fence _ => []
  | @CReq.copy _ _ d s n _ => if n = 0 then [] else d.blk? ++ s.blk?
  | .memset d _ n _ => if n = 0 then [] else d.blk?
  | .readCStr p _ _ => p.blk?
  | .byvalBytes p n _ _ => if n = 0 then [] else p.blk?
  | .calloc .. => []
  | .realloc p .. => p.blk?
  | .allocCopy .. => []
  | .lifetime _ p => p.blk?
  | .initGlobal b _ _ => [b]
  | .maskCopied d _ _ => d.blk?
  | .storeBack p _ _ => p.blk?
  | .poisonAt b _ _ => [b]
  | .poisonRun b _ _ => [b]
  | .finalize pr => [pr.blk]
  | .poisonArg _ v => v.ptrBlocks
  | .poisonParam _ _ x => (x.map Val.ptrBlocks).getD []
  | .fixedOf _ => []
  | .liveOf _ => []
  | .alloca .. => []
  | .malloc .. => []
  | .allocGlobal .. => []
  | .allocFunc .. => []
  | .free .. => []
  | .freeCopy .. => []
  | .pushFrame .. => []
  | .popFrame => []
  | .freeStack _ => []
  | .stacksave .. => []
  | .stackrestore .. => []
  | .setHidden .. => []
  | .setFrameHidden .. => []
  | .setNoModRef .. => []
  | .setRegion .. => []
  | .actMark _ => []
  | .actExit => []
  | .since .. => []
  | .liveHeap => []
  | .expose _ => []

namespace Mem

/-- The region check (`Mem.regionCheck`) of each block of a list, in order. -/
def regionCheckAll (m : Mem) (w : Option Place) : List BlockId → Except Outcome Unit
  | [] => .ok ()
  | b :: bs => do m.regionCheck w b; m.regionCheckAll w bs

theorem regionAt_of_unscoped {m : Mem} (h : m.unscoped = true) (b : BlockId) :
    m.regionAt b = .all := by
  unfold regionAt meta?
  cases hb : m.blocks[b]? with
  | none => rfl
  | some k =>
    have := Array.all_eq_true_iff_forall_mem.mp h k (Array.mem_of_getElem? hb)
    simpa using this

/-- The region check passes on a block whose region admits the thread and that is not another
thread's stack block. -/
theorem regionCheck_of {m : Mem} {w : Option Place} {b : BlockId}
    (ha : (m.regionAt b).admits w = true) (hs : w = none ∨ m.foreignStack b = false) :
    m.regionCheck w b = .ok () := by
  rcases hs with rfl | hs <;> simp [regionCheck, *]

/-- With every block of region `all`, the region check passes for a thread outside a launch, and
for one of a launch on a block that is not another thread's `alloca`. -/
theorem regionCheck_unscoped {m : Mem} (h : m.unscoped = true) {w : Option Place} {b : BlockId}
    (hs : w = none ∨ m.foreignStack b = false) : m.regionCheck w b = .ok () :=
  regionCheck_of (by simp [regionAt_of_unscoped h]) hs

theorem regionCheckAll_unscoped {m : Mem} (h : m.unscoped = true) {w : Option Place} :
    ∀ {bs : List BlockId}, (w = none ∨ ∀ b ∈ bs, m.foreignStack b = false) →
      m.regionCheckAll w bs = .ok ()
  | [], _ => rfl
  | b :: bs, hs => by
    have h₁ : w = none ∨ m.foreignStack b = false := hs.imp_right fun h => h b (by simp)
    have h₂ : w = none ∨ ∀ b' ∈ bs, m.foreignStack b' = false :=
      hs.imp_right fun h b' hb' => h b' (by simp [hb'])
    simp only [regionCheckAll, regionCheck_unscoped h h₁, regionCheckAll_unscoped h h₂]; rfl

/-- A failed region check is UB. -/
theorem regionCheck_error {m : Mem} {w : Option Place} {b : BlockId} {e : Outcome}
    (h : m.regionCheck w b = .error e) : ∃ msg, e = .ub msg := by
  unfold regionCheck at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · split at h
    · cases h; exact ⟨_, rfl⟩
    · cases h

/-- A thread at place `w` passes the check on a block of its own group (a global, never another
thread's `alloca`). -/
theorem regionCheck_group {m : Mem} {b : BlockId} {k : BlockMeta} (hk : m.meta? b = some k)
    {w : Place} (hr : k.region = .group w.group) (hs : m.foreignStack b = false) :
    m.regionCheck (some w) b = .ok () :=
  regionCheck_of (by simp [regionAt, hk, hr]) (.inr hs)

/-- A thread of a launch fails the check on another thread's alive `alloca`. -/
theorem regionCheck_foreignStack {m : Mem} {b : BlockId} {w : Place}
    (hs : m.foreignStack b = true) (hl : m.liveOf b = .alive) :
    ∃ msg, m.regionCheck (some w) b = .error (.ub msg) := by
  unfold regionCheck
  split
  · exact ⟨_, rfl⟩
  · simp [hs, hl]

/-- **The deferred check of a request's blocks** (`endedRead`): `unsupported` for a thread of a
launch if one of them is a dead `alloca` outside the thread's frames (`endedStack`); nothing
outside a launch. -/
def endedCheckAll (m : Mem) (w : Option Place) (bs : List BlockId) : Except Outcome Unit :=
  if w.isSome && bs.any m.endedStack then .error endedRead else .ok ()

/-- The deferred check passes outside a launch, and on blocks none of which is a stack block
outside the thread's frames. -/
theorem endedCheckAll_ok {m : Mem} {w : Option Place} {bs : List BlockId}
    (hs : w = none ∨ ∀ b ∈ bs, m.foreignStack b = false) : m.endedCheckAll w bs = .ok () := by
  unfold endedCheckAll
  rcases hs with rfl | hs
  · simp
  · have : bs.any m.endedStack = false :=
      List.any_eq_false.mpr fun b hb => by simp [endedStack, hs b hb]
    simp [this]

/-- A thread at place `w` fails the check on a block of another group. -/
theorem regionCheck_otherGroup {m : Mem} {b : BlockId} {k : BlockMeta} (hk : m.meta? b = some k)
    {w : Place} {g : Nat} (hr : k.region = .group g) (hg : w.group ≠ g) :
    ∃ msg, m.regionCheck (some w) b = .error (.ub msg) := by
  simp [regionCheck, regionAt, hk, hr, Region.admits, hg]

/-- A thread at place `w` fails the check on another thread's block. -/
theorem regionCheck_otherThread {m : Mem} {b : BlockId} {k : BlockMeta} (hk : m.meta? b = some k)
    {w : Place} {t : Nat} (hr : k.region = .thread t) (ht : w.thread ≠ t) :
    ∃ msg, m.regionCheck (some w) b = .error (.ub msg) := by
  simp [regionCheck, regionAt, hk, hr, Region.admits, ht]

/-- `setRegion` gives an existing block its region. -/
theorem regionAt_setRegion_self {m : Mem} {b : BlockId} {k : BlockMeta} (hk : m.meta? b = some k)
    (r : Region) : (m.setRegion b r).regionAt b = r := by
  simp [regionAt, setRegion, hk]

end Mem

variable {H : Type}

/-! ## The launch's guard -/

/-- **The request frees a block**: a `free` (the built-ins `free`, `operator delete` and
`operator delete[]`, `Libc.freeChecked`; an exception's release, `Eh.release`) of a pointer with
provenance other than null, or a `realloc` that succeeds on one, which frees the old block
(`Mem.free`, `Mem.realloc`). A free of null or of the address 0 without provenance frees nothing,
one of poison (UB) or of another address without provenance (`unsupported`, `Mem.noprovFree`) fails
in the inner heap, which answers it;
a `realloc` of either form of null is a `malloc`, which frees nothing. And the free of a thread's
stack at its `pthread_exit` (`freeStack`, `freeThreadStack`), unless the stack holds no block: its
frames' blocks and its pending calls' `byval` copies end with the thread (POSIX), a free that
another thread's `nofreeobj` parameter forbids (`LangRef c46feed:1594-1606`; `checkStackFree`). A
frame's pop, a copy's end (`popFrame`, `freeCopy`) and the other stack ends free nothing. -/
def CReq.freesBlock {β : Type} : CReq β → Bool
  | .free _ (.val q) => decide (q ≠ Ptr.null)
  | .realloc (.val q) _ ok _ => ok && decide (q ≠ Ptr.null)
  | .freeStack bs => !bs.isEmpty
  | _ => false

/-- **A live activation of the running thread holds an exact `noalias` shadow**
(`ParamShadow.noalias`): `bindRoots` makes one only under `SemCfg.noaliasExact`, for a `noalias`
parameter whose argument is a pointer with provenance. -/
def StG.exactNoalias (s : StG H) : Bool :=
  s.acts.any fun a => a.params.any (·.noalias)

/-- **The launch's guard on a request of a thread at place `w`, on state `s`** (`launchGuard`):
`unsupported` for a launched thread's request that frees a block (`CReq.freesBlock`: its stack's
at `pthread_exit` has its own message), or made inside an activation with an exact `noalias` shadow
(`StG.exactNoalias`); nothing outside a launch (`w = none`). -/
def guardCheck {β : Type} (w : Option GpuCtx) (r : CReq β) (s : StG H) : Except Outcome Unit :=
  if w.isSome && r.freesBlock then
    match r with
    | .freeStack _ =>
      .error (.unsupported "launch: pthread_exit frees a launched thread's stack (no registry \
        judges it against the other launched threads' activations)")
    | _ =>
      .error (.unsupported "launch: a free by a launched thread (no registry judges it against \
        the other launched threads' activations)")
  else if w.isSome && s.exactNoalias then
    .error (.unsupported "launch: a noalias parameter under the exact check in a launched thread \
      (no registry judges it across launched threads)")
  else .ok ()

/-- **The launch's guard** (the row on launched GPU threads; docs: threads and GPU launches,
"Launched GPU threads without the registry"). A launched thread steps without the registry
(`tstepT`, not `WithReg`), so nothing judges its frees and accesses against the other launched
threads' activations. Until a registry runs for launched threads, a launched thread (one with a
place, `Who.place`) may not:
* free a block (`CReq.freesBlock`), so that no such free can break another's `nofreeobj`, a
  parameter's `nofree` or a function's `nofree`. That includes the free of its stack at its
  `pthread_exit` (one `freeStack` request, `freeThreadStack`) unless the stack holds no block: a
  registry would judge it against the other threads' `nofreeobj` parameters (UB) and `nofree`
  functions (`unsupported`, `checkStackFree`). The UB its own live activations decide comes first
  (`freeThreadStack`);
* run inside an activation with an exact `noalias` shadow (`StG.exactNoalias`, only under
  `SemCfg.noaliasExact`, where `noalias` binds the other threads' accesses): the first request
  there is the activation's frame push (`pushFrame`, the entry's last request), so the activation
  is `unsupported` at its entry, whichever function of the module it is.

Each is `unsupported`, a verdict that claims no behaviour. With `noaliasExact` off, `noalias` is
the caller's assumption for every thread (docs: attributes and operand bundles, "noalias as a caller
assumption"). The host, outside the launch (no place), is not guarded: it frees before its spawns or
after its joins. -/
def launchGuard [Who] [HeapView H] {β : Type} (r : CReq β) : MG H Unit := do
  let s ← get
  liftExcept (guardCheck ‹Who›.place r s)

/-- **Nothing is guarded outside a launch, nor for a request that frees no block outside an
exact `noalias` activation.** -/
theorem guardCheck_ok {β : Type} {w : Option GpuCtx} {r : CReq β} {s : StG H}
    (h : w = none ∨ (r.freesBlock = false ∧ s.exactNoalias = false)) :
    guardCheck w r s = .ok () := by
  unfold guardCheck
  rcases h with h | ⟨hf, hn⟩
  · simp [h]
  · simp [hf, hn]

/-- **The region check of a content request** (UB if one of its blocks is of a region that does
not admit the running thread, `Mem.regionCheck`), on the heap's records, for the running thread
at its place (`Who.place`; `none` outside a launch, which only region `all` admits). -/
def regionCheckReq [Who] [HeapView H] [HeapMem H] {β : Type} (r : CReq β) : MG H Unit := do
  let s ← get
  liftExcept (s.view.regionCheckAll (‹Who›.place.map GpuCtx.place) r.blocks)

/-- **The deferred check of a content request** (`Mem.endedCheckAll`: `unsupported` if one of its
blocks is a dead `alloca` outside the running thread's frames, `Mem.endedStack`), read on the
heap's records before the request and raised after it (`Regioned`'s `access`), so that the UB the
inner heap decides on the same request comes first (`Mem.check`: a store to a dead block, out of
bounds, misaligned; the C library's reads of a dead object, `Libc.cArea`). -/
def endedCheckReq [Who] [HeapView H] [HeapMem H] {β : Type} (r : CReq β) :
    MG H (Except Outcome Unit) := do
  let s ← get
  return s.view.endedCheckAll (‹Who›.place.map GpuCtx.place) r.blocks

/-- **The heap of a launch's threads**: the heap `H`, whose every request first passes the
launch's guard (`launchGuard`: a launched thread's free, and its activation with an exact
`noalias` shadow, are `unsupported`), whose every content request then checks the regions of the
blocks it touches (`regionCheckReq`) and, after `H` has run it, is `unsupported` if it touched a
dead `alloca` outside the thread's frames (`endedCheckReq`), and which gives a launched thread's
`byval` copies its own region (`claimCopy`). Its records are `H`'s. -/
def Regioned (H : Type) : Type := H

instance [h : HeapView H] : HeapView (Regioned H) := h

/-- The base heap's hooks (`HeapReg`), except that the other threads' live activations are in no
registry (`HeapReg.actsAll`). -/
instance [h : HeapReg H] : HeapReg (Regioned H) := { h with actsAll := fun _ => false }

/-- The base heap's whole memory, which the region check reads (`regionCheckReq`). -/
instance [h : HeapMem H] : HeapMem (Regioned H) := h

/-- **The block a request makes that no frame owns**: the `byval` copy of `allocCopy` (its
result). -/
def CReq.ownCopy {β : Type} : CReq β → β → Option BlockId
  | .allocCopy .., p => some p.blk
  | _, _ => none

/-- The request is a `byval` copy's allocation. -/
def CReq.makesCopy {β : Type} : CReq β → Bool
  | .allocCopy .. => true
  | _ => false

theorem CReq.ownCopy_eq_none {β : Type} {r : CReq β} (h : r.makesCopy = false) (x : β) :
    r.ownCopy x = none := by
  cases r <;> first | rfl | cases h

/-- **A launched thread's claim of its `byval` copy**: the copy `r` made (`CReq.ownCopy`) gets the
region `thread t` of the running thread's place (`Who.place`, `GpuCtx.place`), so that another
thread's access to it is UB as an access to another thread's local memory; no frame owns the copy,
so `foreignStack` does not see it; the region is written by `H`'s record request `setRegion`.
Nothing outside a launch (no place) or for another request. -/
def claimCopy [Who] [LHeap H] {β : Type} (r : CReq β) (x : β) : MG H Unit :=
  match ‹Who›.place, r.ownCopy x with
  | some c, some b => LHeap.access ‹Who› (.setRegion b (.thread c.place.thread))
  | _, _ => pure ()

theorem claimCopy_none [LHeap H] {w : Who} {β : Type} (hw : w.place = none) (r : CReq β) (x : β) :
    claimCopy (H := H) r x = pure () := by
  unfold claimCopy; rw [hw]

theorem claimCopy_noCopy [LHeap H] {w : Who} {β : Type} {r : CReq β}
    (h : r.makesCopy = false) (x : β) : claimCopy (H := H) r x = pure () := by
  unfold claimCopy; rw [CReq.ownCopy_eq_none h]; cases w.place <;> rfl

/-- The requests of `Regioned H`: the launch's guard (`launchGuard`), the region check, then `H`'s
request, then the deferred check read before it (`endedCheckReq`), then the claim of a `byval` copy
by the launched thread that made it (`claimCopy`). Not a whole-memory heap: the environment's
accesses, which bypass the requests, are `unsupported` in a launch rather than unchecked. Its OS
requests are `H`'s: no launched thread runs an OS entry (`Sys.onMain`). -/
instance [LHeap H] [HeapMem H] : LHeap (Regioned H) where
  access w r := haveI : Who := w; (do
    launchGuard r
    regionCheckReq r
    let e ← endedCheckReq r
    let x ← LHeap.access (H := H) w r
    liftExcept e
    claimCopy r x
    return x : MG H _)
  wholeL := none
  osReq w r := LHeap.osReq (H := H) w r

/-- **The launch's heap writes only the heap and the counters when its inner heap does**: the
guard, the region check and the deferred check read the state, `H`'s request runs, and the claim of
a `byval` copy is `H`'s record request. -/
instance [LHeap H] [HeapMem H] [LHeapFrame H] : LHeapFrame (Regioned H) where
  access w r := by
    show Fixes (@StG.nonHeap H) (haveI : Who := w; do
      launchGuard r
      regionCheckReq r
      let e ← endedCheckReq r
      let x ← LHeap.access (H := H) w r
      liftExcept e
      claimCopy r x
      return x : MG H _)
    refine Fixes.bind ?_ fun _ => Fixes.bind ?_ fun _ => Fixes.bind ?_ fun e =>
      Fixes.bind (LHeapFrame.access w r) fun x => Fixes.bind ?_ fun _ => ?_
    · unfold launchGuard; fixes_steps
    · unfold regionCheckReq; fixes_steps
    · unfold endedCheckReq; fixes_steps
    · fixes_steps
    · refine Fixes.bind ?_ fun _ => Fixes.pure' _
      unfold claimCopy
      split
      · exact LHeapFrame.access _ _
      · exact Fixes.pure' _
  freeNote fs := LHeapFrame.freeNote (H := H) fs
  osReq w r := LHeapFrame.osReq (H := H) w r

/-- **Nothing changes over memory of region `all` only**: on a state whose block records are all of
region `all` (`Mem.unscoped`), a request of the launch's heap runs as the inner heap's, for a
thread outside a launch, and for one of a launch whose request makes no `byval` copy (which the
launch's heap gives the thread's region, `claimCopy`), frees no block, is made outside every
activation with an exact `noalias` shadow (both `unsupported` in a launch, `launchGuard`) and
touches no other thread's `alloca`. -/
theorem Regioned.access_run_unscoped {w : Who} [LHeap H] [HeapMem H] {β : Type} (r : CReq β)
    (o : Orc) (s : StG H) (h : s.view.unscoped = true)
    (hs : w.place = none ∨
      (r.makesCopy = false ∧ r.freesBlock = false ∧ s.exactNoalias = false ∧
        ∀ b ∈ r.blocks, s.view.foreignStack b = false)) :
    (LHeap.access (H := Regioned H) w r).run o s = (LHeap.access (H := H) w r).run o s := by
  have hg : (get : MG H (StG H)).run o s = .ret [] (.ok s, s) := rfl
  have hcl : ∀ x : β, claimCopy (H := H) r x = pure () := fun x => by
    rcases hs with hn | ⟨hm, -⟩
    · unfold claimCopy; rw [hn]
    · exact claimCopy_noCopy hm x
  have hgd : (launchGuard (H := H) r : MG H Unit).run o s = .ret [] (.ok (), s) := by
    unfold launchGuard
    rw [SemM.run_bind, hg, T.ret_bind]
    have hw : w.place = none ∨ (r.freesBlock = false ∧ s.exactNoalias = false) :=
      hs.imp id fun h => ⟨h.2.1, h.2.2.1⟩
    simp only [guardCheck_ok hw, liftExcept_ok, SemM.run_pure, T.prepend_ret, List.append_nil]
  have hw : w.place.map GpuCtx.place = none ∨ ∀ b ∈ r.blocks, s.view.foreignStack b = false :=
    hs.imp (fun h => by simp [h]) (·.2.2.2)
  have hc : (regionCheckReq r : MG H Unit).run o s = .ret [] (.ok (), s) := by
    unfold regionCheckReq
    rw [SemM.run_bind, hg, T.ret_bind]
    simp only [Mem.regionCheckAll_unscoped h hw, liftExcept_ok, SemM.run_pure, T.prepend_ret,
      List.append_nil]
  have he : (endedCheckReq r : MG H (Except Outcome Unit)).run o s = .ret [] (.ok (.ok ()), s) := by
    unfold endedCheckReq
    rw [SemM.run_bind, hg, T.ret_bind]
    simp only [Mem.endedCheckAll_ok hw, SemM.run_pure, T.prepend_ret, List.append_nil]
  show ((do
    launchGuard r
    regionCheckReq r
    let e ← endedCheckReq r
    let x ← LHeap.access (H := H) w r
    liftExcept e
    claimCopy r x
    return x : MG H _)).run o s = _
  have hgk : ∀ {γ : Type} (k : MG H γ), (launchGuard (H := H) r >>= fun _ => k).run o s =
      k.run o s := fun k => by
    rw [SemM.run_bind, hgd, T.ret_bind]
    exact T.prepend_nil _
  have hck : ∀ {γ : Type} (k : MG H γ), (regionCheckReq (H := H) r >>= fun _ => k).run o s =
      k.run o s := fun k => by
    rw [SemM.run_bind, hc, T.ret_bind]
    exact T.prepend_nil _
  have hek : ∀ {γ : Type} (k : Except Outcome Unit → MG H γ),
      (endedCheckReq (H := H) r >>= k).run o s = (k (.ok ())).run o s := fun k => by
    rw [SemM.run_bind, he, T.ret_bind]
    exact T.prepend_nil _
  simp only [hcl, pure_bind]
  rw [hgk, hck, hek]
  simp only [liftExcept_ok, pure_bind, bind_pure]

end LLVM2Lean.IR
