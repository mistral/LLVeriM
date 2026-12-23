import LLVM2Lean.IR.Sem.Access
import LLVM2Lean.IR.Sem.GpuCtx
import FVM.Libraries.Concurrency.Pool.Tid
import FVM.Core.Effects.Fixes
import FVM.Core.Effects.Rets
import FVM.Libraries.OS.Key

/-!
# The heaps the LLVM semantics runs over

(docs: memory model and atomic orderings, "The heaps the semantics runs over")

`LHeap H`: what the semantics needs of a heap `H` to run over it (`StG H`, `IR/Sem/State.lean`):
* the thread's stack, as a lens (`HeapView.stackL`): the frames, the stack bytes in use and their
  peak, which the charges of an `alloca` and of a call's copies and the copies' release write
  (`stackWrite`) and a stack free reads (`checkStackFree`);
* the other threads' activations, through the registry hooks (`HeapReg`, a sub-class of
  `HeapView`): their defaults are a heap no other thread reaches, and `WithReg` sets them; and,
  interim until the policy is revised, the block records the access policy reads
  (`HeapReg.recsOf`, read-only, no contents);
* its block records and contents, through the requests (`CReq`, `IR/Sem/Access.lean`): one
  monad-level operation `access`, so that a heap may draw an oracle answer (a guessed read) or fail
  after it logged the access; the interpreter's heap cap is one of them (the record request
  `liveHeap`);
* the whole memory, as an optional capability (`wholeL`): the environment step and `printf`'s
  format read and write memory as a whole (stage 2b; docs: what LLVM2Lean takes from FVM, "Memory
  steps outside the layer"), and they run only over a heap that offers it (`LHeap.wholeMem`); over
  another they are `unsupported`.

* the process's OS state (`StG.os`), through the OS requests (`OSReq`, `LHeap.osReq`): the state
  read and replaced, and the touches of the kernel's words, which a heap that logs accesses may
  turn into labels; by default they act on `StG.os` and log nothing (`osReqPlain`).

Beside it, the law `LHeapFrame H`: a request writes only the heap and the oracle counters
(`StG.nonHeap`, the Core's `Fixes`), and an OS request only those and the OS state
(`StG.nonHeapOs`).

The stack lens is all a heap shows the semantics outside its requests: the code of
an instance that runs on a whole memory (`memAccess`) asks for `HeapMem`, which `LHeap` does not
extend.

`Mem` is the first instance: its stack lens is `Mem.stackL`, its requests are the code of the sites
that make them (`memAccess`), and it is whole (`Lens.self`). At `Mem` every projection reduces
by `rfl` (`access_mem`, `wholeL_mem`, `wholeMem_mem`, `HeapView.stackL_mem`, `HeapMem.memL_get_mem`).
-/

namespace LLVM2Lean.IR
open FVM

/-- **The running thread**: what a step of a thread, and the heap's requests it
makes, may read of the thread, and never write. Its id; its place in a GPU launch (`none` outside
one), which the special-register intrinsics and the launch's region check read; and the launch's
step flag that the barrier call the step runs has been answered (`passed`, `gstep`). A definition
that makes a request takes it as an instance argument (`[Who]`), and a theorem binds it implicitly
(`{w : Who}`); the step of a thread supplies it: the main thread's for a sequential run
(`Who.main`), a POSIX thread's (`Who.ofTid`), a launch's thread's (`Who.launched`). Nothing a step
does can change it, so no frame is needed for it. There is no global instance: a definition that
omits `[Who]` is a compile error, not a run at another thread's place. -/
class Who where
  /-- The thread's id. -/
  tid : Concurrency.Tid
  /-- The thread's place in a GPU launch (`GpuCtx`); `none` outside one. -/
  place : Option GpuCtx
  /-- The barrier call this step runs has been answered by the launch's barrier, so it runs as a
  no-op (`Intrinsic.exec`); `false` for every other step. -/
  passed : Bool := false

/-- **A thread outside any launch**: its id, no place. -/
@[reducible] def Who.ofTid (t : Concurrency.Tid) : Who := { tid := t, place := none }

/-- **A thread of a GPU launch**: its id and its place, which the launch gives it when it spawns
it. -/
@[reducible] def Who.launched (t : Concurrency.Tid) (p : GpuCtx) : Who :=
  { tid := t, place := some p }

/-- **The main thread of a run**, outside any launch: the entry points of a sequential run supply
it (`run`, the driver's `Exec.run`, `entrySetup`); a call (`Module.call`) runs as its caller's
thread. -/
@[reducible] def Who.main : Who := Who.ofTid .root

/-! ## The OS state's requests -/

/-- **A request on the process's OS state** (`StG.os`, `LHeap.osReq`): the state read or replaced
without an access, and the touches of the kernel's words that order OS calls across threads, the
steps an instance of FVM's OS library supplies (`FVM.OS.OSOps`). The semantics reaches the OS state
through them only, so that a heap that logs accesses can turn the touches into its labels. -/
inductive OSReq : Type → Type where
  /-- read the OS state, without an access -/
  | get : OSReq (FVM.OS.State PosixExt)
  /-- replace the OS state, without an access -/
  | set (o : FVM.OS.State PosixExt) : OSReq Unit
  /-- take the lock of a word (`OSOps.lock`) -/
  | lock (w : FVM.OS.Word) : OSReq Unit
  /-- release the lock of a word (`OSOps.unlock`) -/
  | unlock (w : FVM.OS.Word) : OSReq Unit
  /-- a lock-free read of a word at an ordering, its value (`OSOps.peek`) -/
  | peek (w : FVM.OS.Word) (o : FVM.Memory.WeakModels.C11Ord) : OSReq Int
  /-- a lock-free store of a value to a word at an ordering (`OSOps.put`) -/
  | put (w : FVM.OS.Word) (o : FVM.Memory.WeakModels.C11Ord) (v : Int) : OSReq Unit
  /-- a read-modify-write of a drawn word at an ordering, fully ordered when `fenced`, by a
  function of the value read (`none`: no write); the value read (`OSOps.update`) -/
  | update (w : FVM.OS.Word) (o : FVM.Memory.WeakModels.C11Ord) (fenced : Bool)
      (f : Int → Option Int) : OSReq Int

/-- **The OS requests of a heap that logs nothing** (`LHeap.osReq`'s default): the defaults of
FVM's `OSOps` on `StG.os`. A lock, an unlock and a store do nothing; a lock-free read reads the
state's value of the word (`State.wordValue`); an update reads and writes the word's counter
(`State.counterAt`). Exact while one thread alone runs OS calls (`Sys.onMain`). -/
def osReqPlain {H β : Type} : OSReq β → SemM Outcome (StG H) Event β
  | .get => do return (← get).os
  | .set o => modify fun s => s.setOs o
  | .lock _ => pure ()
  | .unlock _ => pure ()
  | .peek w _ => do return (← get).os.wordValue w
  | .put _ _ _ => pure ()
  | .update w _ _ f => do
    let v := (← get).os.counterAt w
    match f v with
    | some v' => modify fun s => s.setOs (s.os.setCounter w v')
    | none => pure ()
    return v

/-- **A heap of the LLVM semantics**: the thread's stack through a lens (`HeapView`), the other
threads' activations through the registry hooks (`HeapReg`), its block records and contents
through the requests (`access`), the whole memory if it offers it (`wholeL`), and the OS state
through the OS requests (`osReq`). -/
class LHeap (H : Type) extends HeapReg H where
  /-- Run a request of the running thread `w` on the state over the heap. -/
  access : {β : Type} → Who → CReq β → SemM Outcome (StG H) Event β
  /-- The whole memory, if the heap offers it: the environment step and `printf`'s format run
  over it (`LHeap.wholeMem`); `none` over a heap that is not one memory (the guessing heap, a
  launch's heap). -/
  wholeL : Option (FVM.Memory.Lens H Mem)
  /-- Run an OS request of the running thread `w` (`OSReq`). By default the plain one, on
  `StG.os`, logging nothing (`osReqPlain`); a heap over another forwards its inner heap's. -/
  osReq : {β : Type} → Who → OSReq β → SemM Outcome (StG H) Event β := fun _ r => osReqPlain r

/-- **The whole memory is a heap**: the identity lens, the sites' own code (`memAccess`), whole.
It is the default heap (as `instHeapViewMem`): a statement whose heap nothing fixes is about the
whole memory, as every statement was before the state was generic. -/
@[default_instance, reducible] instance instLHeapMem : LHeap Mem where
  access _ r := memAccess r
  wholeL := some HeapMem.memL

@[simp] theorem access_mem {β : Type} {w : Who} (r : CReq β) :
    LHeap.access (H := Mem) w r = memAccess r :=
  rfl

@[simp] theorem wholeL_mem : LHeap.wholeL (H := Mem) = some (FVM.Memory.Lens.self Mem) := rfl

/-- **The whole memory as the code of a heap that holds one** (`HeapMem`), when the heap offers it
(`LHeap.wholeL`): the sites that read and write memory as a whole match on it, and run their code
under the instance, or are `unsupported`. -/
def LHeap.wholeMem (H : Type) [LHeap H] : Option (HeapMem H) :=
  (LHeap.wholeL (H := H)).map fun L => ⟨L⟩

/-- At `Mem` the whole memory is the default instance, so the code under it is the code over
`Mem`. -/
@[simp] theorem wholeMem_mem : LHeap.wholeMem Mem = some instHeapMemMem := rfl

/-! ## Record reads through the heap -/

/-- At `Mem` a record read reads the memory's records and changes nothing. -/
@[simp] theorem run_access_fixedOf {w : Who} (b : BlockId) (o : Orc) (s : St) :
    (LHeap.access (H := Mem) w (.fixedOf b)).run o s = .ret [] (.ok (s.mem.fixedOf b), s) := rfl

@[simp] theorem run_access_liveOf {w : Who} (b : BlockId) (o : Orc) (s : St) :
    (LHeap.access (H := Mem) w (.liveOf b)).run o s = .ret [] (.ok (s.mem.livenessOf b), s) := rfl

/-- At `Mem` the activation mark is the block count, and changes nothing. -/
@[simp] theorem run_access_actMark {w : Who} (nf : Bool) (o : Orc) (s : St) :
    (LHeap.access (H := Mem) w (.actMark nf)).run o s = .ret [] (.ok s.mem.blocks.size, s) := rfl

/-- An activation's exit is nothing at `Mem` (`CReq.actExit`). -/
@[simp] theorem access_actExit_mem {w : Who} :
    (LHeap.access (H := Mem) w .actExit : MG Mem Unit) = pure () := rfl

section
variable {H : Type} [LHeap H] [Who]

/-- **The fixed fields of the block `p` points into**, through the heap's record request
`fixedOf`; `none` for a pointer without provenance and for poison (`Mem.fixedP`). -/
def PPtr.fixedR : PPtr → MG H (Option Fixed)
  | .val q => LHeap.access ‹Who› (.fixedOf q.blk)
  | _ => pure none

/-- **The record check of an access of `n` bytes at alignment `a` through `p`** (`Mem.check`),
through the heap's record requests: the block's fixed fields (`fixedOf`) and its liveness
(`liveOf`), then `Mem.checkRec`; the fixed fields and the liveness on success. At `Mem` it is
`Mem.check` (`run_checkR`, `Mem.check_map_eq`). -/
def checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) : MG H (Fixed × Mem.Liveness) := do
  let k ← LHeap.access ‹Who› (.fixedOf p.blk)
  let l ← LHeap.access ‹Who› (.liveOf p.blk)
  liftExcept (Mem.checkRec k l p n a acc)

/-- **`ptrtoint`'s exposure of `q`** (`castVal`; it "always captures address and provenance",
`LangRef c46feed:13518`): the environment holds a pointer based on `q` (`StG.noteHeld`, the access
policy's held pointers, read off the heap's records before the escape), then `q`'s block escapes
through the heap's record request `expose` (`Mem.escape`, docs: calls, "Escape: what the environment can reach"). At `Mem` it is `modify (·.expose q)` (`exposeR_mem`). -/
def exposeR (q : Ptr) : MG H Unit := do
  modify fun s => s.noteHeld (HeapReg.recsOf s.mem) [q]
  LHeap.access ‹Who› (.expose q.blk)

end

variable {w : Who}

/-- At `Mem` the exposure is one update of the state (`StG.expose`). -/
theorem exposeR_mem (q : Ptr) : (exposeR q : M Unit) = modify (·.expose q) :=
  SemM.ext fun _ _ => rfl

@[simp] theorem PPtr.fixedR_run (p : PPtr) (o : Orc) (s : St) :
    (p.fixedR : M (Option Fixed)).run o s = .ret [] (.ok (s.mem.fixedP p), s) := by
  cases p <;> rfl

/-! ### The record reads at `Mem`, as reads of the memory

Per-site equations (each site at `Mem` as a read of the memory) are proved from these. -/

/-- A read of the memory at `Mem` (`memRead`), run. -/
theorem run_memRead_at {α : Type} (f : Mem → Except Outcome α) (o : Orc) (s : St) :
    (memRead f : M α).run o s = .ret [] (f s.mem, s) := by
  have hg : (getMem : M Mem).run o s = .ret [] (.ok s.mem, s) := rfl
  simp only [memRead, SemM.run_bind, hg, T.ret_bind, T.prepend_nil]
  cases f s.mem <;> rfl

/-- At `Mem` the record check is `Mem.check` (`Mem.check_map_eq`). -/
@[simp] theorem run_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) (o : Orc) (s : St) :
    (checkR p n a acc : M _).run o s = .ret []
      ((s.mem.check p n a acc).map fun k =>
        (k.fixed, (⟨k.live, k.hidden, s.mem.reused k, k.noModRef⟩ : Mem.Liveness)), s) := by
  rw [Mem.check_map_eq]
  simp only [checkR, SemM.run_bind, run_access_fixedOf, run_access_liveOf, T.ret_bind,
    T.prepend_nil]
  cases Mem.checkRec (s.mem.fixedOf p.blk) (s.mem.livenessOf p.blk) p n a acc <;> rfl

/-- The record check at `Mem`, as a read of the memory. -/
theorem checkR_mem (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    (checkR p n a acc : M _) = memRead fun mm =>
      (mm.check p n a acc).map fun k =>
        (k.fixed, (⟨k.live, k.hidden, mm.reused k, k.noModRef⟩ : Mem.Liveness)) :=
  SemM.ext fun o s => by rw [run_checkR, run_memRead_at]

/-- At `Mem` a pointer's record read reads the memory. -/
theorem PPtr.fixedR_mem (p : PPtr) : (p.fixedR : M (Option Fixed)) = do return (← getMem).fixedP p :=
  SemM.ext fun o s => by rw [PPtr.fixedR_run]; rfl

/-- At `Mem` a record read reads the memory. -/
theorem access_fixedOf_mem {w : Who} (b : BlockId) :
    LHeap.access (H := Mem) w (.fixedOf b) = do return (← getMem).fixedOf b := rfl

/-! ## The law beside `LHeap`: a request writes only the heap and the oracle counters

`LHeapFrame H` is the law of two of a heap's monadic operations, its requests and
its notes of frees (not its note of environment steps, `HeapReg.envNote`): they run on the whole
thread state, and write only its heap and its oracle counters. It is the Core's frame judgement
`Fixes` (`FVM/Core/Effects/Fixes.lean`) at the projection `StG.nonHeap` onto every other field. The
whole memory (below), the launch's heap `Regioned H`, the registry's heap `WithReg I H` and the
logging heaps `LogHeap S L` (from their requests, `LogAccessFrame`, `IR/Concurrency/LogHeap.lean`)
are instances, the guessing heap (`GMem pick`, `LogHeap (GThread pick) BOp`) among them: its
thread part's requests have `LogAccessFrame` (`fixes_gAccess`,
`IR/Concurrency/Bind/GuessFrame.lean`), so it has `LogHeap`'s (`instLHeapFrameGMem`). -/

/-- **Every field of a state but its heap and its oracle counters**: what no request of a heap
writes. -/
def StG.nonHeap {H : Type} (s : StG H) : StG Unit :=
  { mem := (), addrs := s.addrs, active := s.active, eh := s.eh, acts := s.acts,
    atexit := s.atexit, nextAct := s.nextAct, tagged := s.tagged, envHeld := s.envHeld,
    envKept := s.envKept, deferWhy := s.deferWhy, spawned := s.spawned, os := s.os,
    sig := s.sig }

/-- **Every field of a state but its heap, its oracle counters and its OS state**: what no OS
request of a heap writes (`LHeapFrame.osReq`). -/
def StG.nonHeapOs {H : Type} (s : StG H) : StG Unit := s.nonHeap.setOs (.init {})

/-- Two states that agree outside their heaps and counters agree outside those and their OS
states: a frame of a heap request is one of an OS request. -/
theorem StG.nonHeapOs_eq {H : Type} {s s' : StG H} (h : s.nonHeap = s'.nonHeap) :
    s.nonHeapOs = s'.nonHeapOs := by
  unfold StG.nonHeapOs; rw [h]

section FixesPrims
variable {H : Type} [HeapView H] {α : Type}

theorem fixes_ub (why : String) : Fixes StG.nonHeap (ub why : MG H α) := Fixes.throw' _
theorem fixes_unsupported (why : String) : Fixes StG.nonHeap (unsupported why : MG H α) :=
  Fixes.throw' _

omit [HeapView H] in
/-- An oracle's draw advances a counter only. -/
theorem fixes_choose (k : ChoiceKind) : Fixes StG.nonHeap (choose k : MG H Nat) :=
  Fixes.of_run fun o s l r s' h => by
    rw [SemM.run, choose_run] at h
    simp only [T.pure_eq, T.ret.injEq, Prod.mk.injEq] at h
    rw [← h.2.2]; rfl

omit [HeapView H] in
theorem fixes_chooseInt : Fixes StG.nonHeap (chooseInt : MG H Nat) := fixes_choose _

end FixesPrims

/-- The leaves of a proof of `Fixes StG.nonHeap`: the primitives, and each heap's law (extended
by `macro_rules` where a heap's instance is declared). -/
syntax "fixes_leaf" : tactic
macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact Fixes.pure' _)
macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact Fixes.throw' _)
macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact Fixes.get')
macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact Fixes.throwThe' _)
macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact Fixes.emit' _)
macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_ub _)
macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_unsupported _)
macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_chooseInt)
macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact fixes_choose _)

/-- The definitions a proof of `Fixes StG.nonHeap` unfolds. -/
syntax "fixes_unfold" : tactic
macro_rules | `(tactic| fixes_unfold) => `(tactic| unfold getMem)
macro_rules | `(tactic| fixes_unfold) => `(tactic| unfold setMem)
macro_rules | `(tactic| fixes_unfold) => `(tactic| unfold memRead)
macro_rules | `(tactic| fixes_unfold) => `(tactic| unfold memWrite)
macro_rules | `(tactic| fixes_unfold) => `(tactic| unfold liftMem)
macro_rules | `(tactic| fixes_unfold) => `(tactic| unfold stackWrite)
macro_rules | `(tactic| fixes_unfold) => `(tactic| unfold liftExcept)
macro_rules | `(tactic| fixes_unfold) => `(tactic| unfold getAddrs)

/-- **A proof of `Fixes StG.nonHeap` that follows the code**: the leaves, the monad's structure
(binds, maps, loops, branches, updates of the heap and the counters), case splits, and the
definitions `fixes_unfold` knows. -/
syntax "fixes_steps" : tactic
macro_rules
  | `(tactic| fixes_steps) => `(tactic| repeat' (first
    | with_reducible refine Fixes.bind ?_ fun _ => ?_
    | with_reducible refine Fixes.map ?_
    | with_reducible refine Fixes.seq_right ?_ ?_
    | with_reducible refine Fixes.discard ?_
    | with_reducible refine Fixes.forIn_list fun _ _ => ?_
    | with_reducible refine Fixes.mapM_list fun _ => ?_
    | with_reducible refine Fixes.foldlM_list fun _ _ => ?_
    | ((with_reducible refine Fixes.modify' ?_); intro _; rfl)
    | with_reducible refine Fixes.ite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.dite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.tryCatch' ?_ fun _ => ?_
    | fixes_leaf
    | split
    | fixes_unfold))

/-- **The requests on the whole memory** (`memAccess`) write only the heap and the counters,
whatever the heap's lens. -/
theorem fixes_memAccess {H : Type} [HeapView H] [HeapMem H] {β : Type} (r : CReq β) :
    Fixes StG.nonHeap (memAccess r : MG H β) := by
  cases r <;> (simp only [memAccess]; fixes_steps)

/-- **The plain OS requests write only the OS state** (`osReqPlain`). -/
theorem fixes_osReqPlain {H β : Type} (r : OSReq β) :
    Fixes StG.nonHeapOs (osReqPlain r : SemM Outcome (StG H) Event β) := by
  cases r <;> (simp only [osReqPlain]; fixes_steps)

/-- **The law beside `LHeap`**: a request of any thread (`LHeap.access`), and a note
of frees (`HeapReg.freeNote`), write only the heap and the oracle counters. The note of
environment steps (`HeapReg.envNote`) is not part of it. -/
class LHeapFrame (H : Type) [LHeap H] : Prop where
  /-- Every request writes only the heap and the counters. -/
  access : ∀ {β : Type} (w : Who) (r : CReq β), Fixes StG.nonHeap (LHeap.access (H := H) w r)
  /-- Every note of frees writes only the heap and the counters. -/
  freeNote : ∀ fs, Fixes StG.nonHeap (HeapReg.freeNote (H := H) fs)
  /-- Every OS request writes only the heap, the counters and the OS state; the plain one
  (`osReqPlain`) by default. -/
  osReq : ∀ {β : Type} (w : Who) (r : OSReq β), Fixes StG.nonHeapOs (LHeap.osReq (H := H) w r) := by
    intro _ _ r; exact fixes_osReqPlain r

/-- The whole memory: its requests are `memAccess`, its note of frees nothing. -/
instance : LHeapFrame Mem where
  access _ r := fixes_memAccess r
  freeNote _ := Fixes.pure' _

macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact LHeapFrame.access _ _)
macro_rules | `(tactic| fixes_leaf) => `(tactic| with_reducible exact LHeapFrame.freeNote _)

end LLVM2Lean.IR
