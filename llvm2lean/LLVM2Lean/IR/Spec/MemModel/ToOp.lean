import LLVM2Lean.IR.Spec.MemModel.Ops
import LLVM2Lean.IR.Spec.MemModel.Split

/-!
# One map from the semantics' requests to the memory instance's operations

`CReq.toOp : CReq β → Option (Op β)` maps a request of the semantics (`IR/Sem/Access.lean`) to the
operation of the memory instance (`IR/Memory/Model/Instance.lean`) it is at the whole memory, and
**one theorem** says so: `memAccess r` is `memOp stL id o` whenever `r.toOp = some o`
(`memAccess_toOp`; through the heap, `access_toOp`). A site that issues `r` through the heap is
then the instance's operation through the lens, with no lemma of its own (docs: what LLVM2Lean takes
from FVM, "The semantics' memory steps through the lens"). Over the heap split from the stack
(`Model.Heap`), the same request is the heap operation that lowers to `o` (`HOp.low`): through the
heap lens when `o` is plain (`access_toOp_plain`), and as its threaded family through the heap and
stack lenses when it is threaded (`access_toOp_thr`).

`toOp` answers `none` where the request is not an operation of the instance:
* the access policy's requests (`maskCopied`, `storeBack`, `poisonAt`, `poisonRun`, `finalize`,
  `poisonArg`, `poisonParam`), and the reads it masks (`load`,
  `readCStr`, `byvalBytes` with offsets `ur ≠ []`): they reach memory through the policy step
  (`poisonRun` is also an external call's `initializes` write, the environment step's);
* `fence` and `actExit` (an activation's exit, which a heap that judges `nofree` on the graph
  logs): no memory access;
* `since`, the age test `nofree` takes, which the semantics reads without a request
  (`HeapReg.newer`);
* the guarded or composed record writes the instance does not run as they are: `freeCopy` (its
  guard reads the memory, `memWrite_freeCopy_eq`), `pushFrame` (`pushFrame` then `charge`,
  `memWrite_pushFrameB_ltripleL`) and `setRegion` (a write of a field the rely keeps);
* `freeStack`: the free of a thread's whole stack at `pthread_exit` (`Mem.freeAll` of a list of
  blocks), which the instance has no operation for;
* `liveHeap`: the interpreter's heap cap, which reads every live heap block; the instance has no
  operation that answers it, though it reads only the global part (`liveHeap_glob`), and the
  reference semantics never reads it;
* `allocCopy` of more bytes than its block (`allocCopyRun`'s guard; never at the semantics' call,
  `byval_copy_read_eq`).

The table `IR/Spec/MemModel/Coverage.lean` lists these and the accesses that are not requests.
-/

namespace LLVM2Lean.IR
open FVM

open MemInst
variable {w : Who}

/-- **The instance's operation a request is** at the whole memory, if it is one (module doc).
Allocation's four requests map onto the instance's allocators: `alloca` and `malloc` to theirs,
`allocGlobal` and `allocFunc` to `alloc` at their kind, with the `unnamed`, `label`, space and
region arguments. -/
def CReq.toOp : {β : Type} → CReq β → Option (Op β)
  | _, .load sp t p a ur _ bar _ => if ur = [] ∧ bar = [] then some (.load sp t p a) else none
  | _, .store sp t p v a _ _ => some (.store sp t p v a)
  | _, .rmw t p a f _ _ _ => some (.rmw t p a f)
  | _, .fence _ => none
  | _, @CReq.copy move _ d s n _ => some (if move then .memmove d s n else .memcpy d s n)
  | _, .memset d v n _ => some (.memset d v n)
  | _, .readCStr p max ur => if ur = [] then some (.cStr p max) else none
  | _, .byvalBytes p n a ur => if ur = [] then some (.byvalBytes p n a) else none
  | _, .calloc k n ok c => some (.calloc k n ok c)
  | _, .realloc p n ok c => some (.realloc p n ok c)
  | _, .allocCopy n a bs c => if bs.length ≤ n then some (.allocCopy n a bs c) else none
  | _, .lifetime start p => some (.lifetime start p)
  | _, .initGlobal b t v => some (.initGlobal b t v)
  | _, .maskCopied .. => none
  | _, .storeBack .. => none
  | _, .poisonAt .. => none
  | _, .poisonRun .. => none
  | _, .finalize _ => none
  | _, .poisonArg .. => none
  | _, .poisonParam .. => none
  | _, .fixedOf b => some (.fixedOf b)
  | _, .liveOf b => some (.liveOf b)
  | _, .alloca size align d c => some (.alloca size align d c)
  | _, .malloc fam size align ok c => some (.malloc fam size align ok c)
  | _, .allocGlobal size align ro c u sp r _ =>
    some (.alloc size align (if ro then .const else .global) .alive c u false sp r)
  | _, .allocFunc c u l => some (.alloc 0 1 .func .alive c u l)
  | _, .free fam p => some (.free fam p)
  | _, .freeCopy _ => none
  | _, .pushFrame .. => none
  | _, .popFrame => some .popFrame
  | _, .freeStack _ => none
  | _, .stacksave c => some (.stacksave c)
  | _, .stackrestore tok => some (.stackrestore tok)
  | _, .setHidden b h => some (.setHidden b h)
  | _, .setFrameHidden h => some (.setFrameHidden h)
  | _, .setNoModRef bs v => some (.setNoModRef bs v)
  | _, .setRegion .. => none
  | _, .actMark _ => some .actMark
  | _, .actExit => none
  | _, .since .. => none
  | _, .liveHeap => none
  | _, .expose b => some (.escape b)

namespace MemInst

open LLVM2Lean FVM.SemM FVM.Memory MemModel

/-- **A request is the instance's operation through the lens**: at the whole memory, `memAccess r`
is `memOp stL id o` whenever `r.toOp = some o`, as programs. -/
theorem memAccess_toOp {β : Type} {r : CReq β} {o : Op β} (h : r.toOp = some o) :
    (memAccess r : M β) = memOp stL id o := by
  cases r with
  | load sp t p a ur ao bar =>
    simp only [CReq.toOp] at h
    split at h
    next hur =>
      obtain ⟨rfl, rfl⟩ := hur
      simp only [Option.some.injEq] at h
      subst h
      exact memRead_eq (Op.load sp t p a) _ fun _ => by simp only [Mem.loadViaUB_nil]; try rfl
    next => simp at h
  | readCStr p max ur =>
    simp only [CReq.toOp] at h
    split at h
    next hur =>
      subst hur
      simp only [Option.some.injEq] at h
      subst h
      exact memRead_eq (Op.cStr p max) _ fun _ => rfl
    next => simp at h
  | byvalBytes p n a ur =>
    simp only [CReq.toOp] at h
    split at h
    next hur =>
      subst hur
      simp only [Option.some.injEq] at h
      subst h
      exact memRead_eq (Op.byvalBytes p n a) _ fun _ => rfl
    next => simp at h
  | allocCopy n a bs c =>
    simp only [CReq.toOp] at h
    split at h
    next hl =>
      simp only [Option.some.injEq] at h
      subst h
      refine SemM.ext fun orc s => ?_
      rw [memAccess_allocCopy, ← liftMem_run_eq]
      congr 2
      funext m
      exact (run_allocCopy hl).symm
    next => simp at h
  | copy move d s n =>
    simp only [CReq.toOp, Option.some.injEq] at h
    subst h
    rw [memAccess_copy]
    by_cases hm : move
    · simp only [hm, ↓reduceIte]; exact memWrite_eq (Op.memmove d s n) _ fun _ => rfl
    · simp only [hm, ↓reduceIte]; exact memWrite_eq (Op.memcpy d s n) _ fun _ => rfl
  | rmw t p a f upd fail =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h; exact liftMem_eq (Op.rmw t p a f)
  | calloc k n ok c =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h; exact liftMem_eq (Op.calloc k n ok c)
  | realloc p n ok c =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h; exact liftMem_eq (Op.realloc p n ok c)
  | alloca size align d c =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h
    exact liftMem_eq (Op.alloca size align d c)
  | malloc fam size align ok c =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h
    exact liftMem_eq (Op.malloc fam size align ok c)
  | allocGlobal size align ro c u sp r _ =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h
    exact liftMem_eq (Op.alloc size align (if ro then .const else .global) .alive c u false sp r)
  | allocFunc c u l =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h
    exact liftMem_eq (Op.alloc 0 1 .func .alive c u l)
  | stacksave c =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h; exact liftMem_eq (Op.stacksave c)
  | store sp t p v a ao =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h
    exact memWrite_eq (Op.store sp t p v a) _ fun _ => rfl
  | memset d v n =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h
    exact memWrite_eq (Op.memset d v n) _ fun _ => rfl
  | lifetime start p =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h
    exact memWrite_eq (Op.lifetime start p) _ fun _ => rfl
  | initGlobal b t v =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h
    exact memWrite_eq (Op.initGlobal b t v) _ fun _ => rfl
  | free fam p =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h
    exact memWrite_eq (Op.free fam p) _ fun _ => rfl
  | popFrame =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h
    exact memWrite_eq Op.popFrame _ fun _ => rfl
  | stackrestore tok =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h
    exact memWrite_eq (Op.stackrestore tok) _ fun _ => rfl
  | setHidden b hd =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h
    exact memWrite_eq (Op.setHidden b hd) _ fun _ => rfl
  | setFrameHidden hd =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h
    exact memWrite_eq (Op.setFrameHidden hd) _ fun _ => rfl
  | setNoModRef bs v =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h
    exact memWrite_eq (Op.setNoModRef bs v) _ fun _ => rfl
  | fixedOf b =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h
    exact memRead_eq (Op.fixedOf b) _ fun _ => rfl
  | liveOf b =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h
    exact memRead_eq (Op.liveOf b) _ fun _ => rfl
  | actMark =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h
    exact memRead_eq Op.actMark _ fun _ => rfl
  | actExit => simp [CReq.toOp] at h
  | liveHeap => simp [CReq.toOp] at h
  | expose b =>
    simp only [CReq.toOp, Option.some.injEq] at h; subst h
    exact memWrite_eq (Op.escape b) _ fun _ => rfl
  | fence | maskCopied | storeBack | poisonAt | poisonRun | finalize | poisonArg | poisonParam
  | freeCopy | pushFrame | freeStack | setRegion | since =>
    simp [CReq.toOp] at h

/-- `memAccess_toOp` through the heap: at `Mem` a request issued by a site (`LHeap.access`) is the
instance's operation through the lens. -/
theorem access_toOp {β : Type} {r : CReq β} {o : Op β} (h : r.toOp = some o) :
    (LHeap.access (H := Mem) w r : M β) = memOp stL id o :=
  memAccess_toOp h

/-- **A request is the heap's plain operation**: a request that is the instance's operation `o`
(`toOp`), with `o` plain (`Op.stackUse`), is the heap operation that lowers to `o`, through the
heap lens (`memOpL_stL_plain`). -/
theorem access_toOp_plain {β : Type} {r : CReq β} {o : Op β} (h : r.toOp = some o)
    (hs : o.stackUse = false) {ho : HOp β} (hl : ho.low = .plain {} o) :
    (LHeap.access (H := Mem) w r : M β) = memOp heapL id ho :=
  (access_toOp h).trans (memOpL_stL_plain o ho hl (stackFree o hs))

/-- **A request is the heap's threaded family**: a request that is the instance's operation `o`
(`toOp`) is the family that lowers to `o` at each stack, through the heap and stack lenses
(`memOpL_stL_thr`). -/
theorem access_toOp_thr {β : Type} {r : CReq β} {o : Op β} (h : r.toOp = some o)
    {f : Stack → HOp (β × Stack)} (hl : ∀ k, (f k).low = .thr k o) :
    (LHeap.access (H := Mem) w r : M β) = memOpT heapL stackL id f :=
  (access_toOp h).trans (memOpL_stL_thr o f hl)

/-- `memAccess_toOp` run for run. -/
theorem run_memAccess_toOp {β : Type} {r : CReq β} {o : Op β} (h : r.toOp = some o) (orc : Orc)
    (s : St) : (memAccess r : M β).run orc s = (memOp stL id o : M β).run orc s := by
  rw [memAccess_toOp h]

/-! ## A `byval` copy: the guard holds at the call -/

/-- **A `byval` copy of bytes read by `g`**, each answer `n` bytes long: the request `allocCopy` is
`memOp` (the shape of a `byval` argument, `abiCheck` then `makeCopies`: read, draw the address, copy; `toOp`'s guard
discharged by the read). -/
theorem byval_copy_eq {β : Type} {n : Nat} (g : Mem → Except Outcome (List Byte))
    (hg : ∀ mm bs, g mm = .ok bs → bs.length = n) (al : Nat) (k : Ptr → M β) :
    (do let bs ← memRead g; let c ← chooseInt; let q ← liftMem (·.allocCopy n al bs c); k q) =
      (do let bs ← memRead g; let c ← chooseInt
          let q ← (memOp stL id (Op.allocCopy n al bs c) : M Ptr); k q) :=
  memRead_bind_congr fun mm bs h => by
    have hl : bs.length ≤ n := Nat.le_of_eq (hg mm bs h)
    have e : ∀ c, (liftMem (·.allocCopy n al bs c) : M Ptr) = memOp stL id (Op.allocCopy n al bs c) :=
      fun c => memAccess_toOp (r := .allocCopy n al bs c) (by simp [CReq.toOp, hl])
    simp only [e]

/-- A `byval` argument's copy of the bytes it reads (after `maskUnread`, `h`): no hypothesis left. -/
theorem byval_copy_read_eq {β : Type} (h : Mem → Mem) (src : PPtr) (n a al : Nat)
    (k : Ptr → M β) :
    (do let bs ← memRead fun mm => (h mm).byvalBytes src n a
        let c ← chooseInt; let q ← liftMem (·.allocCopy n al bs c); k q) =
      (do let bs ← memRead fun mm => (h mm).byvalBytes src n a
          let c ← chooseInt; let q ← (memOp stL id (Op.allocCopy n al bs c) : M Ptr); k q) :=
  byval_copy_eq _ (fun _ _ hb => byvalBytes_length hb) al k

/-! ## `ptrtoint`'s exposure -/

/-- **`ptrtoint`'s exposure** (`exposeR`, `IR/Sem/HeapClass.lean`; `castVal`, also in constant
evaluation): the pointers the environment holds (the access policy's state, outside the memory),
then the request `expose`, the instance's `escape` of the block. -/
theorem exposeR_eq (q : Ptr) :
    (exposeR q : M Unit) =
      (do modify fun s : St => s.noteHeld (HeapReg.recsOf s.mem) [q]
          (memOp stL id (Op.escape q.blk) : M Unit)) := by
  unfold exposeR
  rw [access_toOp (r := .expose q.blk) rfl]

end MemInst

end LLVM2Lean.IR
