import FVM.Libraries.OS.Linux.Calls.Basic

/-!
# Calls on a descriptor: lookup, position lock and reference

Provisional: a release may change it without an alias (CONTRIBUTING, "Stability tiers").

A call on a descriptor (`read`, `write`, `lseek`, `fstat`) finds the open file description behind
it, may take the description's position lock, runs its own operation on the description, and
drops the reference it took, each part a kernel critical section as Linux's code makes it
(`fs/file.c`, `include/linux/file_ref.h`, Linux v6.18.66) (docs: operating system,
"Descriptors"):

1. **The lookup** (`fdget`, `fs/file.c:1153-1181`): an acquire read of the number of threads
   sharing the table, and a relaxed read of the descriptor's slot. A table no other thread shares
   lends the description without a reference. Otherwise a fully ordered increment of the
   description's reference count takes a reference (`fs/file.c:1009, :1025`;
   `include/linux/file_ref.h:78-108`). An increment that reads a dead count, below `0`, fails, and
   the lookup starts again; one that reads no reference, `0`, between a last put and its release,
   takes the reference all the same, so that release fails.
2. **The re-check** (`fs/file.c:1042-1044`), after a reference is taken: the slot read again. A
   slot that names another description drops the reference and starts the lookup again.
3. **The position test** (`fdget_pos`, `fs/file.c:1200-1239`), for a call that moves the offset,
   on a regular file or a directory: a relaxed read of the reference count. A shared description,
   or a directory, takes the position lock (`Word.offsetLock`) for the operation.
4. **The operation**, the call's own section (`Operation.body`), under the position lock when
   taken.
5. **The put** (`fdput`, `include/linux/file.h:60-63`; `fput`, `fs/file_table.c:579-583`), when a
   reference was taken: a fully ordered decrement. One that drops the last reference leaves a
   **release** (`fs/file.c:68-92`): a release compare-and-exchange from no reference to dead, in a
   section of its own, which forgets the description when it succeeds.

Each section reads, updates at most once, then writes, so a part that would read after an update
starts a new section. The reference count is drawn (`Word.drawn`): its reads and updates draw their
sources, and the transitions follow the values drawn (`Seen`).
-/

namespace FVM.OS.Linux.Descriptor

open FVM.Memory.WeakModels X86_64

/-- **Where a call on a descriptor is**, over the call's own operation `O`. -/
inductive Phase (O : Type) where
  /-- the lookup of descriptor `k` -/
  | lookup (k : Nat) (op : O)
  /-- slot `k` read again, after a reference taken on description `d` -/
  | recheck (k d : Nat) (op : O)
  /-- the position test on description `d`; `cloned` when a reference was taken -/
  | position (d : Nat) (cloned : Bool) (op : O)
  /-- the operation on description `d`, under its position lock when `locked` -/
  | operate (d : Nat) (cloned locked : Bool) (op : O)
  /-- the reference on description `d` dropped, then the call returns `r` -/
  | put (d : Nat) (r : Result)
  /-- the last reference on description `d` dropped: it is marked dead, then the call returns
  `r` -/
  | release (d : Nat) (r : Result)
  /-- the last reference on stale description `d` dropped by the re-check: it is marked dead,
  then the lookup of descriptor `k` starts again -/
  | releaseStale (k d : Nat) (op : O)
  deriving DecidableEq, Repr

/-- **What an operation on a description supplies**, over the state's extension `X`, pointers
`P` and operations `O`. -/
structure Operation (X P O : Type) where
  /-- whether the call moves the description's offset, and so takes its position lock when the
  description is shared (`fdget_pos` rather than `fdget`) -/
  positioned : O → Bool
  /-- the operation's section on description `d`: the call's result, or `none` for a case the
  library does not model -/
  body : O → Nat → Spec X Unit P (Option Result)

variable {X P O C : Type}

/-- **Whether a description has a position lock**: Linux sets `FMODE_ATOMIC_POS` on regular files
and directories only (`fs/open.c:933-934`). -/
def atomicPosition : Target → Bool
  | .file _ | .directory _ => true
  | .stream _ | .pipeRead _ | .pipeWrite _ => false

/-- The section after the lookup has found description `d`: the position test when the call moves
the offset of a description that has a position lock, the operation otherwise. -/
def found (ops : Operation X P O) (s : State X) (d : Nat) (cloned : Bool) (op : O) : Phase O :=
  match s.descriptionAt d with
  | some e => if ops.positioned op && atomicPosition e.target then .position d cloned op
    else .operate d cloned false op
  | none => .operate d cloned false op

/-- A fully ordered addition of `k` to description `d`'s reference count. -/
def addReference (d : Nat) (k : Int) : Update :=
  { word := .referenceCount d, ordering := .relaxed, fenced := true, function := .add k }

/-- **The lookup** of descriptor `k` (`fs/file.c:1153-1181`): the table's sharers read acquire,
the slot read relaxed; on a shared table, a fully ordered reference taken. An empty slot fails
with `EBADF`; an increment that reads a dead count, below `0`, starts the lookup again
(`fs/file.c:1025-1026`). One that reads `0`, no reference, takes the reference, as Linux's
`file_ref_get` does (`include/linux/file_ref.h:108`, which keeps the count minus one). -/
def lookup (ops : Operation X P O) (k : Nat) (op : O) : Spec X Unit P (Next (Phase O)) where
  peeks _ _ := [(.tableSharers, .acquire), (.slot k, .relaxed)]
  update _ _ vs := match vs with
    | [n, v] => if 1 < n then (slotDescription v).map (addReference · 1) else none
    | _ => none
  step _ _ seen s := match seen.peeks with
    | [n, v] => match slotDescription v with
      | none => give s (.fail ErrorNumber.EBADF)
      | some d =>
        if 1 < n then
          match seen.update with
          | some c =>
            if 0 ≤ c then give s (.step (.recheck k d op)) else give s (.step (.lookup k op))
          | none => give s .unsupported
        else give s (.step (found ops s d false op))
    | _ => give s .unsupported

/-- **The re-check** of descriptor `k` after a reference on description `d`
(`fs/file.c:1042-1044`): the slot read again; another value drops the reference, fully ordered,
and starts the lookup again, through a release when the reference was the last. -/
def recheck (ops : Operation X P O) (k d : Nat) (op : O) : Spec X Unit P (Next (Phase O)) where
  peeks _ _ := [(.slot k, .relaxed)]
  update _ _ vs := if vs = [(d : Int) + 1] then none else some (addReference d (-1))
  step _ _ seen s :=
    if seen.peeks = [(d : Int) + 1] then give s (.step (found ops s d true op))
    else if seen.update = some 1 then give s (.step (.releaseStale k d op))
    else give s (.step (.lookup k op))

/-- **The position test** on description `d` (`fs/file.c:1200-1209`): its reference count read
relaxed; a count other than one, or a directory, takes the position lock. -/
def position (d : Nat) (cloned : Bool) (op : O) : Spec X Unit P (Next (Phase O)) where
  peeks _ _ := [(.referenceCount d, .relaxed)]
  step _ _ seen s :=
    let directory := match s.descriptionAt d with
      | some { target := .directory _, .. } => true
      | _ => false
    give s (.step (.operate d cloned (seen.peeks != [1] || directory) op))

/-- What the call does after its operation: return its result, through the put when a reference
was taken. -/
def afterOperation (d : Nat) (cloned : Bool) : Option Result → Next (Phase O)
  | some r => if cloned then .step (.put d r) else .done r
  | none => .unsupported

/-- **The operation** on description `d`: the operation's own section, with the position lock
taken first when `locked`. -/
def operate (body : Spec X Unit P (Option Result)) (d : Nat) (cloned locked : Bool) :
    Spec X Unit P (Next (Phase O)) where
  locks _ s := (if locked then [.offsetLock d] else []) ++ body.locks () s
  peeks _ s := body.peeks () s
  copyIn _ s vs := body.copyIn () s vs
  update _ s vs := body.update () s vs
  ask _ s vs := body.ask () s vs
  step _ ans seen s :=
    ((body.step () ans seen s).1, (body.step () ans seen s).2.mapResult (afterOperation d cloned))
  ready _ s := body.ready () s

/-- **The put** of a reference on description `d` (`include/linux/file_ref.h:139-161`): a fully
ordered decrement; one that reads the last reference goes on with the release `release d`,
otherwise the call goes on as `after` says. -/
def put (d : Nat) (release : Next C) (after : Next C) : Spec X Unit P (Next C) where
  update _ _ _ := some (addReference d (-1))
  step _ _ seen s := if seen.update = some 1 then give s release else give s after

/-- **The release** of description `d` (`fs/file.c:68-92`): a release compare-and-exchange of
its reference count from no reference to dead, unfenced; when it succeeds the description is
forgotten. A failed exchange, after a lookup took a reference meanwhile, leaves it. Either way the
call goes on as `after` says. -/
def release (d : Nat) (after : Next C) : Spec X Unit P (Next C) where
  update _ _ _ := some
    { word := .referenceCount d, ordering := .release, fenced := false,
      function := .compareExchange 0 deadCount }
  step _ _ seen s := if seen.update = some 0 then give (s.dropDescription d) after else give s after

/-- **The section of each phase** of a call on a descriptor. -/
def sectionOf (ops : Operation X P O) : Phase O → Spec X Unit P (Next (Phase O))
  | .lookup k op => lookup ops k op
  | .recheck k d op => recheck ops k d op
  | .position d cloned op => position d cloned op
  | .operate d cloned locked op => operate (ops.body op d) d cloned locked
  | .put d r => put d (.step (.release d r)) (.done r)
  | .release d r => release d (.done r)
  | .releaseStale k d op => release d (.step (.lookup k op))

/-! ## The sections' touches fit their words -/

theorem lookup_touchesOk (ops : Operation X P O) (k : Nat) (op : O) :
    (lookup ops k op).TouchesOk := by
  refine ⟨fun _ _ w hw => by simp [lookup] at hw, fun _ _ vs u hu => ?_,
    fun _ _ seen s p hp => ?_⟩
  · simp only [lookup] at hu
    split at hu
    · split at hu
      · simp only [Option.map_eq_some_iff] at hu
        obtain ⟨d, -, rfl⟩ := hu
        rfl
      · simp at hu
    · simp at hu
  · simp only [lookup] at hp
    repeat' split at hp
    all_goals simp [give] at hp

theorem recheck_touchesOk (ops : Operation X P O) (k d : Nat) (op : O) :
    (recheck ops k d op).TouchesOk := by
  refine ⟨fun _ _ w hw => by simp [recheck] at hw, fun _ _ vs u hu => ?_,
    fun _ _ seen s p hp => ?_⟩
  · simp only [recheck] at hu
    split at hu
    · simp at hu
    · cases hu; rfl
  · simp only [recheck] at hp
    repeat' split at hp
    all_goals simp [give] at hp

theorem position_touchesOk (d : Nat) (cloned : Bool) (op : O) :
    (position (X := X) (P := P) d cloned op).TouchesOk :=
  .of_quiet (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)

/-- **The operation fits when its body fits**: the position lock is a keyed word. -/
theorem operate_touchesOk {body : Spec X Unit P (Option Result)} (h : body.TouchesOk) (d : Nat)
    (cloned locked : Bool) : (operate (O := O) body d cloned locked).TouchesOk := by
  refine ⟨fun a s w hw => ?_, fun a s vs u hu => h.2.1 a s vs u hu,
    fun a ans seen s p hp => h.2.2 a ans seen s p hp⟩
  simp only [operate, List.mem_append] at hw
  rcases hw with hw | hw
  · split at hw
    · simp at hw; subst hw; rfl
    · simp at hw
  · exact h.1 a s w hw

theorem put_touchesOk (d : Nat) (release after : Next C) :
    (put (X := X) (P := P) d release after).TouchesOk := by
  refine ⟨fun _ _ w hw => by simp [put] at hw, fun _ _ _ u hu => ?_, fun _ _ _ _ p hp => ?_⟩
  · simp only [put, Option.some.injEq] at hu; subst hu; rfl
  · simp only [put] at hp
    split at hp <;> simp [give] at hp

theorem release_touchesOk (d : Nat) (after : Next C) :
    (release (X := X) (P := P) d after).TouchesOk := by
  refine ⟨fun _ _ w hw => by simp [release] at hw, fun _ _ _ u hu => ?_, fun _ _ _ _ p hp => ?_⟩
  · simp only [release, Option.some.injEq] at hu; subst hu; rfl
  · simp only [release] at hp
    split at hp <;> simp [give] at hp

/-- **Every section of a call on a descriptor fits**, when every operation's body fits. -/
theorem sectionOf_touchesOk (ops : Operation X P O) (h : ∀ op d, (ops.body op d).TouchesOk)
    (c : Phase O) : (sectionOf ops c).TouchesOk := by
  cases c with
  | lookup k op => exact lookup_touchesOk ops k op
  | recheck k d op => exact recheck_touchesOk ops k d op
  | position d cloned op => exact position_touchesOk d cloned op
  | operate d cloned locked op => exact operate_touchesOk (h op d) d cloned locked
  | put d r => exact put_touchesOk d _ _
  | release d r => exact release_touchesOk d _
  | releaseStale k d op => exact release_touchesOk d _

/-! ## The sections keep the state's frame -/

/-- **Every section of a call on a descriptor keeps the state's frame**, when every operation's
body does: no version written, no id taken, no description made. -/
theorem sectionOf_keepsFrame (ops : Operation X P O) (h : ∀ op d, (ops.body op d).KeepsFrame)
    (c : Phase O) : (sectionOf ops c).KeepsFrame := by
  intro a ans seen s
  cases c with
  | operate d cloned locked op => exact h op d () ans seen s
  | _ =>
    simp only [sectionOf, lookup, recheck, position, put, release]
    repeat' split
    all_goals simp [give]

end FVM.OS.Linux.Descriptor
