import FVM.Libraries.OS.Linux.Calls.Descriptor

/-!
# `close`

Provisional: a release may change it without an alias (CONTRIBUTING, "Stability tiers").

`close` frees a slot of the descriptor table and drops the reference the slot held on its open
file description, in sections as Linux's code makes them (`fs/open.c:1575-1603`, Linux v6.18.66)
(docs: operating system, "Descriptors"):

1. **The table section** (`file_close_fd`, `fs/file.c:850-860, :692-708`): under the table's lock,
   a relaxed read of the slot; an empty slot fails with `EBADF`, otherwise a relaxed store empties
   the slot and the slot is freed.
2. **The flush** (`filp_flush`, `fs/open.c:1539-1557`, then `fput_close_sync`,
   `fs/file_table.c:607-611`, `include/linux/file_ref.h:178-190`): a relaxed read of the
   description's reference count, then one fully ordered update: a compare-and-exchange from one
   reference to dead when the read gave one, a decrement otherwise. The exchange that succeeds
   drops the last reference, and the state forgets the description. An outside stream's flush is
   the environment's answer (`Ask.close`), and is the call's result.
3. **The put and the release** of `Descriptor`, when the exchange failed or the decrement dropped
   the last reference: a fully ordered decrement, then a release compare-and-exchange to dead.

The slot is freed whatever the flush answers, so a second `close` of the descriptor fails with
`EBADF` (reading K01).
-/

namespace FVM.OS.Linux.Close

open FVM.Memory.WeakModels X86_64

/-- **Where a `close` is.** -/
inductive Phase where
  /-- the table section, on descriptor `k` -/
  | table (k : Nat)
  /-- the flush of description `d`, and the drop of its reference -/
  | flush (d : Nat)
  /-- a decrement of description `d`'s reference count, then the call returns `r` -/
  | put (d : Nat) (r : Result)
  /-- the release of description `d`, then the call returns `r` -/
  | release (d : Nat) (r : Result)
  deriving DecidableEq, Repr

variable {X P : Type}

/-- **The table section** on descriptor `k` (`fs/file.c:850-860, :692-708`): the table's lock,
a relaxed read of the slot; an empty slot fails with `EBADF`; a slot that names description `d`
is emptied by a relaxed store and freed, and the flush of `d` follows. -/
def table (k : Nat) : Spec X Unit P (Next Phase) where
  locks _ _ := [.tableLock]
  peeks _ _ := [(.slot k, .relaxed)]
  step _ _ seen s := match seen.peeks with
    | [v] => match slotDescription v with
      | none => give s (.fail ErrorNumber.EBADF)
      | some d =>
        (s.freeSlot k,
          { result := .step (.flush d),
            puts := [{ word := .slot k, ordering := .relaxed, value := 0 }] })
    | _ => give s .unsupported

/-- The outside stream behind description `d`, if it is one. -/
def streamOf (s : State X) (d : Nat) : Option Nat :=
  match s.descriptionAt d with
  | some { target := .stream e, .. } => some e
  | _ => none

/-- **The flush's update** of description `d`'s reference count, after its read gave `vs`: a
fully ordered compare-and-exchange from one reference to dead when the read gave one
(`include/linux/file_ref.h:182-185`), a fully ordered decrement otherwise (`:189`). -/
def flushUpdate (d : Nat) (vs : List Int) : Update :=
  if vs = [1] then
    { word := .referenceCount d, ordering := .relaxed, fenced := true,
      function := .compareExchange 1 deadCount }
  else Descriptor.addReference d (-1)

/-- **The flush** of description `d` (`fs/open.c:1584, :1590-1603`): the reference count read
relaxed, then its update (`flushUpdate`); an outside stream asks the environment whether its
flush fails. The exchange that succeeds forgets the description; a failed exchange goes on with a
decrement, and a decrement that drops the last reference with the release. The result is the
flush's: `0`, or the error the environment answers. -/
def flush (d : Nat) : Spec X Unit P (Next Phase) where
  peeks _ _ := [(.referenceCount d, .relaxed)]
  update _ _ vs := some (flushUpdate d vs)
  ask _ s _ := match streamOf s d with
    | some e => .close e
    | none => .none
  step _ ans seen s :=
    let r : Result := match ans with
      | .fail e => .error e
      | _ => .value 0
    if seen.peeks = [1] then
      if seen.update = some 1 then give (s.dropDescription d) (.done r)
      else give s (.step (.put d r))
    else if seen.update = some 1 then give s (.step (.release d r))
    else give s (.done r)

/-- **The section of each phase** of a `close`. -/
def sectionOf : Phase → Spec X Unit P (Next Phase)
  | .table k => table k
  | .flush d => flush d
  | .put d r => Descriptor.put d (.step (.release d r)) (.done r)
  | .release d r => Descriptor.release d (.done r)

/-! ## The sections' touches fit their words -/

theorem table_touchesOk (k : Nat) : (table (X := X) (P := P) k).TouchesOk := by
  refine ⟨fun _ _ w hw => ?_, fun _ _ _ u hu => by simp [table] at hu,
    fun _ _ seen s p hp => ?_⟩
  · simp [table] at hw; subst hw; rfl
  · simp only [table] at hp
    repeat' split at hp
    all_goals simp_all [give, Touch.fits, Word.drawn]

theorem flush_touchesOk (d : Nat) : (flush (X := X) (P := P) d).TouchesOk := by
  refine ⟨fun _ _ w hw => by simp [flush] at hw, fun _ _ vs u hu => ?_,
    fun _ _ seen s p hp => ?_⟩
  · simp only [flush, Option.some.injEq] at hu
    subst hu
    unfold flushUpdate
    split <;> rfl
  · simp only [flush] at hp
    repeat' split at hp
    all_goals simp [give] at hp

/-- **Every section of a `close` fits.** -/
theorem sectionOf_touchesOk (c : Phase) : (sectionOf (X := X) (P := P) c).TouchesOk := by
  cases c with
  | table k => exact table_touchesOk k
  | flush d => exact flush_touchesOk d
  | put d r => exact Descriptor.put_touchesOk d _ _
  | release d r => exact Descriptor.release_touchesOk d _

end FVM.OS.Linux.Close
