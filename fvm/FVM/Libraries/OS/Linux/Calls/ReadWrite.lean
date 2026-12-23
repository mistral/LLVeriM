import FVM.Libraries.OS.Linux.Calls.Basic

/-!
# `read` and `write` on a description

Provisional: a release may change it without an alias (CONTRIBUTING, "Stability tiers").

The operations of `read` and `write` on the open file description a descriptor names, each one
kernel critical section that the descriptor's lookup, position lock and put surround
(`Descriptor.sectionOf`) (docs: operating system, "Descriptors"). Each follows `vfs_read` and
`vfs_write` of Linux v6.18.66 (`fs/read_write.c:554-569, :668-683`), test by test:

1. **The access mode**: a description not open for the access fails with `EBADF`.
2. **The count**: a count above the largest signed value fails with `EFAULT`, since the kernel
   tests the caller's range before the count's sign, and no range is that long (kernel reading
   K03). A description with an offset fails with `EINVAL` when the offset plus the count passes
   the largest signed value (`rw_verify_area`, `fs/read_write.c:453-472`).
3. **The object**: a directory's `read` fails with `EISDIR`; an outside stream or a regular file
   moves at most `MAX_RW_COUNT` bytes (`moved`), and a count of `0` moves none, without asking
   the environment. A pipe, and a regular file opened to append, are not modelled yet.
4. **The bytes**: the environment answers how many bytes move and which (`Ask.input`,
   `Ask.output`, `Ask.fileRead`, `Ask.fileWrite`); an outside stream's bytes are also events for
   the outside world. A failed call moves nothing and emits nothing. The offset, when the
   description has one, grows by the bytes moved.

What the caller's buffer allows is the language's: the instance copies the bytes in or out under
its own access check, so the kernel's fault in the middle of a buffer is ruled on before the
kernel would see it.
-/

namespace FVM.OS.Linux.ReadWrite

open X86_64

variable {X P : Type}

/-- **What a body does before the environment answers**: ask it a question, or settle on a
result (`none`: a case the library does not model) without asking. -/
inductive Plan where
  /-- ask the environment `q` -/
  | ask (q : Ask)
  /-- give `r` without asking -/
  | settle (r : Option Result)
  deriving DecidableEq, Repr

/-- The result of a failure with error number `n`. -/
def fails (n : Nat) : Option Result := some (.error ⟨n⟩)

/-- Whether access mode `m` allows reading. -/
def readable : AccessMode → Bool
  | .read | .readWrite => true
  | .write => false

/-- Whether access mode `m` allows writing. -/
def writable : AccessMode → Bool
  | .write | .readWrite => true
  | .read => false

/-- **How many bytes a call with `count` moves at most**: `count`, capped at `MAX_RW_COUNT`. -/
def moved (count : Nat) : Nat := min count MAX_RW_COUNT

/-- Description `e` with its offset, if it has one, grown by `k`. -/
def advance (e : Description) (k : Nat) : Description := { e with offset := e.offset.map (· + k) }

/-- The tests shared by `read` and `write` before the object's own (`vfs_read`, `vfs_write`):
the access mode, the count's range, and the offset plus the count. -/
def checks (allowed : AccessMode → Bool) (count : Nat) (e : Description) : Option Result :=
  if !allowed e.mode then fails ErrorNumber.EBADF
  else if largestSigned < count then fails ErrorNumber.EFAULT
  else match e.offset with
    | some o => if largestSigned < o + count then fails ErrorNumber.EINVAL else none
    | none => none

/-- **What a `read` of `count` bytes does first**, on description `e` if open. -/
def readPlan (count : Nat) : Option Description → Plan
  | none => .settle (fails ErrorNumber.EBADF)
  | some e =>
    match checks readable count e with
    | some r => .settle (some r)
    | none =>
      match e.target, e.offset with
      | .directory _, _ => .settle (fails ErrorNumber.EISDIR)
      | .stream x, _ =>
        if count = 0 then .settle (some (.value 0)) else .ask (.input x (moved count))
      | .file i, some o =>
        if count = 0 then .settle (some (.value 0)) else .ask (.fileRead i o (moved count))
      | .file _, none | .pipeRead _, _ | .pipeWrite _, _ => .settle none

/-- **What a `write` of `count` bytes does first**, on description `e` if open. -/
def writePlan (count : Nat) : Option Description → Plan
  | none => .settle (fails ErrorNumber.EBADF)
  | some e =>
    match checks writable count e with
    | some r => .settle (some r)
    | none =>
      match e.target, e.offset with
      | .stream x, _ =>
        if count = 0 then .settle (some (.value 0)) else .ask (.output x (moved count))
      | .file i, some o =>
        if e.append then .settle none
        else if count = 0 then .settle (some (.value 0)) else .ask (.fileWrite i o (moved count))
      | .file _, none | .directory _, _ | .pipeRead _, _ | .pipeWrite _, _ => .settle none

/-- The question of a plan, `Ask.none` when it settles. -/
def Plan.question : Plan → Ask
  | .ask q => q
  | .settle _ => .none

/-- The events of a stream's bytes `b`, made by `event`; none for another target. -/
def streamEvents (event : Nat → List UInt8 → StreamEvent) (t : Target) (b : List UInt8) :
    List StreamEvent :=
  match t with
  | .stream x => [event x b]
  | _ => []

/-- **The `read` of `count` bytes into `buf`** from description `d` (`ksys_read`,
`fs/read_write.c:706-727`): the environment's bytes, at most `moved count` of them, copied out to
the caller, the offset grown by their number, an outside stream's bytes an input event. -/
def read (buf : P) (count : Nat) (d : Nat) : Spec X Unit P (Option Result) where
  ask _ s _ := (readPlan count (s.descriptionAt d)).question
  step _ ans _ s :=
    match s.descriptionAt d, readPlan count (s.descriptionAt d) with
    | _, .settle r => give s r
    | none, .ask _ => give s none
    | some e, .ask _ =>
      match ans with
      | .bytes b =>
        let b := b.take (moved count)
        (s.setDescription d (advance e b.length),
          { result := some (.value b.length), copyOut := some (buf, b),
            events := streamEvents .input e.target b })
      | .fail err => give s (some (.error err))
      | _ => give s none

/-- **The `write` of `count` bytes from `buf`** to description `d` (`ksys_write`,
`fs/read_write.c:729-752`): the caller's bytes, at most `moved count` of them, copied in; as many
as the environment takes are written, the offset grown by their number, an outside stream's bytes
an output event. A failure writes nothing. -/
def write (buf : P) (count : Nat) (d : Nat) : Spec X Unit P (Option Result) where
  copyIn _ s _ := match writePlan count (s.descriptionAt d) with
    | .ask _ => some (buf, moved count)
    | .settle _ => none
  ask _ s _ := (writePlan count (s.descriptionAt d)).question
  step _ ans seen s :=
    match s.descriptionAt d, writePlan count (s.descriptionAt d) with
    | _, .settle r => give s r
    | none, .ask _ => give s none
    | some e, .ask _ =>
      match ans with
      | .number k =>
        let k := min k (moved count)
        (s.setDescription d (advance e k),
          { result := some (.value k),
            events := streamEvents .output e.target (seen.bytes.take k) })
      | .fail err => give s (some (.error err))
      | _ => give s none

/-! ## Their touches fit -/

theorem read_puts (buf : P) (count d : Nat) (ans : Answer) (seen : Seen) (s : State X) :
    ((read buf count d).step () ans seen s).2.puts = [] := by
  simp only [read]
  repeat' split
  all_goals rfl

theorem write_puts (buf : P) (count d : Nat) (ans : Answer) (seen : Seen) (s : State X) :
    ((write buf count d).step () ans seen s).2.puts = [] := by
  simp only [write]
  repeat' split
  all_goals rfl

/-- **`read` touches no kernel location** of its own: no lock, no update, no store. -/
theorem read_touchesOk (buf : P) (count d : Nat) : (read (X := X) buf count d).TouchesOk :=
  .of_quiet (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ ans seen s => read_puts buf count d ans seen s)

/-- **`write` touches no kernel location** of its own: no lock, no update, no store. -/
theorem write_touchesOk (buf : P) (count d : Nat) : (write (X := X) buf count d).TouchesOk :=
  .of_quiet (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ ans seen s => write_puts buf count d ans seen s)

end FVM.OS.Linux.ReadWrite
