import LLVM2Lean.IR.Sem.Libc.StrWrite

/-!
# The C library's state: `strtok`, `strtok_r`, `__strtok_r`, `strerror` (`LibStateFn`)

(docs: library functions, "Built-in C library functions"; modules and global values, "The start
link")

`Libc.execLibState` runs the functions that keep state between calls or return a pointer into the
library's own objects. `Libc.exec` (`IR/Sem/Libc.lean`) dispatches to it. The objects are link
objects: the start link (`Start.link`) adds them when the module declares the function
(`libStateObjects`), and the functions find them by name in the module, as the ctype cells are
found. A module the link has not seen has none, and a call is `unsupported`.

* **`strtok`'s saved pointer** (ledger row L17). One pointer per process, shared by every thread:
  C17 7.24.5.8 does not require `strtok` to avoid data races with itself, and musl keeps a
  `static char *p`. It is the link
  object `__llvm2lean.strtok`, null at startup, which only the library reads and writes:
  `inaccessiblemem` for the calls' `memory(...)`, the library's own state (`Fn.effects`). Its
  write is one of the whole object, as `errno`'s (`errnoStore`), so that the step's shape stays
  reads, then one store (the NUL), then writes (`IR/Concurrency/Bind/LogShape.lean`).
* **A search** (`tokStep`) is glibc's `__strtok_r`, which its `strtok` calls with its own saved
  pointer: from the string's start, or with a null first argument from the saved pointer, it skips
  the delimiters, then reads the token to the next delimiter or the NUL (C17 7.24.5.8p3-4). A
  delimiter that ends the token is overwritten by a NUL, and the saved pointer is set past it; a
  token that ends at the NUL, or no token, saves the pointer to the NUL, so that every later
  search from it returns null (C17 7.24.5.8p4), as glibc's does. Both strings are read to their
  NULs (C17 7.1.1p1, 7.1.4p1: an argument that is no string is UB, ledger row L04), the `captures`
  bar applies to them (`readStrPair`), and the write of the NUL into a string literal is UB, a
  write into a constant block.
* **A null first argument with no saved string** is UB: C17 7.24.5.8p2 makes the first call of a
  sequence take a non-null string (glibc's search then reads through null; musl returns null). The
  same holds of `strtok_r` with a null `*saveptr`.
* **`strtok` keeps its argument.** The string's pointer outlives the call in the saved pointer:
  a `captures(…)` short of full capture on its first parameter is UB (`ArgEffect.kept`).
* **`strtok_r` and `__strtok_r`** (POSIX) keep the saved pointer in the caller's `*saveptr`, an
  argument read on a call with a null string and written on every call, with its checks
  (`cArea`): no link object. A search whose token a delimiter ends stores twice, the NUL and
  `*saveptr`, which a step of a launch's heap does not hold: there, after the call's UB, it is
  `unsupported`. The threaded interpreter's poisoning heap runs both stores, and over the guessing
  heap every C-string read is `unsupported` before any store.
* **`restrict`** (C17 7.24.5.8p1, POSIX `strtok_r`): the NUL written into the string may not
  overlap the delimiters, nor `*saveptr` either string (`overlapUB`).
* **`strerror`** (C17 7.24.6.2) returns a fresh block of the C library's read-only family
  (`Fam.libRO`) holding the message and its NUL, and frees the block of the call before (ledger row
  L14). A write through a result is UB, a store into read-only memory (C17 7.24.6.2p4: "The array
  pointed to shall not be modified by the program"), and so is a `free` of one. POSIX
  says "The returned string pointer might be invalidated or the string content might be overwritten
  by a subsequent call to strerror()", so an access through an earlier result is UB, an access to
  a freed block. glibc frees and reallocates a per-thread buffer only for a number it names no
  message for; the semantics takes POSIX's bound for every number. The last result is the link
  object `__llvm2lean.strerror`, one pointer per process, null at startup, which only the library
  reads and writes (`inaccessiblemem`, as `strtok`'s saved pointer). So a later call from any
  thread frees it, as POSIX allows, and two threads' calls without an order between them race on
  it (POSIX: `strerror` "need not be thread-safe"). The step keeps a step's shape: the allocation
  and the load of the last result read, then the free writes, then the message and the link object
  are each written whole (`initGlobal`, as `errnoStore`).
* **`strerror`'s texts** are glibc's on x86-64 Linux, the stated fact of the target
  `strerror-glibc-text`: the message of a number glibc names (`errMsgs`), "Unknown error N" for any
  other `int` (`errText`). C17 makes them locale-specific and leaves them to the implementation,
  and musl's differ ("No error information" for 0 and for an unknown number). `strerror` reads and
  writes no memory of the program, and leaves `errno` as it was (glibc saves and restores it, ledger
  row L07).
* **Not modelled** (a missed UB): an access after the end of the calling thread, after which POSIX
  lets the result be invalid too, since the last result is one per process.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

namespace Libc

/-! ## The link objects -/

/-- The name of `strtok`'s saved pointer, a link object. -/
def strtokName : String := "__llvm2lean.strtok"

/-- **`strtok`'s saved pointer**: a `char *`, null at startup (no saved string). -/
def strtokGlobal : Global :=
  { name := strtokName, ty := .ptr, isConst := false, init := some .null, align := some 8 }

/-- **The C locale's messages of `strerror`**, by error number: glibc's texts on x86-64 Linux, the
numbers its `strerrorname_np` names (glibc 2.39, the run of `strerror` on 0 to 135 recorded in
`Tests/IR/Sem/LibState.lean`; glibc 2.35's probe `p01-libc` agrees on `Success`). -/
def errMsgs : List (Nat × String) :=
  [(0, "Success"), (1, "Operation not permitted"), (2, "No such file or directory"),
   (3, "No such process"), (4, "Interrupted system call"), (5, "Input/output error"),
   (6, "No such device or address"), (7, "Argument list too long"), (8, "Exec format error"),
   (9, "Bad file descriptor"), (10, "No child processes"),
   (11, "Resource temporarily unavailable"), (12, "Cannot allocate memory"),
   (13, "Permission denied"), (14, "Bad address"), (15, "Block device required"),
   (16, "Device or resource busy"), (17, "File exists"), (18, "Invalid cross-device link"),
   (19, "No such device"), (20, "Not a directory"), (21, "Is a directory"),
   (22, "Invalid argument"), (23, "Too many open files in system"), (24, "Too many open files"),
   (25, "Inappropriate ioctl for device"), (26, "Text file busy"), (27, "File too large"),
   (28, "No space left on device"), (29, "Illegal seek"), (30, "Read-only file system"),
   (31, "Too many links"), (32, "Broken pipe"), (33, "Numerical argument out of domain"),
   (34, "Numerical result out of range"), (35, "Resource deadlock avoided"),
   (36, "File name too long"), (37, "No locks available"), (38, "Function not implemented"),
   (39, "Directory not empty"), (40, "Too many levels of symbolic links"),
   (42, "No message of desired type"), (43, "Identifier removed"),
   (44, "Channel number out of range"), (45, "Level 2 not synchronized"), (46, "Level 3 halted"),
   (47, "Level 3 reset"), (48, "Link number out of range"), (49, "Protocol driver not attached"),
   (50, "No CSI structure available"), (51, "Level 2 halted"), (52, "Invalid exchange"),
   (53, "Invalid request descriptor"), (54, "Exchange full"), (55, "No anode"),
   (56, "Invalid request code"), (57, "Invalid slot"), (59, "Bad font file format"),
   (60, "Device not a stream"), (61, "No data available"), (62, "Timer expired"),
   (63, "Out of streams resources"), (64, "Machine is not on the network"),
   (65, "Package not installed"), (66, "Object is remote"), (67, "Link has been severed"),
   (68, "Advertise error"), (69, "Srmount error"), (70, "Communication error on send"),
   (71, "Protocol error"), (72, "Multihop attempted"), (73, "RFS specific error"),
   (74, "Bad message"), (75, "Value too large for defined data type"),
   (76, "Name not unique on network"), (77, "File descriptor in bad state"),
   (78, "Remote address changed"), (79, "Can not access a needed shared library"),
   (80, "Accessing a corrupted shared library"), (81, ".lib section in a.out corrupted"),
   (82, "Attempting to link in too many shared libraries"),
   (83, "Cannot exec a shared library directly"),
   (84, "Invalid or incomplete multibyte or wide character"),
   (85, "Interrupted system call should be restarted"), (86, "Streams pipe error"),
   (87, "Too many users"), (88, "Socket operation on non-socket"),
   (89, "Destination address required"), (90, "Message too long"),
   (91, "Protocol wrong type for socket"), (92, "Protocol not available"),
   (93, "Protocol not supported"), (94, "Socket type not supported"),
   (95, "Operation not supported"), (96, "Protocol family not supported"),
   (97, "Address family not supported by protocol"), (98, "Address already in use"),
   (99, "Cannot assign requested address"), (100, "Network is down"),
   (101, "Network is unreachable"), (102, "Network dropped connection on reset"),
   (103, "Software caused connection abort"), (104, "Connection reset by peer"),
   (105, "No buffer space available"), (106, "Transport endpoint is already connected"),
   (107, "Transport endpoint is not connected"),
   (108, "Cannot send after transport endpoint shutdown"),
   (109, "Too many references: cannot splice"), (110, "Connection timed out"),
   (111, "Connection refused"), (112, "Host is down"), (113, "No route to host"),
   (114, "Operation already in progress"), (115, "Operation now in progress"),
   (116, "Stale file handle"), (117, "Structure needs cleaning"),
   (118, "Not a XENIX named type file"), (119, "No XENIX semaphores available"),
   (120, "Is a named type file"), (121, "Remote I/O error"), (122, "Disk quota exceeded"),
   (123, "No medium found"), (124, "Wrong medium type"), (125, "Operation canceled"),
   (126, "Required key not available"), (127, "Key has expired"), (128, "Key has been revoked"),
   (129, "Key was rejected by service"), (130, "Owner died"), (131, "State not recoverable"),
   (132, "Operation not possible due to RF-kill"), (133, "Memory page has hardware error")]

/-- **The message of the `int` error number whose bits are `k`, and its NUL**: glibc's text of a
number it names (`errMsgs`), else glibc's "Unknown error N", `N` the number in decimal, signed.
Irreducible, so that the proof walks do not compute it. -/
@[irreducible] def errText (k : Nat) : List UInt8 :=
  (match errMsgs.lookup k with
    | some t => t
    | none => s!"Unknown error {(BitVec.ofNat 32 k).toInt}").toUTF8.toList ++ [0]

/-- The name of `strerror`'s last result, a link object. -/
def strerrorName : String := "__llvm2lean.strerror"

/-- **`strerror`'s last result**: a `char *`, null at startup (no call yet). -/
def strerrorGlobal : Global :=
  { name := strerrorName, ty := .ptr, isConst := false, init := some .null, align := some 8 }

/-- The module declares the library-state function `op` at its prototype (`Decl.builtin?`). -/
def declaresLibState (m : Module) (op : LibStateFn) : Bool :=
  m.decls.any (·.builtin? == some (.libState op))

/-- **The library-state objects the start link appends**: `strtok`'s saved pointer when the module
declares `strtok`, `strerror`'s last result when it declares `strerror`. -/
def libStateObjects (m : Module) : List Global :=
  (if declaresLibState m .strtok then [strtokGlobal] else []) ++
    (if declaresLibState m .strerror then [strerrorGlobal] else [])

/-- The global of the link object `name` in `m`, if the start link added it. -/
def linkObj? (m : Module) (name : String) : Option GlobalId :=
  m.globals.findIdx? (·.name == name)

/-- **The pointer a load of `*saveptr` answered**, if it is no poison. -/
def savedPtr? : Val → Option PPtr
  | .ptr .poison => none
  | .ptr p => some p
  | _ => none

/-! ## The search -/

/-- **Where a search finds its token** in the string `bs` for the delimiters `ds`: the token's
first byte and the byte after its last, or `none` when only delimiters remain. -/
def tokSpan (ds bs : List UInt8) : Option (Nat × Nat) :=
  let i := (bs.takeWhile ds.contains).length
  if i = bs.length then none
  else some (i, i + ((bs.drop i).takeWhile (!ds.contains ·)).length)

variable {H : Type} [LHeap H] [Who]

/-- **The string a call of `strtok_r` with a null string starts from**: `*saveptr`, an aligned
pointer load after its access checks (`cArea`), UB when it is poison or null (POSIX: the first
call of a sequence takes a string). -/
def loadSaved (sp : Val) : MG H Val := do
  let (q, ur, pz) ← cArea sp 8 .read
  let v ← LHeap.access ‹Who› (.load {} .ptr (.val q) 8 ur none)
  poisonInits pz
  let some p := savedPtr? v | ub "strtok_r: *saveptr is poison"
  if isNullArg p then
    ub "strtok_r: a null string with a null *saveptr (POSIX: the first call of a sequence takes \
      a string)"
  return .ptr p

/-- **One search of `strtok` or `strtok_r`** (module documentation) from the string at `s` for the
delimiters at `d`, saving where the next search starts in `cell` (`strtok`'s saved pointer, the
library's own state, unchecked) or, without one, through `sp` (`strtok_r`'s `*saveptr`, checked
as an argument write). Both strings read to their NULs, then the `captures` bar on them
(`readStrPair`); then the checks of the writes and `restrict`; then the writes: the NUL that ends
the token, when a delimiter ends it, then the saved pointer. The token, or null. -/
def tokStep (s d : Val) (cell : Option Ptr) (sp : Val) : MG H Val := do
  let (q, bs, ds) ← readStrPair s d
  let qd ← liftExcept (Mem.deref (← d.asPtr) 1 1)
  let (res, next, cut) : Val × Nat × Option Nat := match tokSpan ds bs with
    | none => (.ptr (.val Ptr.null), bs.length, none)
    | some (i, j) =>
      if j = bs.length then (ptrAt q (some i), j, none) else (ptrAt q (some i), j + 1, some j)
  let w ← match cut with
    | some j => do
      let (w, _, _) ← cArea (ptrAt q (some j)) 1 .write
      overlapUB "strtok" w 1 qd (ds.length + 1)
      pure (some w)
    | none => pure none
  let c ← match cell with
    | some c => pure c
    | none => do
      let (c, _, _) ← cArea sp 8 .write
      overlapUB "strtok_r" c 8 q (bs.length + 1)
      overlapUB "strtok_r" c 8 qd (ds.length + 1)
      pure c
  match cell, w with
  | some c, w => do
    if let some w := w then
      LHeap.access ‹Who› (.store {} (.int 8) (.val w) (.int 8 (.val 0)) 1 none)
    -- The saved pointer is a whole link object: a write after the NUL's store (`errnoStore`).
    LHeap.access ‹Who› (.initGlobal c.blk .ptr (ptrAt q (some next)))
  | none, none => LHeap.access ‹Who› (.store {} .ptr (.val c) (ptrAt q (some next)) 8 none)
  | none, some w =>
    -- Two stores: one step of a launch's heap holds at most one access that reads and writes
    -- (`IR/Concurrency/Bind/LogShape.lean`).
    match LHeap.wholeMem H with
    | none =>
      unsupported "strtok_r: a token a delimiter ends, whose NUL and *saveptr are two stores in \
        one step, which a launch's heap does not hold"
    | some _ => do
      LHeap.access ‹Who› (.store {} (.int 8) (.val w) (.int 8 (.val 0)) 1 none)
      LHeap.access ‹Who› (.store {} .ptr (.val c) (ptrAt q (some next)) 8 none)
  return res

/-! ## The functions -/

/-- **Run the library-state function `op`** of the module `m` on the arguments `prelude` checked
(module documentation). No configuration field changes them. -/
def execLibState (_cfg : SemCfg) (m : Module) (op : LibStateFn) (args : List Val) : MG H Res := do
  match op, args with
  | .strtok, [s, d] => do
    let some c := (linkObj? m strtokName).bind ((← getAddrs).globals[·]?)
      | unsupported "strtok: its saved pointer is the start link's, which this module has not \
          been through"
    let st ← if isNullArg (← s.asPtr) then do
        let v ← LHeap.access ‹Who› (.load {} .ptr (.val c) 8 [] none)
        if isNullVal v then
          ub "strtok: a null first argument with no string saved (C17 7.24.5.8p2: the first \
            call of a sequence takes a string)"
        pure v
      else pure s
    return .ret (← tokStep st d (some c) (.ptr (.val Ptr.null)))
  | .strtokR, [s, d, sp] | .strtokRInternal, [s, d, sp] => do
    let st ← if isNullArg (← s.asPtr) then loadSaved sp else pure s
    return .ret (← tokStep st d none sp)
  | .strerror, [n] => do
    let k ← natArg 32 n
    let some c := (linkObj? m strerrorName).bind ((← getAddrs).globals[·]?)
      | unsupported "strerror: its last result is the start link's, which this module has not \
          been through"
    let bs := errText k
    -- The new block, then the last result, read; then its free, the first write; then the
    -- whole-block writes of the message and of the link object (module documentation).
    let p ← LHeap.access ‹Who› (.malloc .libRO bs.length 1 true (← chooseInt))
    let old ← LHeap.access ‹Who› (.load {} .ptr (.val c) 8 [] none)
    if let some q := savedPtr? old then LHeap.access ‹Who› (.free .libRO q)
    LHeap.access ‹Who› (.initGlobal p.blk (.arr bs.length (.int 8)) (bytesVal bs))
    LHeap.access ‹Who› (.initGlobal c.blk .ptr (.ptr (.val p)))
    return .ret (.ptr (.val p))
  | _, _ => throwIllFormed "library call: arguments do not match the prototype"

end Libc

end LLVM2Lean.IR
