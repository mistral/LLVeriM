import LLVM2Lean.IR.Sem.Sys.Base

/-!
# A recorded run's system calls, and the numbers that draw an answer

A native run's system calls, recorded one per line (`Sys.Replay.Record`), answer the questions the
OS entries ask (`--os-replay`), and a file's bytes answer standard input (`--stdin`). An answer
taken from a file is drawn as the reference draw draws it (`Sys.draw`): from the numbers
`Sys.encode` gives, which the draw decodes to that answer (`Sys.answerOf_encode`). So a run that
takes its answers from a file is the reference run at an oracle that holds those numbers at the
positions the draws read.

**The hook** (`Sys.src`): under a source other than the oracle (`SemCfg.osSource`), the OS
entries consult it at four points of a call (`Sys.Point`): its start (`Sys.exec`, `Sys.raw`,
`Sys.syscallStart`), each question (`Sys.answer`, the instances' `ask`), each output (the instances'
`emit`) and its result. `--stdin` answers standard input's reads, `min(n, rest)` bytes each, and
leaves every other question to the oracle. `--os-replay` takes the main thread's recorded calls in
order: a call's number and integer arguments must be the record's, its answers are the record's,
the bytes it writes and its result too; a mismatch is `unsupported`, its message naming the
record's line (`Sys.Replay.step`). Under the oracle the hook does nothing (`Sys.src_oracle`,
`Sys.answer_oracle`).

**The record**, one text file; `#` starts a comment to the end of its line, and blank lines are
ignored:

    llvm2lean-os-replay 1
    start stdin read stdout write pid 4242 ppid 4200
    call t0 read 0 * 4096 = 6 out 68656c6c6f0a
    call t0 clock_gettime 1 * = 0 time 81234 567000000
    call t0 write 1 * 6 = 6 in 68656c6c6f0a
    exit 0

* The first line names the format and its version.
* `start` gives the keys and values of the interpreter's `--os-config`, in pairs.
* `call` gives one system call: its thread (`t0` the main thread, `t0.2` the second thread the
  main thread created), the row of the kernel's table, its arguments (an integer, or `*` for a
  pointer, which is never compared), `=`, the kernel's result (`-4095` to `-1` is minus an error
  number) and what the call moved: `in` the bytes a write took, `out` the bytes a read or
  `getrandom` stored, as two hexadecimal digits a byte or `-` for none; `time` a clock's reading in
  seconds and nanoseconds; `stat` the 13 numbers of `FVM.OS.Stat` in its order, its times in
  nanoseconds.
* The last line is how the process ended: `exit` and its status, or `signal` and its number.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

namespace Sys

/-! ## The numbers that draw an answer -/

/-- **The number that names target `t`**, which `targetOf` decodes to `t`. -/
def targetCode : OS.Target → Nat
  | .stream i => 5 * i
  | .file i => 5 * i + 1
  | .directory i => 5 * i + 2
  | .pipeRead i => 5 * i + 3
  | .pipeWrite i => 5 * i + 4

/-- **A file's metadata as 13 numbers**, field by field in `FVM.OS.Stat`'s order (`statOf`). -/
def statNums (st : OS.Stat) : List Nat :=
  [st.dev, st.ino, st.mode, st.nlink, st.uid, st.gid, st.rdev, st.size, st.blksize, st.blocks,
    st.atime, st.mtime, st.ctime]

/-- **The environment's numbers that draw answer `a` to question `q`** (`draw`): the first and
those after it, or `none` when the reference draw never gives `a` to `q`: an answer that does not
fit (`FVM.OS.Answer.fits`), the start (drawn by `ensureStarted`, not asked), and an error number
outside `1` to `MAX_ERRNO`. A failure is `2 (e - 1) + 1`; `k` bytes of input are `2 k` and the
bytes; `k` bytes taken of `n` are `2 (n - k)`; a clock's reading `t'` after `t` is `t' - t`. -/
def encode (q : OS.Ask) (a : OS.Answer) : Option (List Nat) :=
  match q, a with
  | .none, .none => some []
  | q, .fail e =>
    if q.mayFail && 0 < e.code && e.code ≤ OS.Linux.X86_64.ErrorNumber.MAX_ERRNO then
      some [2 * (e.code - 1) + 1]
    else none
  | .input _ n, .bytes b | .fileRead _ _ n, .bytes b =>
    if b.length ≤ n then some (2 * b.length :: b.map (·.toNat)) else none
  | .output _ n, .number k | .fileWrite _ _ n, .number k =>
    if k ≤ n then some [2 * (n - k)] else none
  | .close _, .none => some [0]
  | .clock _ t, .time t' => if t ≤ t' then some [t' - t] else none
  | .random n, .bytes b =>
    if b.length ≤ n then some (2 * (n - b.length) :: b.map (·.toNat)) else none
  | .ppid, .number k => some [k]
  | .stat _, .stat st => some (0 :: statNums st)
  | .resolve .., .node t => some [0, targetCode t]
  | _, _ => none

/-- `targetOf` decodes `targetCode`. -/
theorem targetOf_targetCode (t : OS.Target) : targetOf (targetCode t) = t := by
  cases t with
  | stream i =>
    have h₁ : 5 * i % 5 = 0 := by omega
    have h₂ : 5 * i / 5 = i := by omega
    simp only [targetOf, targetCode, h₁, h₂]
  | file i =>
    have h₁ : (5 * i + 1) % 5 = 1 := by omega
    have h₂ : (5 * i + 1) / 5 = i := by omega
    simp only [targetOf, targetCode, h₁, h₂]
  | directory i =>
    have h₁ : (5 * i + 2) % 5 = 2 := by omega
    have h₂ : (5 * i + 2) / 5 = i := by omega
    simp only [targetOf, targetCode, h₁, h₂]
  | pipeRead i =>
    have h₁ : (5 * i + 3) % 5 = 3 := by omega
    have h₂ : (5 * i + 3) / 5 = i := by omega
    simp only [targetOf, targetCode, h₁, h₂]
  | pipeWrite i =>
    have h₁ : (5 * i + 4) % 5 = 4 := by omega
    have h₂ : (5 * i + 4) / 5 = i := by omega
    simp only [targetOf, targetCode, h₁, h₂]

/-- `statOf` decodes `statNums`. -/
theorem statOf_statNums (st : OS.Stat) : statOf (statNums st) = st := by
  cases st; rfl

/-- A file's metadata is 13 numbers. -/
theorem statNums_length (st : OS.Stat) : (statNums st).length = 13 := rfl

/-- `bytesOf` gives back the bytes it reads as numbers. -/
theorem bytesOf_map (b : List UInt8) : bytesOf b.length (b.map (·.toNat)) = b := by
  apply List.ext_getElem
  · simp [bytesOf]
  · intro i h₁ h₂
    simp [bytesOf, List.getElem?_eq_getElem h₂]

/-- An input answer `2 k` gives `k` bytes, for `k` at most the count asked. -/
theorem given_two {n k : Nat} (h : k ≤ n) : given n (2 * k) = k := by
  simp only [given]
  rw [Nat.mul_div_cancel_left _ (by omega), Nat.mod_eq_of_lt (by omega)]

/-- An output answer `2 (n - k)` takes `k` of `n` bytes. -/
theorem taken_two {n k : Nat} (h : k ≤ n) : taken n (2 * (n - k)) = k := by
  simp only [taken]
  rw [Nat.mul_div_cancel_left _ (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- A failure `2 (e - 1) + 1` has error `e`, for `e` from 1 to `MAX_ERRNO`. -/
theorem errnoOf_two {e : OS.Errno} (h₁ : 0 < e.code)
    (h₂ : e.code ≤ OS.Linux.X86_64.ErrorNumber.MAX_ERRNO) :
    errnoOf ((2 * (e.code - 1) + 1) / 2) = e := by
  obtain ⟨k⟩ := e
  simp only [OS.Linux.X86_64.ErrorNumber.MAX_ERRNO] at h₁ h₂
  simp only [errnoOf, OS.Linux.X86_64.ErrorNumber.MAX_ERRNO, OS.Errno.mk.injEq]
  omega

/-- **The numbers `encode` gives draw the answer** (`draw`): the first `c`, then `need q c` more,
which `answerOf` decodes to `a`. With `answerOf_fits`, an answer has numbers exactly when the
reference draw can give it, the start aside. -/
theorem answerOf_encode {q : OS.Ask} {a : OS.Answer} {c : Nat} {ns : List Nat}
    (h : encode q a = some (c :: ns)) : need q c = ns.length ∧ answerOf q c ns = a := by
  have odd (k : Nat) : (2 * k + 1) % 2 = 1 := by omega
  have even (k : Nat) : 2 * k % 2 = 0 := by omega
  cases q <;> cases a <;> simp [encode, OS.Ask.mayFail] at h
  all_goals first
    | obtain ⟨hc, rfl, rfl⟩ := h
    | obtain ⟨rfl, rfl⟩ := h
  all_goals try subst hc
  all_goals simp [need, answerOf, given_two, taken_two, bytesOf_map, errnoOf_two, statNums_length,
    statOf_statNums, targetOf_targetCode, *]

/-- **No numbers for a question other than `Ask.none`**: `encode` reads at least the first. -/
theorem encode_nil {q : OS.Ask} {a : OS.Answer} (h : encode q a = some []) :
    q = .none ∧ a = .none := by
  cases q <;> cases a <;> simp [encode, OS.Ask.mayFail] at h ⊢

/-! ## The kernel's parameters -/

/-- **A parameter of a system call**, as the kernel declares it (`SYSCALL_DEFINE`): a pointer, or
an integer the kernel reads at `w` bits, 32 for `int` and `unsigned int`, 64 for `size_t` and
`off_t`. -/
inductive SysParam where
  /-- a pointer, which the row turns into the instance's pointer -/
  | ptr
  /-- an integer the kernel reads at `w` bits -/
  | int (w : Nat)
  deriving DecidableEq, Repr

/-- **The parameters of each row of the kernel's table** (`FVM.OS.Linux.Table.rows`), in its order:
a 32-bit one is what the row reads with `unsigned32` or `signed32`, or a status it reads at its low
byte; a pointer one is what the row turns into a pointer. -/
def syscallRows : List (Nat × List SysParam) :=
  open OS.Linux.X86_64.SystemCall in
  [(read, [.int 32, .ptr, .int 64]), (write, [.int 32, .ptr, .int 64]), (close, [.int 32]),
    (fstat, [.int 32, .ptr]), (lseek, [.int 32, .int 64, .int 32]), (getpid, []),
    (exit, [.int 32]), (getppid, []), (gettid, []), (clock_gettime, [.int 32, .ptr]),
    (exit_group, [.int 32]), (newfstatat, [.int 32, .ptr, .ptr, .int 32]),
    (getrandom, [.ptr, .int 64, .int 32])]

/-- **The parameters' rows are the table's numbers**, in the order of `SystemCall.all`. -/
theorem syscallRows_numbers :
    syscallRows.map (·.1) = OS.Linux.X86_64.SystemCall.all.map (·.2) := rfl

/-! ## The record -/

namespace Replay

/-- **How the recorded process ended.** -/
inductive Stop where
  /-- it exited with a status -/
  | exit (status : Nat)
  /-- a signal ended it -/
  | signal (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- **A recorded run**: the start's keys and values (those of `--os-config`), the calls in
order, and how the process ended. -/
structure Record where
  /-- the start line's pairs -/
  start : List (String × String) := []
  /-- the calls, in order -/
  entries : List Entry := []
  /-- how the process ended -/
  stop : Stop
  deriving DecidableEq, Repr, Inhabited

/-- The first line of every record: the format and its version. -/
def magic : String := "llvm2lean-os-replay 1"

/-! ### The answers a call gives -/

/-- **The answer recorded call `e` gives to question `q`**, or `none` when it gives none: a read
answers input with the bytes it stored, a write answers output with the count it took, a close,
a clock's reading, `getrandom`'s bytes, the parent's id and a file's metadata likewise; a negative
result is the failure with its error number. The answer may still not fit the question (`encode`
then gives no numbers). -/
def Entry.answer (e : Entry) (q : OS.Ask) : Option OS.Answer :=
  let r := e.result
  let failed : Option OS.Answer := if r < 0 then some (.fail ⟨r.natAbs⟩) else none
  let gave (b : List UInt8) : Option OS.Answer :=
    if r < 0 then failed else if b.length = r.toNat then some (.bytes b) else none
  match q, e.name, e.data with
  | .input .., "read", .gave b | .random _, "getrandom", .gave b => gave b
  | .input .., "read", .none | .random _, "getrandom", .none => failed
  | .output .., "write", _ => if r < 0 then failed else some (.number r.toNat)
  | .close _, "close", _ => if r < 0 then failed else if r = 0 then some .none else none
  | .clock .., "clock_gettime", .time sec ns =>
    if r = 0 then some (.time (sec * 1000000000 + ns)) else none
  | .ppid, "getppid", _ => if r < 0 then none else some (.number r.toNat)
  | .stat _, "fstat", .stat ns | .stat _, "newfstatat", .stat ns =>
    if r = 0 then some (.stat (statOf ns)) else none
  | .stat _, "fstat", .none | .stat _, "newfstatat", .none => failed
  | _, _, _ => none

/-- A question in words, for the messages. -/
def askText : OS.Ask → String
  | .none => "nothing"
  | .start => "the start"
  | .input e n => s!"at most {n} bytes of input on stream {e}"
  | .output e n => s!"how many of {n} bytes stream {e} takes"
  | .close e => s!"whether closing stream {e} fails"
  | .clock c t => s!"a reading of clock {c} no earlier than {t} ns"
  | .random n => s!"at most {n} random bytes"
  | .ppid => "the parent's process id"
  | .stat _ => "a file's metadata"
  | .fileRead i _ n => s!"at most {n} bytes of file {i}"
  | .fileWrite i _ n => s!"how many of {n} bytes file {i} takes"
  | .resolve .. => "what a path names"

/-- **The numbers that draw call `e`'s answer to question `q`** (`encode`), or the message of the
mismatch, which names the call's line. -/
def Entry.numbers (e : Entry) (q : OS.Ask) : Except String (List Nat) :=
  match e.answer q with
  | none =>
    .error s!"os-replay: line {e.line}: the semantics asks for {askText q}; the record's call \
      ({e.name}) answers none"
  | some a =>
    match encode q a with
    | some ns => .ok ns
    | none =>
      .error s!"os-replay: line {e.line}: the record's answer ({e.name} = {e.result}) does not \
        fit the question ({askText q})"

/-! ### Printing -/

/-- A byte as two lower-case hexadecimal digits. -/
def hexByte (b : UInt8) : String :=
  let d (k : Nat) : Char := if k < 10 then Char.ofNat (48 + k) else Char.ofNat (87 + k)
  String.ofList [d (b.toNat / 16), d (b.toNat % 16)]

/-- Bytes as hexadecimal digits, `-` for none. -/
def hexOf (bs : List UInt8) : String :=
  if bs.isEmpty then "-" else String.join (bs.map hexByte)

/-- A thread's creation path: `t0`, `t0.2`. -/
def threadText (t : List Nat) : String := "t" ++ ".".intercalate (t.map toString)

/-- An argument as the record writes it. -/
def Arg.text : Arg → String
  | .int v => toString v
  | .ptr => "*"

/-- What a call moved, as the record writes it after the result: empty for nothing. -/
def Data.text : Data → String
  | .none => ""
  | .took b => " in " ++ hexOf b
  | .gave b => " out " ++ hexOf b
  | .time s ns => s!" time {s} {ns}"
  | .stat ns => " stat" ++ String.join (ns.map fun k => s!" {k}")

/-- **A call's line.** -/
def Entry.text (e : Entry) : String :=
  let args := String.join (e.args.map fun a => " " ++ a.text)
  s!"call {threadText e.thread} {e.name}{args} = {e.result}{e.data.text}"

/-- **How the process ended, as the last line.** -/
def Stop.text : Stop → String
  | .exit k => s!"exit {k}"
  | .signal k => s!"signal {k}"

/-- **A record as its file's text**, one line each, which `parse` reads back. -/
def Record.text (r : Record) : String :=
  let start := String.join (r.start.map fun (k, v) => s!" {k} {v}")
  "\n".intercalate ([magic, "start" ++ start] ++ r.entries.map Entry.text ++ [r.stop.text]) ++
    "\n"

/-! ### Parsing -/

/-- A hexadecimal digit's value. -/
def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

/-- Bytes from two hexadecimal digits each. -/
def bytesOfHex : List Char → Option (List UInt8)
  | [] => some []
  | a :: b :: rest => do
    let hi ← hexDigit? a
    let lo ← hexDigit? b
    return (16 * hi + lo).toUInt8 :: (← bytesOfHex rest)
  | [_] => none

/-- **Bytes from the record's text**: `-` for none, else two hexadecimal digits a byte. -/
def hex? (s : String) : Option (List UInt8) :=
  if s == "-" then some [] else bytesOfHex s.toList

/-- A thread's creation path from `t0`, `t0.2`. -/
def thread? (s : String) : Option (List Nat) :=
  match s.toList with
  | 't' :: rest => ((String.ofList rest).splitOn ".").mapM String.toNat?
  | _ => none

/-- An argument from its text. -/
def arg? (s : String) : Option Arg :=
  if s == "*" then some .ptr else (String.toInt? s).map .int

/-- What a call moved, from the words after its result. -/
def data? : List String → Option Data
  | [] => some .none
  | ["in", h] => (hex? h).map .took
  | ["out", h] => (hex? h).map .gave
  | ["time", s, ns] => do return .time (← s.toNat?) (← ns.toNat?)
  | "stat" :: ns => do
    let ks ← ns.mapM String.toNat?
    if ks.length = 13 then return .stat ks else none
  | _ => none

/-- The words of a line, its comment dropped. -/
def words (l : String) : List String :=
  (((l.splitOn "#").headD "").split Char.isWhitespace).toList.map (·.toString)
    |>.filter (· ≠ "")

/-- **A call from its line's words** after `call`, at line `n`. -/
def entry? (n : Nat) : List String → Except String Entry
  | t :: name :: rest => do
    let some thread := thread? t | throw s!"line {n}: bad thread `{t}`"
    let (as, after) := rest.span (· ≠ "=")
    let some args := as.mapM arg? | throw s!"line {n}: bad argument"
    match after with
    | "=" :: r :: more =>
      let some result := String.toInt? r | throw s!"line {n}: bad result `{r}`"
      let some data := data? more | throw s!"line {n}: bad data"
      return { line := n, thread, name, args, result, data }
    | _ => throw s!"line {n}: no `= RESULT`"
  | _ => throw s!"line {n}: a call needs a thread and a name"

/-- The start line's pairs, from its words after `start`. -/
def pairs? : List String → Option (List (String × String))
  | [] => some []
  | k :: v :: rest => (pairs? rest).map ((k, v) :: ·)
  | [_] => none

/-- **A record from its file's text**, or the first error with its line. -/
def parse (src : String) : Except String Record := do
  let ls := (src.splitOn "\n").zipIdx 1 |>.map (fun (l, n) => (n, words l))
    |>.filter (!·.2.isEmpty)
  match ls with
  | (n₀, ws₀) :: (n₁, ws₁) :: rest =>
    unless " ".intercalate ws₀ == magic do throw s!"line {n₀}: expected `{magic}`"
    let start ← match ws₁ with
      | "start" :: ps => match pairs? ps with
        | some p => pure p
        | none => throw s!"line {n₁}: the start's keys and values come in pairs"
      | _ => throw s!"line {n₁}: expected the `start` line"
    let some (nL, wsL) := rest.getLast? | throw "the record has no end line (`exit` or `signal`)"
    let stop ← match wsL with
      | ["exit", k] => match k.toNat? with
        | some k => pure (Stop.exit k)
        | none => throw s!"line {nL}: bad status"
      | ["signal", k] => match k.toNat? with
        | some k => pure (Stop.signal k)
        | none => throw s!"line {nL}: bad signal"
      | _ => throw s!"line {nL}: expected the end line (`exit` or `signal`)"
    let entries ← rest.dropLast.mapM fun (n, ws) => match ws with
      | "call" :: r => entry? n r
      | _ => throw s!"line {n}: expected a `call` line"
    return { start, entries, stop }
  | _ => throw "a record needs its first line, its `start` line and its end line"

/-! ### The record's word at each point of a call -/

/-- The name of system call `n`, as the kernel's table names its row. -/
def nameOf (n : Nat) : String :=
  match OS.Linux.X86_64.SystemCall.all.find? (·.2 == n) with
  | some (s, _) => s
  | none => s!"syscall {n}"

/-- **System call `n` on argument words `ws`, as the messages write it**: its name, then each
parameter's word, `*` for a pointer. -/
def callText (n : Nat) (ws : List Nat) : String :=
  let as := (((syscallRows.lookup n).getD []).zip ws).map fun
    | (.ptr, _) => "*"
    | (.int _, w) => toString w
  s!"{nameOf n}({", ".intercalate as})"

/-- A recorded call, as the messages write it. -/
def Entry.callText (e : Entry) : String :=
  s!"{e.name}({", ".intercalate (e.args.map Arg.text)})"

/-- **A recorded call's arguments match the words** of a call with parameters `ps`: as many, and
each integer equal to its word at the parameter's width; pointers are not compared. -/
def argsMatch (ps : List SysParam) (ws : List Nat) (as : List Arg) : Bool :=
  as.length == ps.length && (as.zip (ps.zip ws)).all fun
    | (.int v, .int k, w) => (v - w) % 2 ^ k == 0
    | _ => true

/-- **The call that runs now**: the last one started (`PosixExt.replayNext`). -/
def current (cs : List Entry) (x : PosixExt) : Option Entry :=
  match x.replayNext with
  | 0 => none
  | k + 1 => cs[k]?

/-- The record's last call's line, for the message of a call past it. -/
def lastText (cs : List Entry) : String :=
  match cs.getLast? with
  | some e => s!" (line {e.line})"
  | none => " (the record has none)"

/-- Why a question or a result comes before the record's first call. -/
def outsideMsg : String := "os-replay: a question or a result before the record's first call"

end Replay

/-- **A point of a call at which a source answers or checks** (`src`). -/
inductive Point where
  /-- the call of number `n` on argument words `words` starts -/
  | start (n : Nat) (words : List Nat)
  /-- the call asks question `q` -/
  | ask (q : OS.Ask)
  /-- the call moves bytes to or from an outside stream -/
  | out (e : OS.StreamEvent)
  /-- a section of the call gives `r` -/
  | ret (r : Ret)

namespace Replay

/-- **What the record's calls `cs` say at point `p`**, the main thread having started
`x.replayNext` of them: the numbers that draw a question's answer (`Entry.numbers`), and the
cursor, moved past a call that starts; or the message of a mismatch, which names the line. A call
starts with the next record, of the same name and integer arguments (`argsMatch`); `exit` and
`exit_group` have none, the record's end line being the process's end. The bytes a call writes
are the record's `in` bytes, and the result of its last section is the record's result. -/
def step (cs : List Entry) (x : PosixExt) : Point → Except String (Option (List Nat) × PosixExt)
  | .start n ws =>
    if n = OS.Linux.X86_64.SystemCall.exit ∨ n = OS.Linux.X86_64.SystemCall.exit_group then
      .ok (none, x)
    else
      match cs[x.replayNext]? with
      | none =>
        .error s!"os-replay: the semantics calls {callText n ws} after the record's last \
          call{lastText cs}"
      | some e =>
        if e.name == nameOf n && argsMatch ((syscallRows.lookup n).getD []) ws e.args then
          .ok (none, { x with replayNext := x.replayNext + 1 })
        else
          .error s!"os-replay: line {e.line}: the semantics calls {callText n ws}; the record \
            has {e.callText}"
  | .ask q =>
    match current cs x with
    | none => .error outsideMsg
    | some e => (e.numbers q).map fun ns => (some ns, x)
  | .out (.output _ b) =>
    match current cs x with
    | none => .error outsideMsg
    | some e =>
      match e.data with
      | .took b' =>
        if b' == b then .ok (none, x)
        else
          .error s!"os-replay: line {e.line}: the semantics writes {hexOf b}; the native call \
            wrote {hexOf b'}"
      | _ =>
        .error s!"os-replay: line {e.line}: the semantics writes {hexOf b}; the record's call \
          ({e.name}) wrote nothing"
  | .out (.input ..) => .ok (none, x)
  | .ret (.done r) =>
    match current cs x with
    | none => .error outsideMsg
    | some e =>
      if r.raw == e.result then .ok (none, x)
      else
        .error s!"os-replay: line {e.line}: the semantics returns {r.raw}; the native call \
          returned {e.result}"
  | .ret _ => .ok (none, x)

end Replay

/-! ## The hook -/

/-- **What source `s` says at point `p`**, with the cursors `x` (`Replay.step` for a record):
nothing under the oracle; under `--stdin`, a read of standard input (stream 0) takes the next
`min(n, rest)` bytes of the file, as the numbers that draw them (`encode`), and every other point
is the oracle's. -/
def sourceStep : OsSource → PosixExt → Point → Except String (Option (List Nat) × PosixExt)
  | .oracle, x, _ => .ok (none, x)
  | .stdin bs, x, .ask (.input 0 n) =>
    let b := (bs.drop x.stdinTaken).take n
    .ok (some (2 * b.length :: b.map (·.toNat)), { x with stdinTaken := x.stdinTaken + b.length })
  | .stdin _, x, _ => .ok (none, x)
  | .replay cs, x, p => Replay.step cs x p

/-- **A register's word**, for the raw entry's start (`Point.start`): an integer's bits; `0` for
any other value, which the raw entry's decoding has already refused. -/
def valWord : Val → Nat
  | .int _ (.val x) => x.toNat
  | _ => 0

variable {H : Type} [LHeap H] [Who]

/-- **The source's word at point `p` of a call** (`SemCfg.osSource`): nothing under the oracle;
otherwise what the file says (`sourceStep`) at the OS state's cursors, which it moves: the numbers
that draw a question's answer, read from the environment oracle in place of the reference draw's
(`chooseEnvs`), so that the oracle's counters move as in the reference run; or `unsupported` with
the message of a mismatch. -/
def src (cfg : SemCfg) (p : Point) : MG H (Option (List Nat)) :=
  match cfg.osSource with
  | .oracle => pure none
  | s => do
    let o ← LHeap.osReq ‹Who› .get
    match sourceStep s o.extension p with
    | .error m => unsupported m
    | .ok (ns, x) => do
      let _ ← chooseEnvs (ns.getD []).length
      LHeap.osReq ‹Who› (.set { o with extension := x })
      return ns

/-- **The answer to question `q`** (`OSOps.ask` of the instances): none for `Ask.none`; otherwise
the answer that the source's numbers draw (`src`, `answerOf`), which fits the question
(`answerOf_fits`), or the reference draw (`draw`) when the source gives none. -/
def answer (cfg : SemCfg) (q : OS.Ask) : MG H OS.Answer :=
  match q with
  | .none => return .none
  | _ => do
    match ← src cfg (.ask q) with
    | some ns => return answerOf q (ns.headD 0) ns.tail
    | none => draw q

/-- **Under the oracle the hook does nothing.** -/
theorem src_oracle {cfg : SemCfg} (h : cfg.osSource = .oracle) (p : Point) :
    (src cfg p : MG H (Option (List Nat))) = pure none := by
  unfold src; rw [h]

/-- `Ask.none` asks nothing, whatever the source. -/
theorem answer_none (cfg : SemCfg) : (answer cfg .none : MG H OS.Answer) = pure .none := rfl

/-- **Under the oracle the answer is the reference draw.** -/
theorem answer_oracle {cfg : SemCfg} (h : cfg.osSource = .oracle) (q : OS.Ask) :
    (answer cfg q : MG H OS.Answer) = draw q := by
  unfold answer; split
  · rfl
  · rw [src_oracle h, pure_bind]

end Sys

end LLVM2Lean.IR
