import Interp

/-!
# Tests of the POSIX entry (`IR/Sem/Sys/Posix.lean`) on runs

Modules that call the POSIX entries, run by the interpreter's default mode (the zero oracle):
* `write` on descriptor 1 is standard output; on a descriptor not open it fails with `EBADF`,
  which `errno` holds;
* after `close(1)`, `puts` writes nothing, and `write(1, …)` fails;
* `read` of standard input gives no byte at the zero oracle;
* `getpid` gives the start's process id, `lseek` on standard output fails (`ESPIPE`);
* `_exit` ends the run with its status, without the exit handlers (a record reports an exit status
  as `ret` with the status);
* R2: a buffer shorter than the length the call declares is UB, naming R2;
* the declaration kind `system-call` of `--assumptions`;
* `syscall()` (`Sys.execSyscall`): `getpid` by number, a `write` on descriptor 1 from a global's
  address word, an error word as `-1` and `errno`, `exit_group` ending the run without the exit
  handlers, a number outside the table `unsupported`, fewer variable arguments than the number's
  arity UB; the arguments C passes (`Sys.syscallReg`): an `int` descriptor, a pointer to a stack
  buffer, a null path; an `int` for a 64-bit parameter, a pointer for an integer and a `double`
  `unsupported`; the twin `corpus/syscall/sys_libc.ll`, Clang's IR of `sys_libc.c`.
-/

namespace LLVM2Lean.Tests.InterpCli.Posix

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Interp

/-- A module whose `main` runs `body` with the POSIX entries and `puts` declared. -/
def src (body : String) (globals : String := "") : String := s!"
@s = private constant [3 x i8] c\"hi\\00\"
{globals}
declare i64 @write(i32, ptr, i64)
declare i64 @read(i32, ptr, i64)
declare i32 @close(i32)
declare i64 @lseek(i32, i64, i32)
declare i32 @getpid()
declare void @_exit(i32)
declare i32 @puts(ptr)
declare ptr @__errno_location()
define i32 @main() \{
{body}
}"

/-- The run of `body` in the default mode. -/
def run (body : String) (globals : String := "") : Record :=
  runFile 1000000 "t.ll" (src body globals).toUTF8

-- `write(1, "hi", 2)` writes standard output and returns 2.
#guard let r := run "  %n = call i64 @write(i32 1, ptr @s, i64 2)
  %c = trunc i64 %n to i32
  ret i32 %c"
  r.verdict == "ret" && r.stdout == "hi" && r.value matches .num 2

-- `write(5, …)`: no descriptor 5, -1 and `errno` `EBADF` (9).
#guard let r := run "  %n = call i64 @write(i32 5, ptr @s, i64 2)
  %e = call ptr @__errno_location()
  %v = load i32, ptr %e
  %ok = icmp eq i64 %n, -1
  %r = select i1 %ok, i32 %v, i32 100
  ret i32 %r"
  r.verdict == "ret" && r.value matches .num 9 && r.stdout == ""

-- After `close(1)`, `puts` writes nothing and `write(1, …)` fails (`-1`: status 255).
#guard let r := run "  %c = call i32 @close(i32 1)
  %p = call i32 @puts(ptr @s)
  %n = call i64 @write(i32 1, ptr @s, i64 2)
  %t = trunc i64 %n to i32
  ret i32 %t"
  r.verdict == "ret" && r.stdout == "" && r.value matches .num 255

-- `read(0, buf, 3)`: no byte at the zero oracle.
#guard let r := run "  %b = alloca [3 x i8]
  %n = call i64 @read(i32 0, ptr %b, i64 3)
  %t = trunc i64 %n to i32
  ret i32 %t"
  r.verdict == "ret" && r.value matches .num 0

-- `getpid()` and `lseek(1, 0, SEEK_CUR)` on the start's standard output (a stream: `ESPIPE`, 29).
#guard let r := run "  %p = call i32 @getpid()
  %o = call i64 @lseek(i32 1, i64 0, i32 1)
  %e = call ptr @__errno_location()
  %v = load i32, ptr %e
  %ok = icmp eq i64 %o, -1
  %r = select i1 %ok, i32 %v, i32 100
  ret i32 %r"
  r.verdict == "ret" && r.value matches .num 29

-- `_exit(3)` ends the run with status 3; the exit handler registered does not run.
#guard let r := run "  %a = call i32 @__cxa_atexit(ptr @h, ptr null, ptr null)
  call void @_exit(i32 3)
  unreachable" "declare i32 @__cxa_atexit(ptr, ptr, ptr)
define void @h(ptr %x) {
  %p = call i32 @puts(ptr @s)
  ret void
}"
  r.verdict == "ret" && r.value matches .num 3 && r.stdout == ""

-- R2: `read(0, buf, 4)` into a 3-byte buffer is UB, naming R2.
#guard let r := run "  %b = alloca [3 x i8]
  %n = call i64 @read(i32 0, ptr %b, i64 4)
  ret i32 0"
  r.verdict == "ub" && (r.ubMessage.getD "").contains "R2"

-- R2: `write(1, buf, 2)` from a freed buffer is UB.
#guard let r := run "  %b = call ptr @malloc(i64 2)
  call void @free(ptr %b)
  %n = call i64 @write(i32 1, ptr %b, i64 2)
  ret i32 0" "declare ptr @malloc(i64)
declare void @free(ptr)"
  r.verdict == "ub" && r.stdout == ""


/-! ## `syscall()` -/

/-- A module whose `main` runs `body` with `syscall()` declared. -/
def srcSys (body : String) (globals : String := "") : String := s!"
@s = private constant [3 x i8] c\"hi\\00\"
{globals}
declare i64 @syscall(i64, ...)
declare ptr @__errno_location()
define i32 @main() \{
{body}
}"

/-- The run of `body` with `syscall()` in the default mode. -/
def runSys (body : String) (globals : String := "") : Record :=
  runFile 1000000 "t.ll" (srcSys body globals).toUTF8

-- `syscall(SYS_getpid)`: the start's process id, 1 at the zero oracle.
#guard let r := runSys "  %p = call i64 (i64, ...) @syscall(i64 39)
  %t = trunc i64 %p to i32
  ret i32 %t"
  r.verdict == "ret" && r.value matches .num 1

-- `syscall(SYS_write, 1, "hi", 2)`, the buffer a global's address word: standard output, 2.
#guard let r := runSys "  %a = ptrtoint ptr @s to i64
  %n = call i64 (i64, ...) @syscall(i64 1, i64 1, i64 %a, i64 2)
  %t = trunc i64 %n to i32
  ret i32 %t"
  r.verdict == "ret" && r.stdout == "hi" && r.value matches .num 2

-- `syscall(SYS_close, 5)`: no descriptor 5, -1 and `errno` `EBADF` (9).
#guard let r := runSys "  %n = call i64 (i64, ...) @syscall(i64 3, i64 5)
  %e = call ptr @__errno_location()
  %v = load i32, ptr %e
  %ok = icmp eq i64 %n, -1
  %r = select i1 %ok, i32 %v, i32 100
  ret i32 %r"
  r.verdict == "ret" && r.value matches .num 9

-- `syscall(SYS_exit_group, 3)` ends the run with status 3; the exit handler does not run.
#guard let r := runSys "  %a = call i32 @__cxa_atexit(ptr @h, ptr null, ptr null)
  %n = call i64 (i64, ...) @syscall(i64 231, i64 3)
  unreachable" "declare i32 @__cxa_atexit(ptr, ptr, ptr)
declare i32 @puts(ptr)
define void @h(ptr %x) {
  %p = call i32 @puts(ptr @s)
  ret void
}"
  r.verdict == "ret" && r.value matches .num 3 && r.stdout == ""

-- A number outside the kernel's table: `unsupported`.
#guard (runSys "  %n = call i64 (i64, ...) @syscall(i64 9999)
  ret i32 0").verdict == "unsupported"

/-! ### The arguments C passes -/

-- `syscall(SYS_write, 1, buf, n)` as Clang writes it: an `int` descriptor, a pointer to a stack
-- buffer with its provenance, a `size_t` length; standard output, 2.
#guard let r := runSys "  %b = alloca [2 x i8]
  store i8 104, ptr %b
  %b1 = getelementptr i8, ptr %b, i64 1
  store i8 105, ptr %b1
  %n = call i64 (i64, ...) @syscall(i64 noundef 1, i32 noundef 1, ptr noundef %b, i64 noundef 2)
  %t = trunc i64 %n to i32
  ret i32 %t"
  r.verdict == "ret" && r.stdout == "hi" && r.value matches .num 2

-- `syscall(SYS_close, 5)` and `syscall(SYS_close, -1)` with an `int` descriptor: none open, -1 and
-- `errno` `EBADF` (9); the kernel reads the descriptor's 32 bits.
#guard let r := runSys "  %n = call i64 (i64, ...) @syscall(i64 3, i32 5)
  %e = call ptr @__errno_location()
  %v = load i32, ptr %e
  %ok = icmp eq i64 %n, -1
  %r = select i1 %ok, i32 %v, i32 100
  ret i32 %r"
  r.verdict == "ret" && r.value matches .num 9
#guard let r := runSys "  %n = call i64 (i64, ...) @syscall(i64 3, i32 -1)
  %e = call ptr @__errno_location()
  %v = load i32, ptr %e
  %ok = icmp eq i64 %n, -1
  %r = select i1 %ok, i32 %v, i32 100
  ret i32 %r"
  r.verdict == "ret" && r.value matches .num 9

-- `syscall(SYS_newfstatat, 1, NULL, &st, AT_EMPTY_PATH)`: a null path is `fstat` at once, 0.
#guard let r := runSys "  %st = alloca [144 x i8]
  %n = call i64 (i64, ...) @syscall(i64 262, i32 1, ptr null, ptr %st, i32 4096)
  %t = trunc i64 %n to i32
  ret i32 %t"
  r.verdict == "ret" && r.value matches .num 0

-- Refused: an `int` length (a 64-bit parameter), a pointer descriptor, a `double` descriptor.
#guard (runSys "  %n = call i64 (i64, ...) @syscall(i64 1, i32 1, ptr @s, i32 2)
  ret i32 0").verdict == "unsupported"
#guard (runSys "  %n = call i64 (i64, ...) @syscall(i64 3, ptr @s)
  ret i32 0").verdict == "unsupported"
#guard (runSys "  %n = call i64 (i64, ...) @syscall(i64 3, double 1.0)
  ret i32 0").verdict == "unsupported"
#guard Sys.syscallKindMsg 1 2 (.int 64) (.int 32) |>.startsWith
  "syscall(1): variable argument 3 is i32 where the kernel reads a 64-bit integer"

-- The twin: Clang 23.1.6's IR of `corpus/syscall/sys_libc.c`, which Linux runs with status 0 and
-- the output `hello\n` (`corpus/syscall/manifest.tsv`).
/-- `corpus/syscall/sys_libc.ll`. -/
def libcLL : String := include_str "../../../corpus/syscall/sys_libc.ll"
#guard let r := runFile 1000000 "sys_libc.ll" libcLL.toUTF8
  r.verdict == "ret" && r.value matches .num 0 && r.stdout == "hello\n"

-- `syscall(SYS_write, 1)`: three variable arguments read, one passed (C17 7.16.1.1p2).
#guard let r := runSys "  %n = call i64 (i64, ...) @syscall(i64 1, i64 1)
  ret i32 0"
  r.verdict == "ub" && (r.ubMessage.getD "").contains "7.16.1.1p2"

-- The declaration kind.
#guard declKind { name := "syscall", ty := ⟨[.int 64], .int 64, true⟩ } == "system-call"

end LLVM2Lean.Tests.InterpCli.Posix
