import Interp

/-!
# Tests of the OS start of `--os-config` (`Interp.lean`, *The OS start*)

The file's lines over the zero oracle's start, the errors it reports, and the answers it gives,
which draw the configured start (`Sys.startOf_answers`); runs whose raw system calls (the
`syscall` intrinsic of inline assembly) see that start: its process id, its descriptors' modes.
-/

namespace LLVM2Lean.Tests.InterpCli.OsConfig

open LLVM2Lean LLVM2Lean.IR LLVM2Lean.Interp

#guard (parseOsConfig "").toOption == some {}
#guard (parseOsConfig "pid 42\nppid 7 # the parent\n\nstdin read-write\numask 022\n").toOption ==
  some { pid := 42, ppid := 7, modes := (.readWrite, .write, .write), umask := 18 }
#guard (parseOsConfig "pid 0").toOption.isNone
#guard (parseOsConfig "stdout append").toOption.isNone
#guard (parseOsConfig "umask 1000").toOption.isNone
#guard (parseOsConfig "fd3 read").toOption.isNone

-- The answers of a configured start give it back.
#guard ((parseOsConfig "pid 42\nstderr read\nuid 1000").toOption.map fun g =>
    let st := Sys.startOf (g.answers.headD 0) g.answers.tail
    (st.pid, st.descriptors.map (·.2.mode), st.credentials.euid)) ==
  some (42, [.read, .write, .read], 1000)

/-- A module whose `main` makes a raw `getpid` into `%pid` and a raw `write` of `"hi"` on
descriptor 1 into `%w`, then runs `ret`. -/
def rawSrc (ret : String) : String := s!"
target triple = \"x86_64-unknown-linux-gnu\"
@s = private constant [2 x i8] c\"hi\"
define i32 @main() \{
  %pid = call i64 asm sideeffect \"syscall\", \"=\{rax},0,~\{rcx},~\{r11}\"(i64 39)
  %a = ptrtoint ptr @s to i64
  %w = call i64 asm sideeffect \"syscall\", \
    \"=\{rax},0,\{rdi},\{rsi},\{rdx},~\{rcx},~\{r11},~\{memory}\"(i64 1, i64 1, i64 %a, i64 2)
  {ret}
}"

/-- The run of `rawSrc ret` in the default mode, under the start the file `config` gives. -/
def rawRun (ret : String) (config : String) : Record :=
  runFile 1000000 "t.ll" (rawSrc ret).toUTF8 (osStart := (parseOsConfig config).toOption.map
    (·.answers))

-- The raw `getpid` answers the configured process id, the zero oracle's 1 without the file.
#guard let r := rawRun "%r = trunc i64 %pid to i32\n  ret i32 %r" "pid 42"
  r.verdict == "ret" && r.value matches .num 42
#guard let r := rawRun "%r = trunc i64 %pid to i32\n  ret i32 %r" ""
  r.verdict == "ret" && r.value matches .num 1
-- Standard output read-only: the raw `write` fails with `EBADF` (`-9`) and writes nothing.
#guard let r := (rawRun "%e = icmp eq i64 %w, -9\n  %r = zext i1 %e to i32\n  ret i32 %r"
    "stdout read")
  r.verdict == "ret" && r.value matches .num 1 && r.stdout == ""
#guard let r := rawRun "%r = trunc i64 %w to i32\n  ret i32 %r" ""
  r.verdict == "ret" && r.value matches .num 2 && r.stdout == "hi"

end LLVM2Lean.Tests.InterpCli.OsConfig
