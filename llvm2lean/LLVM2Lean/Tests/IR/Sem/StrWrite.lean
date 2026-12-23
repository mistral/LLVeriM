import LLVM2Lean.Tests.IR.Sem.StrRead
import LLVM2Lean.Tests.IR.Sem.Errno

/-!
# Tests of the string writers (`LLVM2Lean/IR/Sem/Libc/StrWrite.lean`)

Whole programs run through the fuelled driver at the zero oracle (`Tests.IR.Sem.Libc.run`), and
through the start link for `errno` (`Tests.IR.Sem.Errno.runProg`). The guards pin what each writer
writes and returns, the reads the C library's readings fix (a string terminated within its object,
L04; the stops of the bounded reads, L03), overlap UB, `strcat`'s destination holding the whole
result, `strxfrm`'s array with a small `n` (L20), `strdup`'s allocation and its failure setting
`errno`, the `captures` bar on the NUL scans and none on the copies, and the attribute rows
(`Fn.argEffect`).
-/

namespace LLVM2Lean.Tests.IR.Sem.StrWrite

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend LLVM2Lean.Tests.IR.Sem.Libc
open LLVM2Lean.Tests.IR.Sem.StrRead (leakVia)

/-- `main` with `body`, which returns an `i32`, after `globals` and `decls`. -/
def prog (globals decls body : String) : String :=
  s!"{globals}\n{decls}\ndefine i32 @main() \{\n{body}\n}"

/-- A destination `%d` of 8 bytes, each `x` (120), aligned for the `i64` store. -/
def dst8 : String := "  %d = alloca [8 x i8], align 8\n  store i64 8680820740569200760, ptr %d"

/-- Return the byte at offset `k` of `%d`, as `unsigned char`. -/
def byteAt (k : Nat) : String :=
  s!"  %q = getelementptr i8, ptr %d, i64 {k}\n  %b = load i8, ptr %q\n  %z = zext i8 %b to i32\n  \
    ret i32 %z"

/-- Return `1` when `%r` is `%d + k` (`some k`) or null (`none`). -/
def retIs (k : Option Nat) : String :=
  match k with
  | some k => s!"  %e = getelementptr i8, ptr %d, i64 {k}\n  %c = icmp eq ptr %r, %e\n  \
      %z = zext i1 %c to i32\n  ret i32 %z"
  | none => "  %c = icmp eq ptr %r, null\n  %z = zext i1 %c to i32\n  ret i32 %z"

def gHello : String := "@s = private constant [6 x i8] c\"hello\\00\""
def gAb : String := "@s = private constant [3 x i8] c\"ab\\00\""

def dCpy (f : String) : String := s!"declare ptr @{f}(ptr, ptr)"
def dCpyN (f : String) : String := s!"declare ptr @{f}(ptr, ptr, i64)"


/-! ## The copies and their results -/

-- `strcpy` copies the string and its NUL, and returns its first argument; `stpcpy` returns the
-- end of the copy.
#guard run (prog gHello (dCpy "strcpy") s!"{dst8}\n  %r = call ptr @strcpy(ptr %d, ptr @s)\n\
  {byteAt 4}") == ("ret 111", "")
#guard run (prog gHello (dCpy "strcpy") s!"{dst8}\n  %r = call ptr @strcpy(ptr %d, ptr @s)\n\
  {byteAt 5}") == ("ret 0", "")
#guard run (prog gHello (dCpy "strcpy") s!"{dst8}\n  %r = call ptr @strcpy(ptr %d, ptr @s)\n\
  {retIs (some 0)}") == ("ret 1", "")
#guard run (prog gHello (dCpy "stpcpy") s!"{dst8}\n  %r = call ptr @stpcpy(ptr %d, ptr @s)\n\
  {retIs (some 5)}") == ("ret 1", "")
-- `strncpy` pads with NULs up to `n` (C17 7.24.2.4p3) and writes nothing past it.
#guard run (prog gAb (dCpyN "strncpy") s!"{dst8}\n  %r = call ptr @strncpy(ptr %d, ptr @s, i64 6)\n\
  {byteAt 5}") == ("ret 0", "")
#guard run (prog gAb (dCpyN "strncpy") s!"{dst8}\n  %r = call ptr @strncpy(ptr %d, ptr @s, i64 6)\n\
  {byteAt 6}") == ("ret 120", "")
-- Without a NUL among the first `n` bytes, `n` bytes and no NUL.
#guard run (prog gHello (dCpyN "strncpy") s!"{dst8}\n  %r = call ptr @strncpy(ptr %d, ptr @s, i64 3)\n\
  {byteAt 3}") == ("ret 120", "")
-- `stpncpy` returns the first NUL written, or `d + n`.
#guard run (prog gAb (dCpyN "stpncpy") s!"{dst8}\n  %r = call ptr @stpncpy(ptr %d, ptr @s, i64 6)\n\
  {retIs (some 2)}") == ("ret 1", "")
#guard run (prog gHello (dCpyN "stpncpy") s!"{dst8}\n  %r = call ptr @stpncpy(ptr %d, ptr @s, i64 3)\n\
  {retIs (some 3)}") == ("ret 1", "")
-- `strcat` appends at the destination's NUL; `strncat` at most `n` bytes, then a NUL.
def dstAb : String := "  %d = alloca [8 x i8], align 8\n  store i64 8680820740561330785, ptr %d"
#guard run (prog gHello (dCpy "strcat") s!"{dstAb}\n  %r = call ptr @strcat(ptr %d, ptr @s)\n\
  {byteAt 6}") == ("ret 111", "")
#guard run (prog gHello (dCpyN "strncat") s!"{dstAb}\n  %r = call ptr @strncat(ptr %d, ptr @s, i64 2)\n\
  {byteAt 4}") == ("ret 0", "")
#guard run (prog gHello (dCpyN "strncat") s!"{dstAb}\n  %r = call ptr @strncat(ptr %d, ptr @s, i64 2)\n\
  {byteAt 3}") == ("ret 101", "")
-- `mempcpy` returns the end of the copy.
#guard run (prog gHello (dCpyN "mempcpy") s!"{dst8}\n  %r = call ptr @mempcpy(ptr %d, ptr @s, i64 4)\n\
  {retIs (some 4)}") == ("ret 1", "")
-- `memccpy` stops after the first `c` and returns the byte after it in the copy, or null.
def dCcpy : String := "declare ptr @memccpy(ptr, ptr, i32, i64)"
#guard run (prog gHello dCcpy s!"{dst8}\n  %r = call ptr @memccpy(ptr %d, ptr @s, i32 108, i64 6)\n\
  {retIs (some 3)}") == ("ret 1", "")
#guard run (prog gHello dCcpy s!"{dst8}\n  %r = call ptr @memccpy(ptr %d, ptr @s, i32 108, i64 6)\n\
  {byteAt 3}") == ("ret 120", "")
#guard run (prog gHello dCcpy s!"{dst8}\n  %r = call ptr @memccpy(ptr %d, ptr @s, i32 122, i64 6)\n\
  {retIs none}") == ("ret 1", "")
-- `bzero` writes zeros.
#guard run (prog "" "declare void @bzero(ptr, i64)" s!"{dst8}\n  call void @bzero(ptr %d, i64 4)\n\
  {byteAt 3}") == ("ret 0", "")

/-! ## L03, L04: what the reads need -/

-- A source with no NUL in its object: UB for `strcpy` and `strcat` (L04).
def gNoNul : String := "@s = private constant [3 x i8] c\"abc\""
#guard (run (prog gNoNul (dCpy "strcpy") s!"{dst8}\n  %r = call ptr @strcpy(ptr %d, ptr @s)\n\
  ret i32 0")).1 == "ub"
#guard (run (prog gNoNul (dCpy "strcat") s!"{dstAb}\n  %r = call ptr @strcat(ptr %d, ptr @s)\n\
  ret i32 0")).1 == "ub"
-- The bounded reads stop at `n` or at the decisive byte (L03): bytes past it need not exist.
#guard run (prog gNoNul (dCpyN "strncpy") s!"{dst8}\n  %r = call ptr @strncpy(ptr %d, ptr @s, i64 3)\n\
  {byteAt 2}") == ("ret 99", "")
#guard run (prog gNoNul (dCpyN "strncat") s!"{dstAb}\n  %r = call ptr @strncat(ptr %d, ptr @s, i64 3)\n\
  {byteAt 5}") == ("ret 0", "")
#guard run (prog gNoNul dCcpy s!"{dst8}\n  %r = call ptr @memccpy(ptr %d, ptr @s, i32 98, i64 100)\n\
  {retIs (some 2)}") == ("ret 1", "")

/-! ## The destination -/

-- A destination too small for the copy is UB.
#guard (run (prog gHello (dCpy "strcpy") "  %d = alloca [4 x i8]\n\
  %r = call ptr @strcpy(ptr %d, ptr @s)\n  ret i32 0")).1 == "ub"
-- `strcat`'s destination object holds the whole result: 2 + 5 + 1 bytes do not fit in 7.
#guard (run (prog gHello (dCpy "strcat") "  %d = alloca [7 x i8]\n  store [3 x i8] c\"ab\\00\", ptr %d\n\
  %r = call ptr @strcat(ptr %d, ptr @s)\n  ret i32 0")).1 == "ub"
#guard run (prog gHello (dCpy "strcat") "  %d = alloca [8 x i8]\n  store [3 x i8] c\"ab\\00\", ptr %d\n\
  %r = call ptr @strcat(ptr %d, ptr @s)\n  ret i32 0") == ("ret 0", "")
-- Overlap is UB (C17 7.24.2.3p2, 7.24.3.1p2).
#guard (run (prog "" (dCpy "strcpy") s!"{dstAb}\n  %e = getelementptr i8, ptr %d, i64 1\n\
  %r = call ptr @strcpy(ptr %e, ptr %d)\n  ret i32 0")).1 == "ub"
#guard (run (prog "" (dCpy "strcat") s!"{dstAb}\n  %r = call ptr @strcat(ptr %d, ptr %d)\n\
  ret i32 0")).1 == "ub"
#guard (run (prog "" (dCpyN "strncpy") s!"{dstAb}\n  %e = getelementptr i8, ptr %d, i64 1\n\
  %r = call ptr @strncpy(ptr %e, ptr %d, i64 4)\n  ret i32 0")).1 == "ub"
-- A null destination is UB, even for `n = 0` (C17 7.24.1p2).
#guard (run (prog gHello (dCpyN "strncpy") "  %r = call ptr @strncpy(ptr null, ptr @s, i64 0)\n\
  ret i32 0")).1 == "ub"

/-! ## `strxfrm` (L20) -/

def dXfrm : String := "declare i64 @strxfrm(ptr, ptr, i64)"
-- With `n` above the length, the string is copied; the result is the length.
#guard run (prog gHello dXfrm s!"{dst8}\n  %n = call i64 @strxfrm(ptr %d, ptr @s, i64 8)\n\
  {byteAt 1}") == ("ret 101", "")
#guard run (prog gHello dXfrm "  %d = alloca [8 x i8]\n  %n = call i64 @strxfrm(ptr %d, ptr @s, i64 8)\n\
  %t = trunc i64 %n to i32\n  ret i32 %t") == ("ret 5", "")
-- With a small `n` the array's bytes are an environment choice: none written at the zero oracle.
#guard run (prog gHello dXfrm s!"{dst8}\n  %n = call i64 @strxfrm(ptr %d, ptr @s, i64 3)\n\
  {byteAt 0}") == ("ret 120", "")
#guard Libc.bytesOfNat 0x0201 3 == [1, 2, 0]
-- At `n = 0` the destination may be null.
#guard run (prog gHello dXfrm "  %n = call i64 @strxfrm(ptr null, ptr @s, i64 0)\n\
  %t = trunc i64 %n to i32\n  ret i32 %t") == ("ret 5", "")

/-! ## `strdup` and `strndup` -/

def dDup : String := "declare ptr @strdup(ptr)\ndeclare ptr @strndup(ptr, i64)\ndeclare void @free(ptr)"
-- A `malloc` block holding the copy, which `free` frees.
#guard run (prog gHello dDup "  %d = call ptr @strdup(ptr @s)\n  %q = getelementptr i8, ptr %d, i64 4\n\
  %b = load i8, ptr %q\n  call void @free(ptr %d)\n  %z = zext i8 %b to i32\n  ret i32 %z") ==
  ("ret 111", "")
-- `strndup` copies at most `n` bytes and adds a NUL.
#guard run (prog gHello dDup s!"  %d = call ptr @strndup(ptr @s, i64 3)\n{byteAt 3}") == ("ret 0", "")
#guard run (prog gNoNul dDup s!"  %d = call ptr @strndup(ptr @s, i64 3)\n{byteAt 1}") == ("ret 98", "")
-- A failure returns null and sets `errno` to `ENOMEM` (12); a success leaves it alone.
def dupErrnoSrc (f : String) : String := s!"
{gHello}
declare ptr @{f}(ptr)
declare ptr @__errno_location()
define i32 @main() \{
  %p = call ptr @{f}(ptr @s)
  %e = call ptr @__errno_location()
  %v = load i32, ptr %e
  ret i32 %v
}
"
#guard Errno.runProg (dupErrnoSrc "strdup") Errno.noHeap == "ret 12"
#guard Errno.runProg (dupErrnoSrc "__strdup") Errno.noHeap == "ret 12"
#guard Errno.runProg (dupErrnoSrc "strdup") == "ret 0"
-- Under a `memory(...)` that excludes writing `errno`, the failure is UB.
#guard Errno.runProg (prog gHello "declare ptr @strdup(ptr) memory(argmem: read, inaccessiblemem: readwrite)"
  "  %p = call ptr @strdup(ptr @s)\n  ret i32 0") Errno.noHeap == "ub"

/-! ## The `captures` bar on the NUL scans, none on the copies -/

def barCases : List (String × String) :=
  [("declare ptr @strcpy(ptr, ptr)\n@buf = global [16 x i8] zeroinitializer",
      "call ptr @strcpy(ptr @buf, ptr %slot)"),
   ("declare ptr @strcat(ptr, ptr)\n@buf = global [32 x i8] zeroinitializer",
      "call ptr @strcat(ptr @buf, ptr %slot)"),
   ("declare ptr @strncpy(ptr, ptr, i64)\n@buf = global [16 x i8] zeroinitializer",
      "call ptr @strncpy(ptr @buf, ptr %slot, i64 16)"),
   ("declare ptr @memccpy(ptr, ptr, i32, i64)\n@buf = global [16 x i8] zeroinitializer",
      "call ptr @memccpy(ptr @buf, ptr %slot, i32 1, i64 8)"),
   ("declare ptr @strdup(ptr)", "call ptr @strdup(ptr %slot)")]

#guard barCases.all fun (d, c) => (run (leakVia d c)).1.startsWith "unsupported: the address"
#guard barCases.all fun (d, c) => (run (leakVia d c false)).1 == "ret 0"
-- `mempcpy` copies the bytes verbatim and reads no address: not barred.
#guard (run (leakVia "declare ptr @mempcpy(ptr, ptr, i64)"
  "call ptr @mempcpy(ptr %hi, ptr %slot, i64 8)")).1 == "ret 0"

/-! ## Names and attribute rows (`Fn.argEffect`) -/

#guard ["strcpy", "stpcpy", "strncpy", "stpncpy", "strcat", "strncat", "mempcpy", "memccpy",
  "bzero", "strxfrm", "strdup", "__strdup", "strndup", "__strndup"].all fun n =>
  (Libc.Fn.ofName? n).any (· matches .strWrite _)
#guard (Decl.builtin? { name := "strcpy", ty := ⟨[.ptr, .ptr], .ptr, false⟩ }) ==
  some (.strWrite .strcpy)
#guard (Decl.builtin? { name := "strcpy", ty := ⟨[.ptr, .ptr, .int 64], .ptr, false⟩ }) == none
-- The destination is written and returned; `strcat` also reads it; a source is only read.
#guard (Libc.Fn.argEffect (.strWrite .strcpy) 0).returned &&
  (Libc.Fn.argEffect (.strWrite .strcpy) 0).writes && !(Libc.Fn.argEffect (.strWrite .strcpy) 0).reads
#guard (Libc.Fn.argEffect (.strWrite .strcat) 0).reads
#guard (Libc.Fn.argEffect (.strWrite .strcpy) 1).reads && !(Libc.Fn.argEffect (.strWrite .strcpy) 1).writes
#guard (Libc.Fn.argEffect (.strWrite .mempcpy) 0).returned &&
  (Libc.Fn.argEffect (.strWrite .memccpy) 0).returned
#guard !(Libc.Fn.argEffect (.strWrite .strxfrm) 0).returned &&
  !(Libc.Fn.argEffect (.strWrite .bzero) 0).returned
-- `strdup` reads its argument, returns a new block, allocates, may synchronise, sets `errno`.
#guard (Libc.Fn.argEffect (.strWrite .strdup) 0).reads &&
  !(Libc.Fn.argEffect (.strWrite .strdup) 0).writes && !(Libc.Fn.argEffect (.strWrite .strdup) 0).returned
#guard Libc.Fn.maySync (.strWrite .strdup) && !Libc.Fn.maySync (.strWrite .strcpy)
#guard Libc.Fn.usesErrno (.strWrite .strndup) && !Libc.Fn.usesErrno (.strWrite .strcat)
-- A `captures(none)` on the destination is a false claim: the writer returns it.
#guard ubHas (prog gHello "declare ptr @strcpy(ptr captures(none), ptr)"
  s!"{dst8}\n  %r = call ptr @strcpy(ptr %d, ptr @s)\n  ret i32 0") "captures"
-- `readonly` on the destination is a false claim: the writer writes it.
#guard ubHas (prog gHello "declare ptr @strcpy(ptr readonly, ptr)"
  s!"{dst8}\n  %r = call ptr @strcpy(ptr %d, ptr @s)\n  ret i32 0") "readonly"

end LLVM2Lean.Tests.IR.Sem.StrWrite
